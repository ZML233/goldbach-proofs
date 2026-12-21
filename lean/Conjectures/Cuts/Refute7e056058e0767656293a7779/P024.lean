import Conjectures.Cuts.Refute7e056058e0767656293a7779.P018
import Conjectures.Cuts.Refute7e056058e0767656293a7779.P019
import Conjectures.Cuts.Refute7e056058e0767656293a7779.P020
import Conjectures.Cuts.Refute7e056058e0767656293a7779.P023

/- The first reversal. We truncate the likelihood of the sending law
on the accepted pairs and use its rectangle bounds for both estimates. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Promotion
open Params
namespace Arrival

private structure Budget (p : ℕ) : Prop where
  rho : 0 < postTol p
  small : postTol p ≤ 1/10
  low : 0 ≤ deficit p
  high : deficit p ≤ postTol p / 1000
  pay : 2*deficit p ≤ toll p
  paid : toll p < 1
  loss : (1+postTol p) * Real.exp ((deficit p + deficit p) * (2*sc p 500+10)) ≤
    1 + delta p
  cap : mixedCap p + sc p 220 ≤ Params.cap p

private lemma exp_budget {r q x : ℝ} (hr : 0 < r) (hs : r ≤ 1/10)
    (hq : 4*r ≤ q) (hx : x ≤ r) : (1+r)*Real.exp x ≤ 1+q := by
  apply le_trans _ (add_le_add_right hq 1)
  rw [← mul_le_mul_iff_left₀ (Real.exp_pos (-x)),mul_assoc,← Real.exp_add, add_neg_cancel, Real.exp_zero,mul_one]
  have h₁ := mul_le_mul_of_nonneg_left (show 1-r ≤ -x+1 by linarith)
    (show 0 ≤ 1 + 4*r by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x))
    (show 0 ≤ 1 + 4*r by positivity)
  exact le_trans (by nlinarith : 1+r ≤ (1+4*r)*(1-r)) (h₁.trans h₂)

private lemma numeric {v t b u J d c : ℝ} (hv : 1000 ≤ v) (ht : 1 ≤ t) (ht' : t ≤ v)
    (hb : 1 ≤ b) (hb' : b ≤ v) (hu : 10 ≤ u) (hu' : u ≤ v)
    (hj : 0 ≤ J) (hj' : J ≤ v) (hd : d = (1/v^14+c)/b⁻¹)
    (hc : 0 ≤ c) (hc' : c ≤ 1/v^14) :
    0 ≤ d ∧ d ≤ u⁻¹/1000 ∧ 2*d ≤ (1/v^10/t)/b⁻¹ ∧
      (1/v^10/t)/b⁻¹ < 1 ∧ (d+d)*(2*J+10) ≤ u⁻¹ := by
  have v₀ : 0 < v := by linarith
  have v₁ : 1 ≤ v := by linarith
  have b₀ : 0 < b := by linarith
  have t₀ : 0 < t := by linarith
  have u₀ : 0 < u := by linarith
  rw [div_inv_eq_mul] at hd ⊢
  have dn : 0 ≤ d := hd.ge.trans' (by positivity)
  have dh : d ≤ 2/v^13 := by
    calc
      _ ≤ (1/v^14 + 1/v^14)*v := hd.le.trans
        (mul_le_mul (add_le_add_right hc' _) hb' b₀.le (by positivity))
      _ = _ := by field_simp; ring
  have vh : 2000 ≤ v^12 := by
    have h₂ : 2000 ≤ v^2 := by nlinarith
    exact h₂.trans (pow_le_pow_right₀ v₁ (by decide))
  refine ⟨dn,?_,?_,?_,?_⟩
  · apply dh.trans
    rw [← one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    have h := mul_le_mul_of_nonneg_right vh v₀.le
    linarith only [h,hu']
  · apply le_trans (mul_le_mul_of_nonneg_left dh (by norm_num : (0:ℝ) ≤ 2))
    rw [div_div]
    apply le_trans _ (le_mul_of_one_le_right (by positivity) hb)
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    have h₃ : 4 ≤ v^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right h₃ (pow_nonneg v₀.le 11),
      mul_le_mul_of_nonneg_left ht' (pow_nonneg v₀.le 10)]
  · rw [div_div,div_mul_eq_mul_div,div_lt_one (by positivity),one_mul]
    have hv₁ := pow_le_pow_right₀ v₁ (show 2 ≤ 10 by decide)
    have hv₂ := le_mul_of_one_le_right (pow_nonneg v₀.le 10) ht
    nlinarith
  · have hm : (d+d)*(2*J+10) ≤ (2/v^13+2/v^13)*(3*v) :=
      mul_le_mul (add_le_add dh dh) (by linarith) (by positivity) (by positivity)
    apply hm.trans
    rw [← add_div,div_mul_eq_mul_div,← one_div,
        div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    have hm' : 12 ≤ v^11 := (show 12 ≤ v by linarith).trans (le_self_pow₀ v₁ (by decide))
    linarith only [mul_le_mul_of_nonneg_right hm' (pow_nonneg v₀.le 2),
      mul_le_mul_of_nonneg_left hu' v₀.le]

private lemma budget : ∀ᶠ p : ℕ in atTop, Budget p := by
  filter_upwards [eventually_ge_atTop 1000,alpha_scale,sc_absorb_one (by decide : 40<100) 4,
    sc_absorb_one (by decide : 240<400) 2] with p hp ha hq hc
  have h₁ : 1 ≤ p := by omega
  have he : eta p ≤ alphaPre p := by
    exact (Real.exp_le_exp.mpr (neg_le_neg (sc_mono h₁ (by decide : 10 ≤ 740)))).trans
      ((le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ (sc_one p 3))).trans
        (ha 0 (Nat.zero_le p)).pre.1)
  have hu : 10 ≤ sc p 100 := (show (10:ℝ) ≤ 1000 by norm_num).trans
    ((t_high hp).trans (sc_mono h₁ (by decide : 3 ≤ 100)))
  have hv : 1000 ≤ vbase p := (t_high hp).trans (sc_mono h₁ (by decide : 3 ≤ 800))
  obtain ⟨dn,dh,py,pp,dx⟩ := numeric (d:=deficit p) hv (sc_one p 3)
    (sc_mono h₁ (by decide : 3 ≤ 800)) (sc_one p 80) (sc_mono h₁ (by decide : 80 ≤ 800))
    hu (sc_mono h₁ (by decide : 100 ≤ 800)) (sc_pos p 500).le
    (sc_mono h₁ (by decide : 500 ≤ 800)) rfl (Real.exp_pos _).le he
  have hr : 0 < postTol p := inv_pos.mpr (sc_pos _ _)
  have hs : postTol p ≤ 1/10 := by
    rw [postTol,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hu
  refine ⟨hr,hs,dn,dh,py,pp,exp_budget hr hs ?_ dx,?_⟩
  · rw [postTol,delta,← div_eq_mul_inv,← one_div,
        div_le_div_iff₀ (sc_pos ..) (sc_pos ..),one_mul]
    exact hq
  · unfold mixedCap Params.cap
    linarith only [hc,sc_mono h₁ (by decide : 220 ≤ 240)]

variable {p : ℕ} {V : Type} [Fintype V] {ν σ : Prob V}

private def Rect (p : ℕ) (ν σ : Prob V) (W : V → V → ℝ) : Prop :=
  ∀ A B : V → Prop,
    (ν.prod σ).avg (fun z => if A z.1 ∧ B z.2 then W z.1 z.2 else 0) ≤
      (1+postTol p) * (ν.mass A)^(1-deficit p) * (σ.mass B)^(1-deficit p)

private lemma ku (h : Budget p) {W : V → V → ℝ} (hr : Rect p ν σ W)
    (f g : V → ℝ) (hf : Mask f) (hg : Mask g) :
    (ν.prod σ).avg (fun z => W z.1 z.2 * (f z.1 * g z.2)) ≤
      (1+delta p)*(ν.avg f * σ.avg g) + Real.exp (-(sc p 500)) := by
  have h₀ := h.low
  have h₁ : deficit p ≤ 1/2 := by linarith only [h.high,h.small]
  have hd : 0 ≤ 1-deficit p := by linarith
  have he : 1-deficit p ≤ 1 := by linarith
  have hp := h.rho
  have hc : 0 ≤ 1 + postTol p := by positivity
  have ha := Exposure.masks_lift (ν.prod σ) ν σ Prod.fst Prod.snd
    (fun z => W z.1 z.2) hc hd he hd he (r:=0)
    (fun A B => (hr A B).trans_eq (add_zero _).symm) f g hf hg
  rw [add_zero] at ha
  rw [← mul_assoc]
  exact ha.trans (Exposure.rect_relax hc (by linarith only [h.small])
    (ν.avg_nonneg fun x => (hf x).1) (ν.avg_le fun x => (hf x).2)
    (σ.avg_nonneg fun y => (hg y).1) (σ.avg_le fun y => (hg y).2)
    ⟨h₀,h₁⟩ ⟨h₀,h₁⟩ (sc_one _ _) h.loss)

private lemma accept (h : Budget p) {L : ℝ} {W : V → V → ℝ}
    (hL : 0 ≤ L) (hcap : L ≤ Params.cap p)
    (hb : ∀ x y, 0 ≤ W x y ∧ W x y ≤ Real.exp L)
    (hr : Rect p ν σ W) : Accepted p ν σ L W := by
  refine ⟨hL,hcap,hb,ku h hr,?_⟩
  intro f g hf hg h₁ h₂
  have hm := rect_price_norm ν σ W (fun x y => (hb x y).1) h.rho h.small
    h.low h.low h.high h.high h.pay h.pay h.paid h.paid hr f g hf hg h₁ h₂
  let u (z : V × V) := W z.1 z.2 * (f z.1)^(1-toll p) * (g z.2)^(1-toll p)
  have he : (ν.prod σ).avg (fun z => W z.1 z.2 / 2 * (f z.1)^(1-toll p) *
      (g z.2)^(1-toll p)) = (ν.prod σ).avg u * (1/2) := by
    rw [← Prob.avg_mul]
    apply congrArg (ν.prod σ).avg
    funext z
    unfold u
    ring
  rw [he]
  change (ν.prod σ).avg u ≤ 1 + 2 * postTol p at hm
  linarith only [hm,h.small]

private lemma one (h : Budget p) (ν σ : Prob V) :
    Accepted p ν σ 0 (fun _ _ => 1) := by
  refine accept h le_rfl (sc_pos p 400).le (by intro x y; simp) ?_
  intro A B
  have he : (ν.prod σ).avg (fun z => if A z.1 ∧ B z.2 then 1 else 0) =
      ν.mass A * σ.mass B := by
    rw [Prob.avg_prod]
    have he' : ∀ x, σ.avg (fun y => if A x ∧ B y then 1 else 0) =
        (if A x then 1 else 0) * σ.mass B := by
      intro x
      by_cases hx : A x <;> simp [hx,Prob.mass,Prob.avg_zero]
    simp only [he',Prob.avg_mul]
    rfl
  rw [he]
  have hf (μ : Prob V) (C : V → Prop) : μ.mass C ≤ (μ.mass C)^(1-deficit p) :=
    Real.self_le_rpow_of_le_one (μ.mass_nonneg C) (μ.mass_le_one C) (sub_le_self _ h.low)
  exact mul_le_mul ((hf ν A).trans (le_mul_of_one_le_left
    (Real.rpow_nonneg (ν.mass_nonneg A) _) (le_add_of_nonneg_right h.rho.le)))
    (hf σ B) (σ.mass_nonneg B)
    (mul_nonneg (add_nonneg zero_le_one h.rho.le) (Real.rpow_nonneg (ν.mass_nonneg A) _))

variable {S D : V → V → Prop} {L : ℝ} {P : Prob (V × V)}

private def keep (ν σ : Prob V) (S : V → V → Prop) (b : ℝ)
    (P : Prob (V × V)) (x y : V) : Prop :=
  S x y ∧ P.w (x,y) / (ν.w x * σ.w y) ≤ Real.exp b

private def weight (ν σ : Prob V) (S : V → V → Prop) (b : ℝ)
    (P : Prob (V × V)) (x y : V) :=
  if keep ν σ S b P x y then P.w (x,y)/(ν.w x * σ.w y) else 0

private lemma kept_weight (h : Sender p ν σ S D L P) (b : ℝ) (x y : V) :
    ν.w x * σ.w y * weight ν σ S b P x y =
      if keep ν σ S b P x y then P.w (x,y) else 0 := by
  unfold weight
  split
  next hk =>
    rcases (P.nn (x,y)).eq_or_lt with hz|hp
    · rw [← hz,zero_div,mul_zero]
    have hl : 0 < ν.w x := by
      rw [← h.left]
      exact hp.trans_le (P.map_ge Prod.fst (x,y))
    have hr : 0 < σ.w y := by
      rw [← h.right]
      exact hp.trans_le (P.map_ge Prod.snd (x,y))
    exact mul_div_cancel₀ _ (mul_pos hl hr).ne'
  exact mul_zero _

private lemma kept_rect (h : Sender p ν σ S D L P) (b : ℝ) :
    Rect p ν σ (weight ν σ S b P) := by
  intro A B
  apply le_trans _ (h.power A B)
  unfold Prob.mass Prob.avg
  apply sum_le_sum
  rintro ⟨x,y⟩ _
  by_cases ht : A x ∧ B y
  · simp only [ht,and_self,ite_true,mul_one]
    change ν.w x * σ.w y * weight ν σ S b P x y ≤ P.w (x,y)
    rw [kept_weight h]
    split
    · exact le_rfl
    · exact P.nn _
  · simp only [ht,ite_false,mul_zero,le_refl]

private lemma kept_mass (h : Sender p ν σ S D L P) :
    (4:ℝ)/5 ≤ (ν.prod σ).avg (fun z => weight ν σ S (L+sc p 220) P z.1 z.2) := by
  have hq : P.mass (fun z => S z.1 z.2) -
      P.mass (fun z => Real.exp (L+sc p 220) < P.w z / (ν.w z.1 * σ.w z.2)) ≤
      (ν.prod σ).avg (fun z => weight ν σ S (L+sc p 220) P z.1 z.2) := by
    unfold Prob.mass Prob.avg
    rw [← sum_sub_distrib]
    apply sum_le_sum
    rintro ⟨x,y⟩ _
    change P.w (x,y) * (if S x y then 1 else 0) -
      P.w (x,y) * (if Real.exp (L+sc p 220) < P.w (x,y) / (ν.w x * σ.w y) then 1 else 0) ≤
      ν.w x * σ.w y * weight ν σ S (L+sc p 220) P x y
    rw [kept_weight h,keep]
    by_cases hs : S x y <;>
      by_cases he : Real.exp (L+sc p 220) < P.w (x,y) / (ν.w x * σ.w y) <;>
      simp [hs,he,← not_lt]
    exact not_lt.mpr (P.nn _)
  exact le_trans (by linarith only [h.gate,h.caps]) hq

private lemma support (h : Sender p ν σ S D L P) (b : ℝ) (x y : V)
    (hw : 0 < weight ν σ S b P x y) : S x y ∧ D x y := by
  unfold weight at hw
  split at hw
  next hk =>
    refine ⟨hk.1,h.seed x y ?_⟩
    exact (P.nn _).lt_of_ne fun hz => hw.ne' (by rw [← hz,zero_div])
  exact (lt_irrefl _ hw).elim

private lemma cap_weight (ν σ : Prob V) (S : V → V → Prop) (b : ℝ)
    (P : Prob (V × V)) (x y : V) :
    0 ≤ weight ν σ S b P x y ∧ weight ν σ S b P x y ≤ Real.exp b := by
  unfold weight
  split
  next hk => exact ⟨div_nonneg (P.nn _) (mul_nonneg (ν.nn _) (σ.nn _)), hk.2⟩
  exact ⟨le_rfl,(Real.exp_pos _).le⟩

end Arrival

theorem arrival_at : ∀ᶠ p : ℕ in atTop, ArrivalAt p := by
  filter_upwards [Arrival.budget] with p h
  intro V fv nv ν σ
  refine ⟨Arrival.one h ν σ,?_⟩
  intro S D L P hs
  refine ⟨Arrival.weight ν σ S (L+sc p 220) P,?_,Arrival.kept_mass hs,
    Arrival.support hs _⟩
  exact Arrival.accept h (add_nonneg hs.lo (sc_pos _ _).le)
    ((add_le_add_left hs.hi _).trans h.cap) (Arrival.cap_weight _ _ _ _ _)
    (Arrival.kept_rect hs _)

end R3.Promotion

end

noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Fitting

theorem path_one :
    ∀ᶠ p : ℕ in atTop, ∀ (I V : Type) [Fintype I] [DecidableEq I]
      [Fintype V] [Nonempty V],
    Fintype.card I ≤ scN p 4 →
    ∀ (O : Finset I) (E : Finset (Finset I)),
    (O = ∅ ∨ (univ \ O).card = 1) → E ⊆ pairs univ → (∀ e ∈ E, ¬e ⊆ O) →
    ∀ (Q : Prob (I → V)), Q.dom (sc p 499) (Prob.pi Q.marg) →
    (∀ e ∈ E ∪ pairs O, KU Q.marg (kernel Q) e (1 + (sc p 175)⁻¹) (sc p 500)) →
    ∀ w ζ : ℝ, 0 < w → w ≤ 1 → Real.log (2+Real.log (1/w)) ≤ sc p 499 →
      (sc p 162)⁻¹ ≤ ζ → ζ ≤ 1/10 →
    ∀ (P P₀ : Prob (I → V)) (A u : (I → V) → ℝ),
    (∀ x, 0 ≤ A x) → (∀ x, 0 < P.w x → 0 < A x) →
    (∀ x, w * Q.w x ≤ u x * P.w x) →
    (∀ x, P₀.w x = base P₀ O x) →
    (∃ G : Fac I V, BoundedFac G (insert O (scopes O E)) (sc p 499) ∧
      ∀ x, A x * u x = P₀.w x * mulF G (insert O (scopes O E)) x) →
    Q.avg (fun x => Real.log (Q.w x / graph Q O E x)) ≤
      Q.avg (fun x => Real.log (P.w x / A x)) +
      (∑ x, A x * u x)/w - 1 + ζ := by
  exact kernel_path kernel_ready

end R3.Fitting

end

noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Pressure
open Params
open Promotion

/-! Each choice of representatives for insertion reads a single
leaf and one future coordinate. -/

private lemma insert_fiber {q n a : ℕ} {L : Finset (Role q n)} {r : Role q n}
    (hr : r ∈ L) (i₀ : Fin a) (u : Pos q n a) :
    let m := insertMap L r i₀
    (m u = fstY q n a ∧ u ∈ future a L) ∨
    (m u = slot r i₀ ∧ ∃ j, u = slot r j) ∨
    (m u = u ∧ u ≠ fstY q n a ∧ u ≠ slot r i₀) := by
  by_cases hf : u ∈ future a L
  · exact .inl ⟨by simp [insertMap,relabel,hf],hf⟩
  right
  cases u with
  | inr i => exact (hf (mem_future_inr ..)).elim
  | inl z =>
    rcases z with ⟨s,j⟩
    by_cases hs : s = r
    · subst s
      exact .inl ⟨on_slot hr _,j,rfl⟩
    · right
      simp [insertMap,relabel,hf,copy,hs,fstY,slot]

private lemma insert_picks {q n a : ℕ} {V : Type} {L : Finset (Role q n)} {r : Role q n}
    {i₀ : Fin a} (hr : r ∈ L) (x : Pos q n a → V) (u : Pos q n a → Pos q n a)
    (hu : Picks (insertMap L r i₀) u) :
    ∃ j y, y ∈ future a L ∧ ∀ i ∈ univ.image (insertMap L r i₀),
      (x ∘ u) i = oldAt r i₀ j y x i := by
  have h₁ := hu (fstY q n a) (mem_image.mpr
    ⟨fstY q n a,mem_univ _,by simp [insertMap,relabel]⟩)
  have h₂ := hu (slot r i₀) (mem_image.mpr ⟨slot r i₀,mem_univ _,on_slot hr _⟩)
  have hy : u (fstY q n a) ∈ future a L := by
    rcases insert_fiber hr i₀ (u (fstY q n a)) with h|h|h
    · exact h.2
    · have := h₁.symm.trans h.1
      contradiction
    · exact (h.2.1 (h.1.symm.trans h₁)).elim
  have hj : ∃ j, u (slot r i₀) = slot r j := by
    rcases insert_fiber hr i₀ (u (slot r i₀)) with h|h|h
    · have := h₂.symm.trans h.1
      contradiction
    · exact h.2
    · exact (h.2.2 (h.1.symm.trans h₂)).elim
  obtain ⟨j,hj⟩ := hj
  refine ⟨j,_,hy,?_⟩
  intro i hi
  by_cases hi' : i = fstY q n a
  · subst i
    simp [oldAt,fstY]
  by_cases hi'' : i = slot r i₀
  · subst i
    rw [Function.comp_apply,hj]
    simp [oldAt,slot]
  have hfi : u i = i := by
    rcases insert_fiber hr i₀ (u i) with h|h|h
    · exact (hi' ((hu _ hi).symm.trans h.1)).elim
    · exact (hi'' ((hu _ hi).symm.trans h.1)).elim
    · exact h.1.symm.trans (hu _ hi)
  unfold slot at hi''
  rw [Function.comp_apply,hfi,oldAt,Function.update_of_ne hi'',Function.update_of_ne hi']

theorem insert_data {q n a k p : ℕ} {V : Type} [Fintype V] [Nonempty V]
    {A : OptProblem (Pos q n a) V} (Z : OptResult A)
    (c : Finset V → Bool) (E : Fin q → V → V → Prop)
    (L C : Finset (Role q n)) (gate : Gate q n a V) (r : Role q n) (i₀ : Fin a)
    (hC : C ⊆ L) (hr : r ∈ L) (hn : r ∉ C)
    (hA : A.future = future a L) (hh : A.hard = hard c E L C gate)
    (ξ : Fin a → Prob V) (F : (Fin a → V) → Prop) (W : Fin a → Fin a → V → V → ℝ)
    (hpk : Packet p k Z c E r i₀ ξ F W)
    (x : Pos q n a → V) (hx : insertEvent p k Z c L r i₀ F x) :
    let m := insertMap L r i₀
    let B := install p Z c E L C gate r i₀ ξ
    B.hard x ∧ (∀ e ∈ Copies.retained m A.edges, 0 < relabelFac m Z.Mdagger e x) ∧
      score Z (energy p k) m x ≤ Z.E - 1 + spread p 1 := by
  let m := insertMap L r i₀
  have hp : FullProfile Z (energy p k) (floorCost p) 1 (spread p 1) m x := by
    intro u hu
    obtain ⟨j,y,hy,he⟩ := insert_picks hr x u hu
    exact (profile_depends Z _ _ _ _ m _ _ he).mpr (hx.2.1 j y (hA.symm ▸ hy))
  refine ⟨?_,profile_templates hp,score_bound Z _ _ _ _ m x hp⟩
  have hgate : hard c E L C (gate ∘ copy {r} (fun _ => i₀)) x := by
    have hdel : C \ {r} = C := by ext i; by_cases h : i = r <;> simp [h,hn]
    rw [← hdel]
    apply hard_copy hC (fun _ => i₀) (some (fstY q n a)) (by
      intro y hy
      have he : y = fstY q n a := by symm; simpa using hy
      rw [he]
      exact fstY_mem _ _)
    intro _ T ht _ hi ha
    have ha' : A.allowed (T.image m) := by rw [OptProblem.allowed,hA]; exact ha
    obtain ⟨v,hv,hv'⟩ := profile_local hp T ht hi ha'
    obtain ⟨w,hw,hw'⟩ := witness Z.Q (T.image m) v hv.1
    exact ⟨w,hh ▸ Z.hard w hw,fun i he => (hw' _ (mem_image_of_mem m he)).trans (hv' i he)⟩
  apply hard_cert hgate (hpk.1 _ hx.1)
  intro y hy i j hij
  have h := hx.2.2 i j hij y (hA.symm ▸ hy)
  have hcol : c {x y,x (slot r i),x (slot r j)} = true := by
    by_contra hh'
    simp [blueMark,show c {x y,x (.inl (r,i)),x (.inl (r,j))} = false from
      Bool.eq_false_iff.mpr hh'] at h
  rwa [insert_comm,show ({x (slot r i),x y,x (slot r j)} : Finset V) =
      {x (slot r i),x (slot r j),x y} from congrArg (insert (x (slot r i))) (pair_comm _ _)] at hcol

end R3.Pressure

end

/-! Applied to the graph on the old positions, the path comparison
bounds the weighted mass on which the joint law costs too much. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Star
open Params

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {p n : ℕ} {χ b : ℝ}
variable {a : I → ℝ} {π : I → Prob V} {P Q : Prob (I → V)}
variable {E : Finset (Finset I)} {e : Finset I} {S₀ S : Finset I}
variable {H : I → (I → V) → ℝ} {B : PathBundle I V}

lemma base_empty (Q : Prob (I → V)) (x : I → V) :
    Fitting.base Q ∅ x = (Prob.pi Q.marg).w x := by
  simp [Fitting.base,Prob.within,Prob.mass,Prob.pi,Prob.avg_one]

lemma graph_empty (Q : Prob (I → V)) (E : Finset (Finset I)) (x : I → V) :
    Fitting.graph Q ∅ E x = (Prob.pi Q.marg).w x * mulF (starKernel Q) E x := by
  rw [Fitting.graph,base_empty,to_kernel]

lemma pi_base_empty (π : I → Prob V) (x : I → V) :
    (Prob.pi π).w x = Fitting.base (Prob.pi π) ∅ x := by
  rw [base_empty]
  apply prod_congr rfl
  intro i _
  rw [Prob.marg,Prob.map_w,Prob.mass,Prob.avg_pi_apply π i (fun z => if z = x i then 1 else 0)]
  simp [Prob.avg]

def expRatio (Q : Prob (I → V)) (E : Finset (Finset I)) (x : I → V) : ℝ :=
  Real.log (Q.w x / ((Prob.pi Q.marg).w x * mulF (starKernel Q) E x))

lemma mulF_pos {x : I → V} (hx : 0 < Q.w x) (E : Finset (Finset I)) :
    0 < mulF (starKernel Q) E x := prod_pos fun e _ => kernel_pos hx e

lemma pi_pos {x : I → V} (hx : 0 < Q.w x) : 0 < (Prob.pi Q.marg).w x :=
  prod_pos fun i _ => hx.trans_le (Q.marg_ge i x)

lemma ratio_pos_cost (Q : Prob (I → V)) (E : Finset (Finset I))
    (h : (Prob.pi Q.marg).avg (mulF (starKernel Q) E) ≤ 2) :
    Q.avg (fun x => max 0 (expRatio Q E x)) ≤ Q.avg (expRatio Q E) + 2 := by
  rw [← sub_le_iff_le_add', ← Prob.avg_sub]
  refine le_trans (b:=(Prob.pi Q.marg).avg (mulF (starKernel Q) E)) ?_ h
  refine sum_le_sum fun x _ => ?_
  let w := Q.w x
  let v := (Prob.pi Q.marg).w x * mulF (starKernel Q) E x
  have hv : 0 ≤ v := by
    refine mul_nonneg (Prob.nn ..) (prod_nonneg fun e _ => ?_)
    exact div_nonneg (Q.mass_nonneg _) ((Prob.pi Q.marg).mass_nonneg _)
  change w * (max 0 (Real.log (w/v)) - Real.log (w/v)) ≤ v
  rcases (Q.nn x).eq_or_lt with h0|h0
  · have he : w = 0 := h0.symm
    simpa [he] using hv
  have hw : 0 < w := h0
  have hv' : 0 < v := mul_pos (pi_pos h0) (mulF_pos h0 E)
  rw [mul_comm,← le_div_iff₀ hw]
  rw [← max_sub_sub_right,sub_self,zero_sub,← Real.log_inv,inv_div]
  exact max_le (Real.log_le_self (div_pos hv' hw).le) (div_pos hv' hw).le

lemma package_masks (hp : Large p) (he : ∀ e ∈ E, e.card = 2)
    {T : Fac I V} (ht : BoundedFac T E (sc p 400)) (hm : B.Masks E) (z : B.Ω)
    (π : I → Prob V) :
    ∃ G : Fac I V, BoundedFac G (insert ∅ (Fitting.scopes ∅ E)) (sc p 499) ∧
      ∀ x, ((Prob.pi π).w x * mulF T E x) * B.lik E z x =
        (Prob.pi π).w x * mulF G (insert ∅ (Fitting.scopes ∅ E)) x := by
  let G : Fac I V := fun A x => if A ∈ E then T A x * B.edge z A x else
    ∏ i ∈ A, B.single z i (x i)
  have hn : ∅ ∉ E := by intro h; simpa using he _ h
  have hs (i : I) : ({i}:Finset I) ∉ E := by intro h; simpa using he _ h
  have hg := sc_pos p 499
  refine ⟨G,?_,?_⟩
  · intro A _
    by_cases h : A ∈ E
    · simp only [G,h,ite_true]
      refine ⟨fun x y hh => congrArg₂ (· * ·) ((ht A h).1 x y hh)
        ((hm.2.1 z A h).1 x y hh),?_⟩
      intro x
      exact ⟨mul_nonneg ((ht A h).2 x).1 (hm.edge_mask z h x).1,
        (mul_le_of_le_one_right ((ht A h).2 x).1 (hm.edge_mask z h x).2).trans
        (((ht A h).2 x).2.trans (Real.exp_le_exp.mpr (hp.mono (by decide))))⟩
    · simp only [G,h,ite_false]
      refine ⟨?_,?_⟩
      · intro x y hh
        exact prod_congr rfl fun i hi => congrArg (B.single z i) (hh i hi)
      · intro x
        exact ⟨prod_nonneg fun i _ => (hm.1 z i _).1,
          (prod_le_one₀ (fun i _ => (hm.1 z i _).1)
            (fun i _ => (hm.1 z i _).2)).trans (Real.one_le_exp hg.le)⟩
  intro x
  let j := fun i : I => ({i}:Finset I)
  have hdis : Disjoint E (univ.image j) := by
    refine disjoint_left.mpr fun e h hh => ?_
    obtain ⟨i,_,rfl⟩ := mem_image.mp hh
    exact hs i h
  have h0 : ∅ ∉ E ∪ univ.image j := by simp [j,hn]
  have h0' : G ∅ x = 1 := by simp [G,hn]
  have hj : Function.Injective j := fun i k h => by simpa [j] using h
  have hi : Fitting.scopes ∅ E = E ∪ univ.image j := by simp [Fitting.scopes,j]
  have h1 : (∏ e ∈ E, G e x) = mulF T E x * mulF (B.edge z) E x := by
    rw [mulF,mulF,← prod_mul_distrib]
    exact prod_congr rfl fun e h => by simp [G,h]
  have h2 : (∏ e ∈ univ.image j, G e x) = ∏ i, B.single z i (x i) := by
    rw [prod_image hj.injOn]
    exact prod_congr rfl fun i _ => by simp [G,j,hs]
  have heq : ∀ A, mulF G A x = ∏ e ∈ A, G e x := fun _ => rfl
  rw [hi,heq,prod_insert h0,h0',prod_union hdis,h1,h2,PathBundle.lik]
  ring


def Thin (p : ℕ) : Prop :=
  ∀ (I V : Type) [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
    (π : I → Prob V) (P : Prob (I → V)) (T : Fac I V) (E : Finset (Finset I))
    (B : PathBundle I V), Fintype.card I ≤ scN p 3 →
    (∀ e ∈ E, e.card = 2) → BoundedFac T E (sc p 400) →
    (∀ x, P.w x ≤ Real.exp (sc p 166) * ((Prob.pi π).w x * mulF T E x)) →
    B.Masks E → B.Dom P E → ∀ z : B.Ω, meet p ≤ B.w z →
    (B.Q z).dom (sc p 420) (Prob.pi (B.Q z).marg) →
    (∀ e ∈ E, KU (B.Q z).marg (starKernel (B.Q z)) e (1+eps p) (sc p 600)) →
    (B.Q z).avg (expRatio (B.Q z) E) ≤
      (B.Q z).avg (fun x => Real.log (P.w x / ((Prob.pi π).w x * mulF T E x))) +
      (∑ x, (Prob.pi π).w x * mulF T E x * B.lik E z x) / B.w z - 1 + 1/10

lemma thin_eventually : ∀ᶠ p : ℕ in atTop, Thin p := by
  filter_upwards [Fitting.path_one,eventually_ge_atTop 1000000000] with p hpath hl
  have hp : Large p := hl
  intro I V _ _ _ _ π P T E B hs he ht hh hm hd z hz hc hku
  have hq : (B.Q z).dom (sc p 499) (Prob.pi (B.Q z).marg) := fun x =>
    (hc x).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (hp.mono (by decide))) (Prob.nn ..))
  have hj : ∀ e ∈ E ∪ pairs (∅ : Finset I),
      KU (B.Q z).marg (kernel (B.Q z)) e (1 + (sc p 175)⁻¹) (sc p 500) := by
    intro e h
    have he' : e ∈ E := by
      rcases mem_union.mp h with h|h
      · exact h
      obtain ⟨h1,h2⟩ := mem_powersetCard.mp h
      rw [subset_empty.mp h1] at h2
      simp at h2
    rw [← to_kernel]
    exact ku_up (hku e he') (by rw [eps,one_div]) (hp.mono (by decide))
  have ha (x : I → V) (hx : 0 < P.w x) : 0 < (Prob.pi π).w x * mulF T E x :=
    pos_of_mul_pos_right (hx.trans_le (hh x)) (Real.exp_pos _).le
  have hh0 : (sc p 162)⁻¹ ≤ 1/10 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [hp.big 162])
  have h := hpath I V (hs.trans (scN_mono hp.one (by decide))) ∅ E (Or.inl rfl)
    (fun e h => mem_powersetCard.mpr ⟨subset_univ _,he e h⟩)
    (fun e h hs' => by have := he e h;rw [subset_empty.mp hs'] at this; simp at this)
    (B.Q z) hq hj (B.w z) (1/10) (B.pos z) ((B.w_le z).trans (hd.wsum_le hm))
    (hp.prob_log (B.pos z) ((B.w_le z).trans (hd.wsum_le hm)) hz)
    hh0 le_rfl P (Prob.pi π) (fun x => (Prob.pi π).w x * mulF T E x) (B.lik E z)
    (fun x => mul_nonneg (Prob.nn ..) (nonneg_prod ht x)) ha (hd z) (pi_base_empty π)
    (package_masks hp he ht hm z π)
  simp only [graph_empty] at h
  exact h

lemma entropy_budget [Nonempty V] (hp : Large p) (hthin : Thin p)
    (hs : Fintype.card I ≤ scN p 3) (he : ∀ e ∈ E, e.card = 2)
    {T : Fac I V} (ht : BoundedFac T E (sc p 400)) (hT : (Prob.pi π).avg (mulF T E) ≤ 2)
    (hh : ∀ x, P.w x ≤ Real.exp (sc p 166) * ((Prob.pi π).w x * mulF T E x))
    (hm : B.Masks E) (hd : B.Dom P E) (hw : ∀ z, meet p ≤ B.w z)
    (hc : ∀ z, (B.Q z).dom (sc p 420) (Prob.pi (B.Q z).marg))
    (hku : ∀ z, ∀ e ∈ E, KU (B.Q z).marg (starKernel (B.Q z)) e (1+eps p) (sc p 600)) :
    (∑ z, B.w z * (B.Q z).avg (fun x => max 0 (expRatio (B.Q z) E x))) ≤ sc p 167 := by
  let A (x : I → V) := (Prob.pi π).w x * mulF T E x
  have hA (x : I → V) : 0 ≤ A x := mul_nonneg (Prob.nn ..) (nonneg_prod ht x)
  let r := fun z => (B.Q z).avg (expRatio (B.Q z) E)
  have hi := path_entropy_sum (P:=P) (A:=A) B (B.lik E) r
    (ζ:=1/10) (by norm_num) hA hm.lik_mask hm.2.2 hd
    (fun z => hthin I V π P T E B hs he ht hh hm hd z (hw z) (hc z) (hku z))
  have hx (x : I → V) : Real.log (P.w x / A x) ≤ sc p 166 := by
    rcases (P.nn x).eq_or_lt with h|h
    · rw [← h,zero_div,Real.log_zero]
      exact (sc_pos ..).le
    have hpos : 0 < A x := pos_of_mul_pos_right (h.trans_le (hh x)) (Real.exp_pos _).le
    exact (Real.log_le_iff_le_exp (div_pos h hpos)).mpr ((div_le_iff₀ hpos).mpr (hh x))
  have hh' : (∑ x, B.xi x * Real.log (P.w x/A x)) ≤ sc p 166 := by
    calc
      _ ≤ ∑ x, B.xi x * sc p 166 := sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (hx x) (B.xi_nonneg _)
      _ ≤ _ := by
        rw [← sum_mul,B.xi_total]
        exact mul_le_of_le_one_left (sc_pos ..).le (hd.wsum_le hm)
  have hs' : (∑ x, A x) ≤ 2 := hT
  calc
    _ ≤ ∑ z, B.w z * (r z + 2) := sum_le_sum fun z _ =>
      mul_le_mul_of_nonneg_left (ratio_pos_cost _ _ (old_mass hp hs he (hc z) (hku z)))
        (B.pos z).le
    _ = (∑ z, B.w z * r z) + B.wsum * 2 := by
      simp only [mul_add,sum_add_distrib,← sum_mul,PathBundle.wsum]
    _ ≤ _ := by
      have h1 := hd.wsum_le hm
      have h2 : 2 * sc p 166 ≤ sc p 167 := hp.times (by decide)
      linarith only [hi,hh',hs',h1,h2,hp.big 166]

end R3.Star

end

/-!
The same likelihoods are charged twice with different fixed marginals.
The first baseline is a full graph, the second fixes the old tuple.
-/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Transfer

variable {I G V : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    [Fintype V]

def projected (B : PathBundle G V) (σ : I → G) : PathBundle I V where
  Ω := B.Ω
  w := B.w
  pos := B.pos
  Q := fun z => (B.Q z).map (fun x => x ∘ σ)
  single := fun _ _ _ => 1
  edge := fun _ _ _ => 1

def crossing (S O : Finset I) := (pairs S).filter (fun e => ¬ e ⊆ O)

def residualAt (S O : Finset I) (Q : Prob (I → V)) : ℝ :=
  Q.avg (fun x => Real.log (Q.w x / Fitting.graph Q O (crossing S O) x))

structure Ref (p : ℕ) (P : Prob (I → V)) (S O : Finset I) (r : (I → V) → ℝ) : Prop where
  factor : ∃ (P₀ : Prob (I → V)) (F : Fac I V),
    (∀ x, P₀.w x = Fitting.base P₀ O x) ∧
    BoundedFac F (visible S O) (sc p 499) ∧
    (∀ x, 0 < P.w x → 0 < P₀.w x * mulF F (visible S O) x) ∧
    (∑ x, P₀.w x * mulF F (visible S O) x) ≤ 1 + (sc p 162)⁻¹ ∧
    (∀ x, 0 < P.w x → Real.log (P.w x / (P₀.w x * mulF F (visible S O) x)) = r x)

structure Seen (P : Prob (I → V)) (B : PathBundle I V) (S O : Finset I) : Prop where
  masks : ∃ f : B.Ω → Fac I V, (∀ z, BoundedFac (f z) (visible S O) 0) ∧
    (∀ x, ∑ z, mulF (f z) (visible S O) x ≤ 1) ∧
    ∀ z x, B.w z * (B.Q z).w x ≤ mulF (f z) (visible S O) x * P.w x

structure Posterior (p : ℕ) (χ : ℝ) (B : PathBundle I V) : Prop where
  lower : 1-4*χ ≤ B.wsum
  pos : 0 < χ
  size : Fintype.card I ≤ scN p 4
  upper : ∀ z, B.w z ≤ 1
  sharp : ∀ z, Real.log (2+Real.log (1/B.w z)) ≤ sc p 499
  cap : ∀ z, (B.Q z).dom (sc p 499) (Prob.pi (B.Q z).marg)
  ku : ∀ z, ∀ e ∈ pairs univ, KU (B.Q z).marg (kernel (B.Q z)) e
    (1 + (sc p 175)⁻¹) (sc p 500)

lemma crossed_edges (S O : Finset I) : crossing S O ⊆ pairs univ := by
  intro e he
  exact mem_powersetCard.mpr ⟨subset_univ e,
    (mem_powersetCard.mp (mem_filter.mp he).1).2⟩

omit [Fintype I] [DecidableEq I] [Fintype V] in
lemma trim_fac {F M : Fac I V} {E : Finset (Finset I)} {L : ℝ}
    (hf : BoundedFac F E L) (hm : BoundedFac M E 0) :
    BoundedFac (fun e x => F e x * M e x) E L ∧
      ∀ x, mulF (fun e x => F e x * M e x) E x = mulF F E x * mulF M E x := by
  constructor
  · intro e he
    refine ⟨fun x y h => congrArg₂ (· * ·) ((hf e he).1 x y h) ((hm e he).1 x y h), ?_⟩
    intro x
    obtain ⟨hx,hx'⟩ := (hf e he).2 x
    obtain ⟨hy,hy'⟩ := (hm e he).2 x
    rw [Real.exp_zero] at hy'
    exact ⟨mul_nonneg hx hy, (mul_le_of_le_one_right hx hy').trans hx'⟩
  · exact fun x => prod_mul_distrib

omit [Fintype I] [DecidableEq I] [Fintype V] in
lemma fac_mask {M : Fac I V} {E : Finset (Finset I)} (hm : BoundedFac M E 0) :
    Mask (mulF M E) := by
  intro x
  have hp (e) (he : e ∈ E) : 0 ≤ M e x := ((hm e he).2 x).1
  refine ⟨prod_nonneg hp, prod_le_one₀ hp ?_⟩
  intro e he
  exact ((hm e he).2 x).2.trans_eq Real.exp_zero

def PathAt (p : ℕ) : Prop :=
  ∀ (I V : Type) [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
    (P : Prob (I → V)) (B : PathBundle I V) (S O : Finset I)
    (r : (I → V) → ℝ) (χ : ℝ), Posterior p χ B →
    (O = ∅ ∨ (univ \ O).card = 1) → Ref p P S O r → Seen P B S O →
    (∑ z, B.w z * residualAt S O (B.Q z)) ≤
      P.avg r + 6*Real.sqrt χ + 4*χ + 3*(sc p 162)⁻¹

theorem path_at : ∀ᶠ p : ℕ in atTop, PathAt p := by
  filter_upwards [Fitting.path_one, Params.sc_large (i := 162) (by decide) 10] with p hp hs
  intro I V fi di fv nv P B S O r χ hb ho ha hv
  obtain ⟨P₀, F, h₀, hf, hpos, hmass, hr⟩ := ha.factor
  obtain ⟨M, hm, hsum, hdom⟩ := hv.masks
  let A := fun x => P₀.w x * mulF F (visible S O) x
  have hnn : ∀ x, 0 ≤ A x := fun x =>
    mul_nonneg (P₀.nn x) (prod_nonneg fun e he => ((hf e he).2 x).1)
  have heq : P.avg (fun x => Real.log (P.w x / A x)) = P.avg r :=
    Opt.avg_eq hr
  have hζ0 : 0 ≤ (sc p 162)⁻¹ := inv_nonneg.mpr (Params.sc_pos p 162).le
  have hζ : (sc p 162)⁻¹ ≤ 1/10 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hs
  rw [← heq]
  refine path_entropy_restore (P := P) (A := A) B
    (fun z => mulF (M z) (visible S O)) (fun z => residualAt S O (B.Q z))
    hζ0 hζ hb.pos hnn hmass hb.lower (fun z => fac_mask (hm z)) hsum hdom ?_
  intro z
  apply hp I V hb.size O (crossing S O) ho (crossed_edges S O)
    (fun e he => (mem_filter.mp he).2) (B.Q z) (hb.cap z)
    (fun e he => hb.ku z e ((mem_union.mp he).elim (fun h => crossed_edges S O h)
      (fun h => mem_powersetCard.mpr ⟨subset_univ e,(mem_powersetCard.mp h).2⟩)))
    (B.w z) (sc p 162)⁻¹ (B.pos z) (hb.upper z) (hb.sharp z)
    le_rfl hζ P P₀ A _ hnn hpos (hdom z) h₀
  obtain ⟨ht, hv⟩ := trim_fac hf (hm z)
  refine ⟨_,ht,fun x => ?_⟩
  change _ = P₀.w x * mulF _ (visible S O) x
  rw [hv, ← mul_assoc]

lemma empty_res (O : Finset I) (y : I) (Q : Prob (I → V)) :
    residualAt (insert y O) ∅ Q = res₀ O y Q := by
  have h : crossing (insert y O) ∅ = pairs (insert y O) := by
    apply filter_true_of_mem
    intro e he h
    have := (mem_powersetCard.mp he).2
    simp [subset_empty.mp h] at this
  rw [residualAt, h]
  rfl

lemma arms_cross (O : Finset I) {y : I} (hy : y ∉ O) :
    crossing (insert y O) (univ.erase y) = arms O y := by
  ext e
  rw [crossing, mem_filter, pairs, mem_powersetCard, arms, mem_image]
  have hiff : ¬ e ⊆ univ.erase y ↔ y ∈ e := by
    simp only [Finset.subset_iff, mem_erase, mem_univ, and_true]
    grind
  rw [hiff]
  constructor
  · rintro ⟨⟨hs,hc⟩,he⟩
    have hn : (e.erase y).card = 1 := by rw [card_erase_of_mem he, hc]
    obtain ⟨i,hi⟩ := card_eq_one.mp hn
    have hi' := (mem_erase.mp (show i ∈ e.erase y by rw [hi]; simp))
    refine ⟨i, (mem_insert.mp (hs hi'.2)).resolve_left hi'.1, ?_⟩
    rw [pair_comm, ← hi]
    exact insert_erase he
  · rintro ⟨i,hi,rfl⟩
    have h : i ≠ y := fun e => hy (e ▸ hi)
    simp [insert_subset_iff, hi, h]

lemma fixed_res (O : Finset I) {y : I} (hy : y ∉ O) (Q : Prob (I → V)) :
    residualAt (insert y O) (univ.erase y) Q = res₁ O y Q := by
  rw [residualAt, arms_cross O hy]
  rfl

end R3.Transfer

end

/-! From a test on replicated positions to a valid trial. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Pressure
open Params Promotion

section
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
  {A B : OptProblem I V} {p k : ℕ}

private theorem point_positive {Ω : Type} [Fintype Ω] (P : Prob Ω)
    (X : Ω → ℝ) (h : 0 < P.avg X) : ∃ x, 0 < P.w x ∧ 0 < X x := by
  by_contra! hn
  have he := P.avg_mono_w (f:=X) (g:=fun _ => 0) (fun x hx => hn x hx)
  exact (not_le_of_gt h) (he.trans_eq P.avg_zero)

theorem positive_good {Z : OptResult A} {m : I → I}
    (mv : Move Z B m) (D : ℝ) (K : Fac I V) (ev : (I → V) → Prop)
    (h : 0 < B.prior.avg (weight Z D B m K ev)) (hh : ∀ x, ev x → B.hard x) : B.Good := by
  obtain ⟨x,hp,hx⟩ := point_positive B.prior _ h
  apply mv.good
  refine ⟨x,hp,hh x ?_⟩
  by_contra he
  simp [weight,he] at hx

omit [Nonempty V] in
theorem price_tiny (B : OptProblem I V) (hp : 1000 ≤ p) (hb : B.Good)
    (ht : B.t = t p) (hη : B.η = eta p) :
    B.η * (B.edges.card:ℝ) * cap p ≤ 1 := by
  have hl := edges_size hb
  rw [ht,t_cast] at hl
  have ht' := sc_mono (by omega : 1 ≤ p) (by decide : 3 ≤ 400)
  have h₀ : (B.edges.card:ℝ)*cap p ≤ sc p 740 :=
    calc
      _ ≤ (sc p 400)^2 * (sc p 400) :=
        mul_le_mul_of_nonneg_right (hl.trans (pow_le_pow_left₀ (sc_pos ..).le ht' 2)) (sc_pos ..).le
      _ ≤ _ := by rw [← pow_succ]; exact sc_pow_le (by omega) (by decide) (by omega)
  rw [hη,eta,Real.exp_neg,mul_assoc,← div_eq_inv_mul,div_le_iff₀ (Real.exp_pos _),one_mul]
  exact h₀.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

theorem unit_graph (Z : OptResult A) {m : I → I} (mv : Move Z B m) (x : I → V) :
    mulF (graph Z m (fun _ _ => 1)) B.edges x =
      mulF (relabelFac m Z.K) (Copies.retained m A.edges) x := by
  unfold mulF
  rw [← prod_sdiff mv.pairs]
  have h0 (e) (he : e ∈ B.edges \ Copies.retained m A.edges) :
      graph Z m (fun _ _ => 1) e x = 1 := by
    simp only [graph,ite_eq_right (mem_sdiff.mp he).2]
  rw [prod_eq_one h0,one_mul]
  exact prod_congr rfl fun _ h => by simp only [graph,ite_eq_left h]

omit [Nonempty V] in
theorem unit_extra (A : OptProblem I V) {B : OptProblem I V} (hb : B.Good) (m : I → I) :
    Extra A B m (fun _ _ => 1) (fun _ _ => 1) (fun _ => 0) := by
  refine ⟨fun e he => (OptProblem.one_template hb) e (mem_sdiff.mp he).1,?_⟩
  intro e he x _
  simp

theorem unit_trial (Z : OptResult A) (hp : 1000 ≤ p) (hk : k ≤ p)
    (H : Post p k Z) (he : OptEstimates p k Z)
    (m : I → I) (mv : Move Z B m) (hπ : B.π = Z.ν ∘ m) (ht : B.t = A.t)
    (hη : B.η = A.η) (ev : (I → V) → Prop) (D₀ : ℝ)
    (hmass : Real.exp (-(copyCost p)) ≤
      (Prob.pi (Z.ν ∘ m)).avg (fun x => if ev x then
        view m univ A.edges A.faces Z.K (Z.F (energy p k)) x else 0))
    (hdata : ∀ x, ev x → B.hard x ∧
      (∀ e ∈ Copies.retained m A.edges, 0 < relabelFac m Z.Mdagger e x) ∧
      score Z (energy p k) m x ≤ D₀) :
    ∃ T : OptTrial B, B.energy T.Q T.M ≤ D₀ + copyCost p + 10*((t p:ℝ)+1)^3 := by
  let one : Fac I V := fun _ _ => 1
  have hpr : B.prior = Prob.pi (Z.ν ∘ m) := by rw [OptProblem.prior,hπ]
  have hu : mulF (graph Z m one) B.edges =
      mulF (relabelFac m Z.K) (Copies.retained m A.edges) := funext (unit_graph Z mv)
  have hwt : weight Z (energy p k) B m one ev =
      fun x => if ev x then view m univ A.edges A.faces Z.K (Z.F (energy p k)) x else 0 := by
    funext x
    rw [weight,hu,view,slots_univ,slots_univ]
  have hm : Real.exp (-(copyCost p)) ≤ B.prior.avg (weight Z (energy p k) B m one ev) := by
    rwa [hpr,hwt]
  have hg := positive_good mv _ one ev ((Real.exp_pos _).trans_le hm) (fun x h => (hdata x h).1)
  have hbd : BoundedFac (graph Z m one) B.edges (cap p) := by
    intro e he'
    by_cases h0 : e ∈ Copies.retained m A.edges
    · unfold graph
      rw [ite_eq_left h0]
      exact he.bounded.relabel m (Copies.retained m A.edges)
        (fun _ h => (Copies.retained_iff.mp h).1) e h0
    · unfold graph
      rw [ite_eq_right h0]
      exact ⟨fun _ _ _ => rfl,fun _ => ⟨zero_le_one,Real.one_le_exp_iff.mpr (sc_pos ..).le⟩⟩
  have hn : B.prior.avg (mulF (graph Z m one) B.edges) ≤ 2 := by
    rw [hpr,hu]
    exact graph_bound Z hp hk H he m
  have ht' := ht.trans H.sz
  have htiny := price_tiny B hp hg ht' (hη.trans H.eta)
  have hr : Ready Z (energy p k) B m one ev D₀ (copyCost p) (cap p) := by
    refine ⟨hbd,(sc_pos ..).le,hn,htiny,hm,?_⟩
    intro x _ hx
    apply hdata
    by_contra hh
    simp only [weight,ite_eq_right hh,lt_self_iff_false] at hx
  obtain ⟨T,hT⟩ := weightedtrial Z _ B m one one _ ev D₀ (copyCost p)
    (cap p) mv (unit_extra A hg m) hr
  exact ⟨T,by simpa only [ht',sum_const_zero,add_zero] using hT⟩

end
end R3.Pressure

end

/-!
Preliminary experiment on the old graph, §6 of Hexagon 2612.02598v2.
The inactive positions are kept in the sample space, with their original
independent laws. This allows the conditional densities to be reinserted.
-/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Star
open Params

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {p n : ℕ} {χ b : ℝ}
variable {a : I → ℝ} {π : I → Prob V} {P Q : Prob (I → V)}
variable {E : Finset (Finset I)} {e : Finset I} {O S : Finset I}
variable {H : I → (I → V) → ℝ} {B : PathBundle I V}
variable (A : StarInput p χ I V)

include A in
lemma sm_pos : 0 < χ :=
  (pow_pos (inv_pos.mpr (sc_pos p 162)) 2).trans_le A.small.1

include A in
lemma sm_upper (hp : Large p) : χ ≤ 1/100 := by
  refine A.small.2.trans ?_
  rw [inv_pow,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith [hp.big 142])

include A in
lemma sm_loss (hp : Large p) : 10*loss p ≤ χ := by
  refine le_trans ?_ A.small.1
  rw [loss,inv_pow,← one_div,← mul_div_assoc,mul_one,
    div_le_div_iff₀ (sc_pos ..) (pow_pos (sc_pos ..) _),one_mul]
  exact hp.mult (by decide)

lemma core_edges (e : Finset I) (he : e ∈ pairs A.O) : e.card = 2 :=
  (mem_powersetCard.mp he).2

lemma core_fac : BoundedFac A.H (pairs A.O) (sc p 400) :=
  fun _ he => A.boundedH _ (A.base he)

lemma core_nn (x : I → V) : 0 ≤ kg A.H A.O x := nonneg_prod (core_fac A) x

lemma core_dep : Depends A.O (kg A.H A.O) := by
  intro x y hxy
  exact prod_congr rfl fun e he => ((core_fac A) e he).1 x y fun i hi =>
    hxy _ ((mem_powersetCard.mp he).1 hi)

def clipped (x : I → V) := min (A.tO x) (Real.exp (sc p 165) * kg A.H A.O x)
def seedMass := (Prob.pi A.π).avg (clipped A)

lemma clipped_dep : Depends A.O (clipped A) := by
  intro x y hh
  rw [clipped,clipped,A.tdep _ _ hh,core_dep A _ _ hh]

lemma clipped_nn (x : I → V) : 0 ≤ clipped A x :=
  le_min (A.tnn x) (mul_nonneg (Real.exp_pos _).le (core_nn A x))

lemma seed_low : 1 - χ ≤ seedMass A := by
  unfold seedMass
  rw [← A.rnorm _ (clipped_dep A)]
  refine A.mass.trans (sum_le_sum fun x _ => ?_)
  change A.T.w x * (if A.good x then 1 else 0) ≤ _
  by_cases hg : A.good x
  · simp only [hg,ite_true,mul_one,A.source]
    rw [clipped, min_eq_left (A.tbound _ hg),mul_assoc]
  · rw [ite_eq_right hg,mul_zero]
    exact mul_nonneg (Prob.nn ..) (mul_nonneg (clipped_nn A x) (A.rnn x))

lemma seed_high : seedMass A ≤ 1 := by
  refine ((Prob.pi A.π).avg_mono (g:=A.tO) (fun x => min_le_left ..)).trans ?_
  rw [← A.rnorm _ A.tdep,← A.T.total]
  exact (sum_congr rfl fun x _ => by rw [A.source,mul_assoc]).le

lemma seed_pos (hp : Large p) : 0 < seedMass A :=
  lt_of_lt_of_le (by linarith [sm_upper A hp]) (seed_low A)

def start (hp : Large p) : Prob (I → V) where
  w x := (Prob.pi A.π).w x * clipped A x / seedMass A
  nn x := div_nonneg (mul_nonneg (Prob.nn ..) (clipped_nn ..)) (seed_pos A hp).le
  total := by rw [← sum_div];exact div_self (seed_pos A hp).ne'

lemma start_cap (hp : Large p) (x : I → V) :
    (start A hp).w x ≤ Real.exp (sc p 166) * ((Prob.pi A.π).w x * kg A.H A.O x) := by
  have h1 : 2 * Real.exp (sc p 165) ≤ Real.exp (sc p 166) := by
    calc
      _ ≤ Real.exp 1 * Real.exp (sc p 165) := mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp 1]) (Real.exp_pos _).le
      _ ≤ _ := by
        rw [← Real.exp_add]
        have hs : 2 * sc p 165 ≤ sc p 166 := hp.times (by decide)
        exact Real.exp_le_exp.mpr (by linarith [sc_one p 165])
  have hv := (Prob.pi A.π).nn x
  have hg := core_nn A x
  change (Prob.pi A.π).w x * clipped A x / seedMass A ≤ _
  calc
    _ ≤ ((Prob.pi A.π).w x * (Real.exp (sc p 165) * kg A.H A.O x)) / (1/2) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (min_le_right ..) hv)
        (by norm_num) (by linarith [seed_low A,sm_upper A hp])
    _ = (2 * Real.exp (sc p 165)) * ((Prob.pi A.π).w x * kg A.H A.O x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (mul_nonneg hv hg)

lemma start_raw (hp : Large p) : (start A hp).dom (sc p 405) (Prob.pi A.π) := by
  have hd := hp.card A.size (core_edges A)
  have he : sc p 166 + (pairs A.O).card * sc p 400 ≤ sc p 405 := by
    have hm := hd.trans (hp.mono (j:=400) (by decide))
    have hm' := mul_le_mul_of_nonneg_right hm (sc_pos p 400).le
    nlinarith only [hm',hp.mono (i:=166) (j:=400) (by decide),sc_one p 400,
      show 2 * (sc p 400)^2 ≤ sc p 405 from hp.mult (by decide)]
  intro x
  have hn := (Prob.pi A.π).nn x
  refine (start_cap A hp x).trans ?_
  calc
    _ ≤ Real.exp (sc p 166) * ((Prob.pi A.π).w x *
        Real.exp ((pairs A.O).card * sc p 400)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (upper_prod (core_fac A) x) hn)
        (Real.exp_pos _).le
    _ = Real.exp (sc p 166 + (pairs A.O).card * sc p 400) * (Prob.pi A.π).w x := by
      rw [Real.exp_add];ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) hn

def First (hp : Large p) (B : PathBundle I V) : Prop :=
  Step p 630 A.a A.π (start A hp) (pairs A.O) A.O ∅ (fun _ _ => 0) (sc p 405) B

lemma first_exists (go : Engine I V) (hp : Large p) : ∃ B, First A hp B := by
  refine run_step (W:=fun _ _ => 0) go hp A.coeff A.size (by decide) (by decide)
    (sc_one ..) (hp.mono (by decide)) (fun e he =>
      ⟨(mem_powersetCard.mp he).2,(mem_powersetCard.mp he).1⟩)
    (start_raw A hp) ?_ (by simp)
  exact ⟨fun x => clipped A x / seedMass A,
    fun x y hh => congrArg (· / seedMass A) (clipped_dep A _ _ hh),
    fun x => (mul_div_assoc ..)⟩

variable {A}
namespace First
variable {hp : Large p} (s : First A hp B)

lemma out (s : First A hp B) :
    Step p 630 A.a A.π (start A hp) (pairs A.O) A.O ∅ (fun _ _ => 0) (sc p 405) B := s

include s
lemma acap (z : B.Ω) : (B.Q z).dom (sc p 406) (Prob.pi (B.Q z).marg) := by
  intro x
  refine (s.out.cap z x).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Prob.nn ..))
  linarith [hp.mono (i:=180) (j:=405) (by decide),
    show 2 * sc p 405 ≤ sc p 406 from hp.times (by decide)]

lemma cap (z : B.Ω) : (B.Q z).dom (sc p 420) (Prob.pi (B.Q z).marg) :=
  fun x => (s.acap z x).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (hp.mono (by decide))) (Prob.nn ..))

lemma ku (z : B.Ω) (e : Finset I) (he : e ∈ pairs A.O) :
    KU (B.Q z).marg (starKernel (B.Q z)) e (1+eps p) (sc p 600) :=
  s.out.ku hp (by decide) A.coeff z he (core_edges A _ he)

lemma spent [Nonempty V] (ht : Thin p) :
    (∑ z, B.w z * (B.Q z).avg (fun x => max 0 (expRatio (B.Q z) (pairs A.O) x))) ≤ sc p 167 :=
  entropy_budget hp ht A.size (core_edges A) (core_fac A) A.core
    (start_cap A hp) s.out.masks s.out.dom s.out.prob s.cap s.ku

lemma lik_dep (z : B.Ω) : Depends A.O (B.lik (pairs A.O) z) := by
  intro x y h
  apply congrArg₂ (· * ·)
  · refine prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ A.O
    · rw [h i hi]
    · rw [(s.out.fixed _ _ hi).1]
  · exact prod_congr rfl fun e he => (s.out.masks.2.1 z e he).1 x y
      (fun i hi => h i ((mem_powersetCard.mp he).1 hi))

lemma old_form (z : B.Ω) : ∃ f : (I → V) → ℝ, Depends A.O f ∧
    ∀ x, (B.Q z).w x = (Prob.pi A.π).w x * f x := by
  refine ⟨fun x => B.lik (pairs A.O) z x * clipped A x / (B.w z * seedMass A),?_,?_⟩
  · intro x y h
    dsimp only
    rw [s.lik_dep _ x y h,clipped_dep A x y h]
  intro x
  have h := s.out.exactLaw z x
  change B.w z * (B.Q z).w x = B.lik (pairs A.O) z x *
    ((Prob.pi A.π).w x * clipped A x / seedMass A) at h
  have hw := B.pos z
  have hm := seed_pos A hp
  field_simp at h ⊢
  linarith only [h]

lemma pi_form (z : B.Ω) : ∃ g : (I → V) → ℝ, Depends A.O g ∧ (∀ x, 0 ≤ g x) ∧
    ∀ x, (Prob.pi (B.Q z).marg).w x = (Prob.pi A.π).w x * g x := by
  let r := fun (x : I → V) (i : I) =>
    if i ∈ A.O then ((B.Q z).marg i).w (x i) / (A.π i).w (x i) else 1
  refine ⟨fun x => ∏ i, r x i,?_,?_,?_⟩
  · intro x y h
    exact prod_congr rfl fun i _ => by
      by_cases hi : i ∈ A.O
      · simp only [r,h i hi]
      · simp only [r,hi,ite_false]
  · intro x
    exact prod_nonneg fun i _ => by
      unfold r
      split
      · exact div_nonneg (Prob.nn ..) (Prob.nn ..)
      · norm_num
  intro x
  change (∏ i, ((B.Q z).marg i).w (x i)) = (∏ i, (A.π i).w (x i)) * ∏ i, r x i
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  unfold r
  split
  · rcases eq_or_ne ((A.π i).w (x i)) 0 with hx|hx
    · rw [hx,zero_mul]
      exact le_antisymm (by simpa only [hx,mul_zero] using s.out.marginal z i (x i))
        (Prob.nn ..)
    exact (mul_div_cancel₀ _ hx).symm
  next hi => rw [(s.out.fixed z i hi).2,mul_one]

lemma tilted_avg (z : B.Ω) (g : (I → V) → ℝ) (hg : Depends A.O g) :
    (B.Q z).avg (fun x => g x * A.R x) = (B.Q z).avg g := by
  obtain ⟨f,hf,he⟩ := s.old_form z
  have h := A.rnorm (fun x => f x * g x) (fun x y hxy =>
    congrArg₂ (· * ·) (hf x y hxy) (hg x y hxy))
  simpa only [Prob.avg,he,mul_assoc] using h

lemma total (z : B.Ω) : (B.Q z).avg A.R = 1 := by
  simpa only [one_mul,Prob.avg_one] using s.tilted_avg z (fun _ => 1) (fun _ _ _ => rfl)

lemma g_dep (z : B.Ω) : Depends A.O (kg (starKernel (B.Q z)) A.O) := by
  have hb := kernel_bound (s.cap z) (pairs A.O)
  exact fun x y h => prod_congr rfl fun e he => (hb e he).1 x y
    (fun i hi => h i ((mem_powersetCard.mp he).1 hi))

lemma old_spend (z : B.Ω) :
    (B.Q z).avg (fun x => max 0 (expRatio (B.Q z) (pairs A.O) x) * A.R x) =
      (B.Q z).avg (fun x => max 0 (expRatio (B.Q z) (pairs A.O) x)) := by
  obtain ⟨f,hf,hQ⟩ := s.old_form z
  obtain ⟨g,hg,_,hq⟩ := s.pi_form z
  let d (x : I → V) := max 0 (Real.log (f x / (g x * kg (starKernel (B.Q z)) A.O x)))
  have hd : Depends A.O d := by
    intro x y hxy
    unfold d
    rw [hf x y hxy,hg x y hxy,s.g_dep z x y hxy]
  have hd' (x : I → V) (hx : 0 < (B.Q z).w x) :
      max 0 (expRatio (B.Q z) (pairs A.O) x) = d x := by
    have hi : (Prob.pi A.π).w x ≠ 0 := by
      intro h
      rw [hQ x,h,zero_mul] at hx
      exact lt_irrefl _ hx
    rw [expRatio,hQ x,hq x,mul_assoc,mul_div_mul_left _ _ hi]
    rfl
  have ha := s.tilted_avg z d hd
  exact le_antisymm
    (((B.Q z).avg_mono_w (fun x hx => (congrArg (· * A.R x) (hd' x hx)).le)).trans
      (ha.le.trans ((B.Q z).avg_mono_w (fun x hx => (hd' x hx).symm.le))))
    (((B.Q z).avg_mono_w (fun x hx => (hd' x hx).le)).trans
      (ha.ge.trans ((B.Q z).avg_mono_w
        (fun x hx => (congrArg (· * A.R x) (hd' x hx)).symm.le))))

end First
end R3.Star

end

/-! The arm tilt is controlled relative to a pair of new reference laws,
even when the marginal density ratios are arbitrarily large. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Transfer

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : OptProblem I V}

def pad (O : Finset I) (y : I) (v₀ : V) (x : I → V) : I → V :=
  splice (insert y O) x (fun _ => v₀)

structure Change (p : ℕ) (Z : OptResult A) (y : I) (P : Prob (I → V))
    (h : (I → V) → ℝ) : Prop where
  nn : ∀ x, 0 ≤ h x
  tilt : ∀ x, P.w x = h x * Z.Q.w x
  arm : (∀ x, h x = 1) ∨
    ∃ i ∈ A.old, Depends {i,y} h ∧
      (∀ x, 0 < h x → basic p Z y i x) ∧
      ∃ μ ν : Prob V, ∀ x,
        h x * Z.K {i,y} x * (Z.ν i).w (x i) * (Z.ν y).w (x y) ≤
          Real.exp (sc p 401) * μ.w (x i) * ν.w (x y)

end R3.Transfer

end

/-! Relabelling a single posterior and charging all old edges only once. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Transfer

variable {I G V : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    [Fintype V] {p : ℕ} {χ : ℝ}

structure Route (S : StarInput p χ G V) (I : Type) [Fintype I] [DecidableEq I] where
  A : OptProblem I V
  y : I
  σ : I → G
  inj : Function.Injective σ
  mem : y ∈ A.future
  size : Fintype.card I + 1 ≤ A.t
  fut : 2 ≤ A.future.card
  t : A.t = Params.t p
  be : A.β = Params.beta p
  gap : A.g = Params.gap p
  eta : A.η = Params.eta p
  rates : ∀ i, 0 < A.α i ∧ A.α i < A.β/2
  same : ∀ j ∈ A.future, A.α j = A.α y
  Lold : ∀ e ∈ pairs A.old, A.L e = Params.oldCap p
  Larm : ∀ i ∈ A.old, ∀ j ∈ A.future, 0 ≤ A.L {i,j} ∧ A.L {i,j} = A.L {i,y}
  swap : interchangeable A
  eq_a : ∀ i ∈ insert y A.old, S.a (σ i) = A.α i / (A.t : ℝ)^2
  old_image : ∀ e ∈ pairs A.old, e.image σ ∈ S.old
  mix_image : ∀ e ∈ arms A.old y, e.image σ ∈ S.mix ∧ S.L (e.image σ) + sc p 220 ≤ A.L e
  dummy : ∀ i ∈ A.future, i ≠ y → ∀ x z, S.good x → S.good z → x (σ i) = z (σ i)
  support : ∀ x, S.good x → ∃ z, A.hard z ∧ ∀ i ∈ insert y A.old, z i = x (σ i)

variable {S : StarInput p χ G V}

namespace Route
variable (R : Route S I)

def take (Q : Prob (G → V)) : Prob (I → V) := Q.map (fun x => x ∘ R.σ)

def prior (Q : Prob (G → V)) (i : I) : Prob V :=
  if i ∈ R.A.future then (R.take Q).marg R.y else (R.take Q).marg i

def trialProblem (Q : Prob (G → V)) : OptProblem I V :=
  { R.A with π := R.prior Q }

def ref (i : I) : Prob V :=
  if i ∈ R.A.future then S.π (R.σ R.y) else S.π (R.σ i)

def burden (Q : Prob (G → V)) : ℝ :=
  ∑ e ∈ pairs R.A.old, mutInfo (R.take Q) e

def band : Finset (Finset G) := (pairs R.A.old).image (fun e => e.image R.σ)

end Route

def regulated (S : StarInput p χ G V) : Prop :=
  ∀ x, S.good x → Real.log (mulF S.H S.old x) + sc p 250 ≤ Params.oldCap p

end R3.Transfer

end

/-! Whenever the lower tail has excess mass, choose representatives
on at most three roles and build a cheaper trial on the adjusted site. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Pressure
open Params Promotion

variable {q n a p k : ℕ} {V : Type} [Fintype V] [Nonempty V]
  {A : OptProblem (Pos q n a) V} {c : Finset V → Bool} {E : Fin q → V → V → Prop}
  {L C S R : Finset (Role q n)} {gate : Gate q n a V}

private theorem comparison_data (p : ℕ) (Z : OptResult A) (D J₀ D₀ : ℝ)
    (hC : C ⊆ L) (hA : A.future = future a L) (hh : A.hard = hard c E L C gate)
    (rep : Role q n → Fin a) (sel : Option (Pos q n a)) (hsel : ∀ y ∈ sel, y ∈ future a L)
    (x : Pos q n a → V)
    (h : let m := relabel L S rep sel
         ∀ r, Picks m r → certified Z D J₀ m (x ∘ r) ∧ reps Z D m (x ∘ r) < D₀) :
    let m := relabel L S rep sel
    (adjust p Z c E L C S gate rep sel).hard x ∧
      (∀ e ∈ Copies.retained m A.edges, 0 < relabelFac m Z.Mdagger e x) ∧
      score Z D m x ≤ D₀ := by
  let m := relabel L S rep sel
  have local_test (T : Finset (Pos q n a)) (hc : T.card ≤ 3) (hi : Set.InjOn m T)
      (ha : A.allowed (T.image m)) :
      ∃ y, localOK Z D J₀ (T.image m) y ∧ ∀ i ∈ T, y (m i) = x i := by
    obtain ⟨r,hr,ht⟩ := extend_choice m T hi
    exact ⟨x ∘ r, (h r hr).1 _ (card_image_le.trans hc) ha (image_mono _ (subset_univ _)),
      fun i hi' => congrArg x (ht i hi')⟩
  refine ⟨hard_copy hC rep sel hsel ?_,?_,?_⟩
  · intro _ T hc _ hi ha
    obtain ⟨y,hy,ht⟩ := local_test T hc hi (by rw [OptProblem.allowed,hA]; exact ha)
    obtain ⟨z,hz,hzt⟩ := witness Z.Q _ y hy.1
    exact ⟨z,hh ▸ Z.hard z hz,fun i hi' => (hzt _ (mem_image_of_mem m hi')).trans (ht i hi')⟩
  · intro e he
    obtain ⟨he,hi⟩ := Copies.retained_iff.mp he
    have hc : e.card ≤ 3 := by
      rw [← card_image_iff.mpr hi,(simple A).1 _ he]
      decide
    obtain ⟨y,hy,ht⟩ := local_test e hc hi (mem_filter.mp he).2
    rw [relabel_eq (Mdagger_dep Z he) hi x y ht]
    exact (hy.2.1 he).2.1
  · change score Z D m x ≤ D₀
    rw [← score_expect Z D m x,← (Prob.pi (Copies.selector m)).avg_const D₀]
    apply Prob.avg_mono_w
    intro r hr
    refine (h r ?_).2.le
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact Copies.selector_lifts _ _ hr _ ⟨j,Copies.fiber_iff.mpr rfl⟩

theorem low_from_no_cheap (Z : OptResult A) (hp : 1000 ≤ p) (hk1 : 1 ≤ k) (hk : k ≤ p)
    (ha : 2 ≤ a) (H : Post p k Z) (he : OptEstimates p k Z) (scale : ScoreScale p k)
    (mov : MovesAt p) (hC : C ⊆ L) (hR : R ⊆ L) (hA : A.future = future a L)
    (hh : A.hard = hard c E L C gate) (A₀ : ℝ) (hA₀ : 1 ≤ A₀)
    (hn : ¬Cheap p Z c E L C R gate A₀) (i₀ : Fin a) :
    LowBound p k Z A₀ (roles L R i₀) := by
  intro U hc hu
  by_contra! hbad
  have mass := copy_bad Z hp hk H he scale A₀ _ U hu hc hbad
  obtain ⟨S,rep,sel,hSR,hsize,hsel,hzero,hm⟩ := represent_small hu
  rw [hm] at mass
  have hsel' : ∀ y ∈ sel, y ∈ A.future := by rw [hA]; exact hsel
  have mv := (mov Z hk1 hk ha H he c E L C gate hC hA hh).1
    S rep sel (hSR.trans hR) hsel'
  let ev := allTests (relabel L S rep sel) univ (BadLow p k Z A₀ (roles L R i₀) U)
  let D₀ := Z.E - debit A₀ U - (t p:ℝ)^5
  have ready := unit_trial Z hp hk H he _ mv rfl rfl rfl ev D₀ mass
  have ht : ∀ x, ev x → ∀ r, Picks (relabel L S rep sel) r →
      certified Z (energy p k) (floorCost p) (relabel L S rep sel) (x ∘ r) ∧
      reps Z (energy p k) (relabel L S rep sel) (x ∘ r) < D₀ := by
    intro x hx r hr
    have ht := hx r (fun i hi => ⟨mem_univ _,hr i hi⟩)
    dsimp only [BadLow] at ht
    rw [hm] at ht
    exact ht
  obtain ⟨T,hT⟩ := ready fun x hx => comparison_data (S:=S) p Z _ _ D₀ hC hA hh rep sel hsel x (ht x hx)
  apply hn
  refine ⟨S,rep,sel,hSR,hsize.trans hc,hsel',T,?_⟩
  have hdebit : (if S = ∅ ∧ sel = none then 1 else A₀) ≤ debit A₀ U := by
    by_cases he : U = ∅
    · rw [debit,ite_eq_left he,ite_eq_left (hzero he)]
    rw [debit,ite_eq_right he]
    split
    · exact hA₀
    exact le_rfl
  have hpow : 0 < ((t p:ℝ)+1)^3 := by positivity
  unfold D₀ copyCost at hT
  linarith only [hdebit,hT,scale.h2,hpow]

end R3.Pressure

end

/-! Installing a packet when the cheaper comparison does not occur.
The penalty charged for the conditioning and all new edges fits inside
half the insertion budget. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Pressure
open Params

private theorem amount_bound {t d b e w : ℝ} (ht : 1000 ≤ t) (hd : 1 ≤ d)
    (hw : w ≤ t^2) (hb : t^150*d ≤ b/10) :
    e - 1 + t^132 * (1+1) + (d+8) + 10*(t+1)^3 + w*(d+1) ≤ e + b/2 := by
  have ht' : 1 ≤ t := by linarith
  have ht₀ : 0 ≤ t := zero_le_one.trans ht'
  let z := t^132*d
  have hpow : 1 ≤ t^132 := one_le_pow₀ ht'
  have hz : t^132 ≤ z := le_mul_of_one_le_right (by positivity) hd
  have hd' : d ≤ z := le_mul_of_one_le_left (by linarith) hpow
  have hcube : (t+1)^3 ≤ 8*z := by
    calc
      _ ≤ (2*t)^3 := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = 8*t^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((pow_le_pow_right₀ ht' (by decide : 3 ≤ 132)).trans hz) (by norm_num)
  have hw' : w*(d+1) ≤ 2*z := by
    calc
      _ ≤ t^132*(d+1) := mul_le_mul_of_nonneg_right
        (hw.trans (pow_le_pow_right₀ ht' (by decide : 2 ≤ 132))) (by linarith)
      _ ≤ t^132*(2*d) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by unfold z;ring
  have hbig : 1000*z ≤ b/10 := by
    have haux : 1000*t^132 ≤ t^150 :=
      calc
        _ ≤ t*t^132 := mul_le_mul_of_nonneg_right ht (by positivity)
        _ = t^133 := (pow_succ' t 132).symm
        _ ≤ _ := pow_le_pow_right₀ ht' (by decide : 133 ≤ 150)
    unfold z
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right haux (by linarith)).trans hb
  linarith only [hbig, hw', hcube, hpow, hz, hd']

private theorem packet_fee (d : ℝ) : Real.exp (-(d+8)) ≤ Real.exp (-d) / 8 := by
  rw [neg_add,Real.exp_add,Real.exp_neg 8,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num)
    (by linarith only [Real.add_one_le_exp 8])

theorem insertion_given : ∀ᶠ p : ℕ in atTop, OptAt p → ComparisonAt p → InsertionAt p := by
  filter_upwards [eventually_ge_atTop 1000,score_scale,product_estimate,moves_at,insert_mass,
    insert_charge] with p hp hscale hprod hmov hmass hcharge
  intro opt compare V _ _ q n a k hk1 hk ha A Z H c E L C gate r i₀ hC hr hn hf hh hrate
  rcases compare V q n a k hk1 hk ha A Z H c E L C {r} gate hC
      (singleton_subset_iff.mpr hr) hf hh 1 le_rfl with cheap | hg
  · exact Or.inl cheap
  have he := opt _ _ k hk1 hk A Z (post_scaled hp H)
  have scale := hscale k hk
  obtain ⟨S,hS,hval⟩ := hmass hprod Z hk1 hk ha H he c E L C gate r i₀ hr hf hrate hg
  refine Or.inr ⟨S,hS,?_⟩
  intro ξ hd hs F W hpk
  let B := install p Z c E L C gate r i₀ ξ
  let m := insertMap L r i₀
  let K := insertPairs r W
  let ev := insertEvent p k Z c L r i₀ F
  have hμ : Real.exp (-(dCost p k+8)) ≤ B.prior.avg (weight Z (energy p k) B m K ev) :=
    (packet_fee _).trans (hval ξ hd hs F W hpk)
  have hmv := (hmov Z hk1 hk ha H he c E L C gate hC hf hh).2 r i₀ hr hn hrate ξ hd
  have hdata := insert_data Z c E L C gate r i₀ hC hr hn hf hh ξ F W hpk
  have hgood : B.Good := positive_good hmv _ K ev ((Real.exp_pos _).trans_le hμ)
    (fun x hx => (hdata x hx).1)
  obtain ⟨⟨M,hM⟩,hcap,hnorm⟩ := hcharge Z hk1 hk ha H he c E L C gate r i₀ hr hf hrate
    ξ hd F W hpk hgood
  have ht : B.t = t p := H.sz
  have ready : Ready Z (energy p k) B m K ev (Z.E-1+spread p 1) (dCost p k+8) (cap p) := by
    refine ⟨hcap,(sc_pos ..).le,hnorm,price_tiny B hp hgood ht H.eta,hμ,?_⟩
    intro x _ hwt
    apply hdata
    change ev x
    by_contra hx
    simp only [weight,ite_eq_right hx,lt_self_iff_false] at hwt
  obtain ⟨T,hT⟩ := weightedtrial Z _ B m K M _ ev _ _ _ hmv hM ready
  have hw : ((uncharged A B m).card:ℝ) ≤ (t p:ℝ)^2 := by
    rw [← ht]
    exact (Nat.cast_le.mpr (card_le_card sdiff_subset)).trans (edges_size hgood)
  rw [ht,sum_const,nsmul_eq_mul] at hT
  refine ⟨T,hT.trans ?_⟩
  exact amount_bound (by exact_mod_cast scale.big) (d_one p k) hw scale.ins_le

end R3.Pressure

end

/-! The mass discarded after the preliminary graph experiment. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Star
open Params

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {p : ℕ} {χ : ℝ} {hp : Large p}
variable (A : StarInput p χ I V) (B : PathBundle I V)

def retain (z : B.Ω) (x : I → V) : ℝ :=
  if A.good x ∧ expRatio (B.Q z) (pairs A.O) x ≤ sc p 182 then A.R x else 0

lemma retain_nn (z : B.Ω) (x : I → V) : 0 ≤ retain A B z x := by
  rw [retain];split
  · exact A.rnn x
  · exact le_rfl

lemma retain_le (z : B.Ω) (x : I → V) : retain A B z x ≤ A.R x := by
  rw [retain];split
  · exact le_rfl
  · exact A.rnn x

def kept (z : B.Ω) := (B.Q z).avg (retain A B z)
abbrev Live := {z : B.Ω // 1/2 ≤ kept A B z}
def initial (z : B.Ω) := seedMass A * B.w z
def pre (z : B.Ω) := initial A B z * kept A B z

variable {A B}

lemma kept_pos (z : Live A B) : 0 < kept A B z.val :=
  lt_of_lt_of_le (by norm_num) z.property

def restart (z : Live A B) : Prob (I → V) where
  w x := (B.Q z.val).w x * retain A B z.val x / kept A B z.val
  nn x := div_nonneg (mul_nonneg (Prob.nn ..) (retain_nn ..)) (kept_pos _).le
  total := by rw [← sum_div]; exact div_self (kept_pos z).ne'

lemma restart_good (z : Live A B) {x : I → V} (hx : 0 < (restart z).w x) :
    0 < (B.Q z.val).w x ∧ A.good x ∧ expRatio (B.Q z.val) (pairs A.O) x ≤ sc p 182 := by
  have ht := (div_pos_iff_of_pos_right (kept_pos z)).mp hx
  have hq := pos_of_mul_pos_left ht (retain_nn ..)
  refine ⟨hq,?_⟩
  have hr := pos_of_mul_pos_right ht hq.le
  unfold retain at hr
  split at hr
  next h => exact h
  next => exact (lt_irrefl _ hr).elim

lemma restart_le (z : Live A B) (x : I → V) :
    (restart z).w x ≤ 2 * (B.Q z.val).w x * A.R x := by
  have hq := (B.Q z.val).nn x
  have ht := A.rnn x
  apply le_trans (b:=((B.Q z.val).w x * A.R x) / (1/2))
  · exact div_le_div₀ (mul_nonneg hq ht)
      (mul_le_mul_of_nonneg_left (retain_le ..) hq) (by norm_num) z.property
  exact le_of_eq (by ring)

lemma restart_price (z : Live A B) {x : I → V} (hx : 0 < (restart z).w x) :
    (B.Q z.val).w x ≤ Real.exp (sc p 182) *
      ((Prob.pi (B.Q z.val).marg).w x * kg (starKernel (B.Q z.val)) A.O x) := by
  obtain ⟨hq,_,h⟩ := restart_good z hx
  have hd := mul_pos (pi_pos hq) (mulF_pos hq (pairs A.O))
  exact (div_le_iff₀ hd).mp ((Real.log_le_iff_le_exp (div_pos hq hd)).mp h)

namespace First
variable (s : First A hp B)
include s

lemma extend_dom (z : B.Ω) (x : I → V) :
    initial A B z * ((B.Q z).w x * A.R x) ≤ B.lik (pairs A.O) z x * A.T.w x := by
  have hm := seed_pos A hp
  rw [initial,mul_assoc,← mul_assoc (B.w z),s.out.exactLaw,A.source]
  have h0 := (s.out.masks.lik_mask z x).1
  have ht := A.rnn x
  have hi : seedMass A * (start A hp).w x = (Prob.pi A.π).w x * clipped A x :=
    mul_div_cancel₀ _ hm.ne'
  calc
    _ = B.lik (pairs A.O) z x * (seedMass A * (start A hp).w x * A.R x) := by ring
    _ ≤ _ := by
      rw [hi]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (min_le_left ..) (Prob.nn ..)) ht) h0

lemma keep_dom (z : Live A B) (x : I → V) :
    pre A B z.val * (restart z).w x ≤ B.lik (pairs A.O) z.val x * A.T.w x := by
  refine le_trans ?_ (s.extend_dom z.val x)
  have hg := mul_pos (seed_pos A hp) (B.pos z.val)
  rw [pre,mul_assoc]
  change initial A B z.val * (kept A B z.val *
    ((B.Q z.val).w x * retain A B z.val x / kept A B z.val)) ≤ _
  rw [mul_div_cancel₀ _ (kept_pos z).ne']
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (retain_le ..) (Prob.nn ..)) hg.le

lemma miss :
    (∑ z, initial A B z * (B.Q z).avg (fun x => if A.good x then 0 else A.R x)) ≤ χ := by
  have ht : A.T.avg (fun x => if A.good x then 0 else 1) ≤ χ := by
    have he : A.T.avg (fun x => if A.good x then 0 else 1) + A.T.mass A.good = 1 := by
      rw [Prob.mass,← Prob.avg_add]
      convert A.T.avg_one using 2
      funext x
      split <;> norm_num
    linarith [A.mass]
  refine le_trans ?_ ht
  unfold Prob.avg
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  by_cases hg : A.good x
  · simp [hg]
  simp only [hg,ite_false,mul_one]
  refine (sum_le_sum fun z _ => s.extend_dom z x).trans ?_
  rw [← sum_mul]
  exact mul_le_of_le_one_left (A.T.nn _) (s.out.masks.2.2 x)

omit s in
private lemma point_loss (A : StarInput p χ I V) (B : PathBundle I V)
    (z : B.Ω) (x : I → V) :
    A.R x - retain A B z x ≤ (if A.good x then 0 else A.R x) +
      max 0 (expRatio (B.Q z) (pairs A.O) x) * A.R x / sc p 182 := by
  have hd := sc_pos p 182
  have ht := A.rnn x
  have hb : 0 ≤ max 0 (expRatio (B.Q z) (pairs A.O) x) * A.R x / sc p 182 :=
    div_nonneg (mul_nonneg (le_max_left ..) ht) hd.le
  by_cases hg : A.good x
  · by_cases he : expRatio (B.Q z) (pairs A.O) x ≤ sc p 182
    · simpa only [retain,hg,he,and_true,ite_true,sub_self,zero_add] using hb
    simp only [retain,hg,he,and_false,ite_false,ite_true,sub_zero,zero_add]
    rw [le_div_iff₀ hd,mul_comm (A.R x)]
    exact mul_le_mul_of_nonneg_right ((not_le.mp he).le.trans (le_max_right ..)) ht
  simpa only [retain,hg,false_and,ite_false,sub_zero,le_add_iff_nonneg_right] using hb

lemma at_path (z : B.Ω) :
    1 - kept A B z ≤ (B.Q z).avg (fun x => if A.good x then 0 else A.R x) +
      (B.Q z).avg (fun x => max 0 (expRatio (B.Q z) (pairs A.O) x)) / sc p 182 := by
  have hh := (B.Q z).avg_mono (point_loss A B z)
  rw [Prob.avg_sub,Prob.avg_add,s.total] at hh
  simp only [div_eq_mul_inv, Prob.avg_mul, s.old_spend] at hh
  exact hh

lemma rejected [Nonempty V] (ht : Thin p) :
    (∑ z, initial A B z * (1-kept A B z)) ≤ χ + loss p := by
  refine (sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (s.at_path z)
    (mul_pos (seed_pos A hp) (B.pos z)).le)).trans ?_
  simp only [mul_add,sum_add_distrib]
  apply add_le_add s.miss
  have hd := sc_pos p 182
  simp only [mul_assoc,← mul_sum,← mul_div_assoc,← sum_div]
  rw [mul_div_assoc]
  apply (mul_le_of_le_one_left _ (seed_high A)).trans
  · refine (div_le_div_of_nonneg_right (s.spent ht) hd.le).trans ?_
    rw [loss,div_le_div_iff₀ hd (sc_pos ..),one_mul]
    apply le_trans _ (hp.absorb (i:=167) (n:=2) (by decide))
    rw [sq]
    exact mul_le_mul_of_nonneg_left (hp.mono (by decide)) (sc_pos ..).le
  · exact div_nonneg (sum_nonneg fun z _ =>
      mul_nonneg (B.pos z).le ((B.Q z).avg_nonneg fun _ => le_max_left ..)) hd.le


lemma kept_le (z : B.Ω) : kept A B z ≤ 1 :=
  ((B.Q z).avg_mono (retain_le A B z)).trans_eq (s.total z)

lemma pre_pos (z : Live A B) : 0 < pre A B z.val :=
  mul_pos (mul_pos (seed_pos A hp) ((Real.exp_pos _).trans_le (s.out.prob z.val))) (kept_pos z)

lemma pre_prob (z : Live A B) : (1/4) * meet p ≤ pre A B z.val := by
  have h1 : 1/2 ≤ seedMass A := by linarith [seed_low A,sm_upper A hp]
  have hw := s.out.prob z.val
  have hm : 0 ≤ meet p := (Real.exp_pos _).le
  have he : (1/4:ℝ)*meet p = (1/2*meet p)*(1/2) := by ring
  rw [he]
  exact mul_le_mul (mul_le_mul h1 hw hm (seed_pos A hp).le) z.property (by norm_num)
    (mul_pos (seed_pos A hp) (B.pos z.val)).le

lemma live_lower [Nonempty V] (ht : Thin p) :
    1-3*χ-4*loss p ≤ ∑ z : Live A B, pre A B z.val := by
  have ho (z : B.Ω) :
      initial A B z - 2 * (initial A B z * (1-kept A B z)) ≤
        if 1/2 ≤ kept A B z then pre A B z else 0 := by
    have hi : 0 ≤ initial A B z := (mul_pos (seed_pos A hp) (B.pos z)).le
    split
    · rw [pre]
      nlinarith only [mul_nonneg hi (sub_nonneg.mpr (s.kept_le z))]
    next h =>
      nlinarith only [mul_nonneg hi (sub_nonneg.mpr (not_le.mp h).le)]
  have hl := sum_le_sum (s:=univ) (fun z _ => ho z)
  rw [sum_sub_distrib,← mul_sum,← sum_filter] at hl
  have h₀ : (∑ z, initial A B z) = seedMass A * B.wsum := (mul_sum ..).symm
  rw [h₀] at hl
  have ha : 1 - χ - 2*loss p ≤ seedMass A * B.wsum := by
    have hh := mul_le_mul_of_nonneg_left s.out.lower (seed_pos A hp).le
    nlinarith only [hh,seed_low A,mul_nonneg (sub_nonneg.mpr (seed_high A)) (loss_pos p).le]
  have he := sum_subtype (F:=inferInstanceAs (Fintype (Live A B))) (p:=fun z => 1/2 ≤ kept A B z)
    (univ.filter fun z => 1/2 ≤ kept A B z) (by simp) (pre A B)
  refine le_trans ?_ (hl.trans_eq he)
  linarith only [ha,s.rejected ht]

end First

end R3.Star

end

noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Transfer
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]

def padded (O : Finset I) (y : I) (v₀ : V) (x : I → V) : Prop :=
  ∀ i ∉ insert y O, x i = v₀

omit [Fintype I] [Fintype V] in
theorem pad_apply {O : Finset I} {y : I} (v₀ : V) (x : I → V) {i : I} (hi : i ∈ insert y O) :
    pad O y v₀ x i = x i := by simp only [pad,splice,ite_eq_left hi]

omit [Fintype I] [Fintype V] in
theorem pad_padded (O : Finset I) (y : I) (v₀ : V) (x : I → V) :
    padded O y v₀ (pad O y v₀ x) := fun i hi => by simp only [pad,splice,ite_eq_right hi]

theorem pad_weight (Q : Prob (I → V)) (O : Finset I) (y : I) (v₀ : V) (x : I → V) :
    (Q.map (pad O y v₀)).w x =
      if ∀ i ∉ insert y O, x i = v₀ then Q.within (insert y O) x else 0 := by
  rw [Prob.map_w]
  split
  next h =>
    unfold Prob.within
    apply congrArg Q.mass
    funext u
    apply propext
    constructor
    · intro e i hi
      rw [← e,pad_apply v₀ u hi]
    · intro hu
      funext i
      by_cases hi : i ∈ insert y O
      · rw [pad_apply v₀ u hi,hu i hi]
      · rw [h i hi]
        exact pad_padded O y v₀ u i hi
  next h =>
    apply le_antisymm _ (Q.mass_nonneg _)
    rw [Prob.mass_eq_sum]
    exact sum_nonpos fun z hz =>
      (h (by rw [← (mem_filter.mp hz).2]; exact pad_padded O y v₀ z)).elim

theorem avg_pad (Q : Prob (I → V)) (O : Finset I) (y : I) (v₀ : V)
    {f : (I → V) → ℝ} (h : Depends (insert y O) f) :
    (Q.map (pad O y v₀)).avg f = Q.avg f := by
  rw [Prob.avg_map]
  exact congrArg Q.avg (funext fun x => h _ x (fun _ hi => pad_apply v₀ x hi))

theorem padded_pos {Q : Prob (I → V)} {O : Finset I} {y : I} {v₀ : V} {x : I → V}
    (hx : 0 < (Q.map (pad O y v₀)).w x) : padded O y v₀ x ∧ 0 < Q.within (insert y O) x := by
  rw [pad_weight] at hx
  split at hx
  next h => exact ⟨h,hx⟩
  next => exact (lt_irrefl _ hx).elim

end R3.Transfer

end

/-!
Using the whole passing part of the arm when an outgoing screen fails
too often. This avoids a second threshold selection in §7.5.
-/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Transfer
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
    {p k : ℕ} {A : OptProblem I V}

def pairAvg (Q : Prob (I → V)) (i y : I) (f : (I → V) → ℝ) (x : I → V) : ℝ :=
  restrictMean Q (onPair i y x) f

omit [Fintype I] [Fintype V] in
lemma pair_iff (i y : I) (x z : I → V) :
    onPair i y x z ↔ Clone.same {i,y} z x := by
  simp [onPair,Clone.same]

lemma pair_dep (Q : Prob (I → V)) (i y : I) (f : (I → V) → ℝ) :
    Depends {i,y} (pairAvg Q i y f) := by
  intro x z h
  have hi := h i (by simp)
  have hy := h y (by simp)
  have hu : onPair i y x = onPair i y z := by funext w; simp only [onPair,hi,hy]
  rw [pairAvg,pairAvg,hu]

lemma basic_dep (p : ℕ) (Z : OptResult A) (y i : I) :
    Depends {i,y} (basic p Z y i) := by
  intro x z h
  have hi := h i (by simp)
  have hy := h y (by simp)
  have hu : onPair i y x = onPair i y z := by funext w; simp only [onPair,hi,hy]
  unfold basic base₀ base₁
  rw [Opt.within_dep Z.Q _ x z h, Opt.within_dep Z.Qtilde _ x z h, hu, hi]

def stamp (p : ℕ) (Z : OptResult A) (y i : I) (x : I → V) : Prop :=
  basic p Z y i x ∧ pairAvg Z.Q i y (J Z y) x ≤
    (Z.E + (sc p 141)⁻¹) * Z.Q.within {i,y} x

lemma stamp_dep (p : ℕ) (Z : OptResult A) (y i : I) :
    Depends {i,y} (stamp p Z y i) := by
  intro x z h
  rw [stamp,stamp,basic_dep p Z y i x z h,pair_dep Z.Q i y _ x z h,
    Opt.within_dep Z.Q _ x z h]

def send (p : ℕ) (Z : OptResult A) (y : I) (hy : y ∈ A.future) :
    Sender Z.Q A.future where
  sel := y
  sel_mem := hy
  gate i a b := ∀ z : I → V, z y = a → z i = b → stamp p Z y i z
  closed i _ x h := by
    rw [pair_comm]
    exact (h x rfl rfl).1.1

lemma send_iff (p : ℕ) (Z : OptResult A) (y : I) (hy : y ∈ A.future) (i : I) (x : I → V) :
    (send p Z y hy).gate i (x y) (x i) ↔ stamp p Z y i x := by
  refine ⟨fun h => h x rfl rfl, fun h z hy' hi' => ?_⟩
  exact (stamp_dep p Z y i z x ((pair_iff i y x z).mp ⟨hi',hy'⟩)).symm ▸ h

lemma send_valid (p : ℕ) (Z : OptResult A) (y : I) (hy : y ∈ A.future)
    (h : ∀ j ∈ A.future, Z.Q.avg (J Z y) ≤ Z.Q.avg (J Z j)) :
    Valid p Z (send p Z y hy) := by
  exact ⟨h,fun i _ x hg => hg x rfl rfl⟩

lemma avg_tilt_pair (Q : Prob (I → V)) (i y : I) (h f : (I → V) → ℝ)
    (hd : Depends {i,y} h) :
    Q.avg (fun x => h x * f x) = Q.avg (fun x =>
      h x * (pairAvg Q i y f x / Q.within {i,y} x)) := by
  rw [← Clone.fibre_avg Q {i,y} (fun x => h x * f x)]
  apply Q.avg_congr_w
  intro x hx
  rw [pairAvg, restrictMean, Prob.avg, Prob.avg, sum_div, mul_sum]
  apply sum_congr rfl
  intro z _
  rw [Clone.fw _ hx]
  by_cases hs : onPair i y x z
  · rw [ite_eq_left ((pair_iff i y x z).mp hs),ite_eq_left hs,
      hd z x ((pair_iff i y x z).mp hs)]
    ring
  · rw [ite_eq_right (mt (pair_iff i y x z).mpr hs),ite_eq_right hs]
    simp

lemma avg_tilt_le (Q : Prob (I → V)) (i y : I) (h f : (I → V) → ℝ)
    (hd : Depends {i,y} h) (hn : ∀ x, 0 ≤ h x) (r : ℝ)
    (hr : ∀ x, 0 < h x → pairAvg Q i y f x ≤ r * Q.within {i,y} x) :
    Q.avg (fun x => h x * f x) ≤ Q.avg h * r := by
  rw [avg_tilt_pair Q i y h f hd, ← Prob.avg_mul]
  apply Q.avg_mono_w
  intro x hx
  rcases (hn x).eq_or_lt with he|hp
  · rw [← he,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (Q.within_pos _ hx)).mpr (hr x hp)) hp.le

lemma event_lower (Q : Prob (I → V)) (i y : I) (U : (I → V) → Prop) (f : (I → V) → ℝ)
    (hd : Depends {i,y} U) (r : ℝ)
    (hr : ∀ x, U x → r * Q.within {i,y} x ≤ pairAvg Q i y f x) :
    r * Q.mass U ≤ restrictMean Q U f := by
  let W := fun x => if U x then (1 : ℝ) else 0
  have hW : Depends {i,y} W := by intro x z e; simp only [W,hd x z e]
  have he : restrictMean Q U f = Q.avg (fun x => W x * f x) := by
    apply congrArg Q.avg
    funext x; simp [W]
  rw [he, avg_tilt_pair Q i y W f hW, mul_comm, Prob.mass, ← Prob.avg_mul]
  apply Q.avg_mono_w
  intro x hx
  by_cases hu : U x
  · simp only [W,ite_eq_left hu,one_mul]
    exact (le_div_iff₀ (Q.within_pos _ hx)).mpr (hr _ hu)
  · simp [W,hu]

lemma of_tilt {P Q : Prob (I → V)} {h : (I → V) → ℝ}
    (hh : ∀ x, P.w x = h x * Q.w x) (f : (I → V) → ℝ) :
    P.avg f = Q.avg (fun x => h x * f x) := by
  unfold Prob.avg
  exact sum_congr rfl fun x _ => by rw [hh]; ring

lemma tilted_cond_le {P Q : Prob (I → V)} {h : (I → V) → ℝ} {i y : I}
    (hh : ∀ x, P.w x = h x * Q.w x) (hd : Depends {i,y} h) (hn : ∀ x, 0 ≤ h x)
    (f : (I → V) → ℝ) (r : ℝ)
    (hr : ∀ x, 0 < h x → pairAvg Q i y f x ≤ r * Q.within {i,y} x) :
    P.avg f ≤ r := by
  have ht : Q.avg h = 1 := by
    have ha := of_tilt hh (fun _ => 1)
    simpa only [P.avg_one, mul_one] using ha.symm
  rw [of_tilt hh]
  exact (avg_tilt_le Q i y h f hd hn r hr).trans_eq (by rw [ht,one_mul])

lemma change_caps {P : Prob (I → V)} {h : (I → V) → ℝ} {Z : OptResult A}
    {y : I} (hy : y ∈ A.future) (he : OptEstimates p k Z)
    (hc : Change p Z y P h) :
    P.mass (fun x => ¬ inpCaps p Z y x) ≤ (sc p 164)⁻¹ := by
  rcases hc.arm with hu|⟨i,_,hd,hb,_⟩
  · have ht : P = Z.Q := Opt.prob_ext (funext fun x => by rw [hc.tilt,hu,one_mul])
    rw [ht]
    apply (Z.Q.mass_mono (A := fun x => ¬ inpCaps p Z y x)
      (B := fun x => ¬ Z.capEvent (sc p 165) x) ?_).trans
    · refine he.inputcaps.trans ?_
      have hv := inv_le_one_of_one_le₀ (Params.sc_one p 164)
      rw [sq]
      exact mul_le_of_le_one_right (inv_nonneg.mpr (Params.sc_pos _ _).le) hv
    intro x hn hx
    exact hn ⟨hx.1, fun i hi => (hx.2 i hi y hy).1⟩
  · apply tilted_cond_le hc.tilt hd hc.nn
    intro x hx
    have hs := (hb x hx).2.2.2.2.1
    refine le_trans (le_of_eq ?_) hs
    unfold pairAvg restrictMean Prob.mass
    apply congrArg Z.Q.avg
    funext w
    by_cases hu : onPair i y x w <;> simp [hu]

end R3.Transfer

end

/-! Charge old edges once and handle coordinates fixed by the good event. -/
noncomputable section
open scoped Classical
open Finset Filter Real
namespace R3.Transfer
namespace Routing
open Params
variable {p : ℕ} {χ : ℝ}
variable {I G V : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G] [Fintype V]
variable {S : StarInput p χ G V} {B : PathBundle G V}

lemma band_cost (R : Route S I) (Q : Prob (G → V)) :
    R.burden Q = Q.avg (fun x => ∑ e ∈ R.band, log (starKernel Q e x)) := by
  have hinj : Function.Injective (fun e : Finset I => e.image R.σ) :=
    image_injective R.inj
  unfold Route.burden Route.band
  simp only [sum_image hinj.injOn]
  rw [Q.avg_sum (pairs R.A.old) (fun e x => log (starKernel Q (e.image R.σ) x))]
  apply sum_congr rfl
  intro e _
  unfold mutInfo Route.take
  rw [Prob.avg_map]
  exact congrArg Q.avg (funext (fun x => congrArg Real.log (project_kernel Q R.σ R.inj e x)))

lemma bands {T : Type} [Fintype T] (R : T → Route S I)
    (hd : ∀ i j, i ≠ j → Disjoint (R i).band (R j).band)
    (Q : Prob (G → V)) (x : G → V) :
    (∑ i, ∑ e ∈ (R i).band, log (starKernel Q e x)) ≤
      ∑ e ∈ S.old, max 0 (log (starKernel Q e x)) := by
  have hd' : ((Finset.univ : Finset T) : Set T).PairwiseDisjoint (fun i => (R i).band) :=
    fun i _ j _ hn => hd i j hn
  have hs : (univ.biUnion (fun i => (R i).band)) ⊆ S.old := by
    intro e he
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    exact (R i).old_image a ha
  rw [← sum_biUnion hd']
  exact (sum_le_sum (fun e _ => le_max_right 0 (log (starKernel Q e x)))).trans
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => le_max_left _ _))

lemma band_ledger {T : Type} [Fintype T] (hb : StarOutput S B)
    (R : T → Route S I) (hd : ∀ i j, i ≠ j → Disjoint (R i).band (R j).band)
    (z : B.Ω) :
    (∑ i, (R i).burden (B.Q z)) ≤
      (B.Q z).avg (fun x => log (mulF S.H S.old x)) + sc p 250 + 1/sc p 175 := by
  let Q := B.Q z
  simp only [band_cost]
  rw [← Q.avg_sum univ (fun i x => ∑ e ∈ (R i).band, log (starKernel Q e x))]
  have ht := (Q.avg_mono (bands R hd Q)).trans
    (Q.avg_mono (fun x => sub_le_iff_le_add.mp
      (le_max_right 0 ((∑ e ∈ S.old, max 0 (log (starKernel Q e x))) -
        (log (mulF S.H S.old x) + sc p 250)))))
  rw [Prob.avg_add,Prob.avg_add,Prob.avg_const] at ht
  linarith only [ht,hb.prior z]

lemma old_trunc (hb : StarOutput S B) (hr : regulated S) (z : B.Ω) {e : Finset G}
    (he : e ∈ S.old) :
    (B.Q z).avg (fun x => max 0 (log (starKernel (B.Q z) e x) - oldCap p)) ≤
      1/sc p 175 := by
  apply le_trans _ (hb.prior z)
  apply Prob.avg_mono_w
  intro x hx
  apply max_le_max le_rfl
  apply sub_le_sub _ (hr x (hb.support z x hx))
  exact (le_max_right _ _).trans (single_le_sum
    (f:=fun f => max 0 (log (starKernel (B.Q z) f x))) (fun _ _ => le_max_left ..) he)

lemma source_witness (hb : StarOutput S B) (R : Route S I) (z : B.Ω)
    {x : I → V} (hx : 0 < (R.take (B.Q z)).w x) :
    ∃ u : G → V, S.good u ∧ u ∘ R.σ = x := by
  by_contra hh
  apply not_le.mpr hx
  rw [Route.take, Prob.map_w, Prob.mass_eq_sum]
  apply sum_nonpos
  intro w hw
  exact le_of_not_gt fun ha => hh ⟨w,hb.support z w ha,(mem_filter.mp hw).2⟩

lemma fixed (hb : StarOutput S B) (R : Route S I) (z : B.Ω) {i : I}
    (hi : i ∈ R.A.future) (hn : i ≠ R.y)
    (x y : I → V) (hx : 0 < (R.take (B.Q z)).w x) (hy : 0 < (R.take (B.Q z)).w y) :
    x i = y i := by
  obtain ⟨a,ha,rfl⟩ := source_witness hb R z hx
  obtain ⟨b,hb,rfl⟩ := source_witness hb R z hy
  exact R.dummy i hi hn a b ha hb

lemma fixed_ku (Q : Prob (I → V)) {e : Finset I} (he : e.card = 2)
    {i : I} (hi : i ∈ e) (hf : ∀ x z, 0 < Q.w x → 0 < Q.w z → x i = z i)
    {l H : ℝ} (hl : 1 ≤ l) : KU Q.marg (kernel Q) e l H := by
  have hk (x : I → V) : kernel Q e x ≤ 1 := by
    obtain ⟨j,hj⟩ := card_eq_one.mp (show (e.erase i).card = 1 by rw [card_erase_of_mem hi,he])
    have hs : e = {i,j} := by rw [← hj,insert_erase hi]
    have hij : i ≠ j := fun h => by simp [hs,h] at he
    have hh : Q.within e x ≤ (Q.marg j).w (x j) := by
      rw [Prob.marg,Prob.map_w]
      exact Q.mass_mono (fun u hu => hu j (by simp [hs]))
    rw [kernel,hs,prod_insert (by simpa using hij : i ∉ ({j}:Finset I)),prod_singleton]
    by_cases hv : 0 < Q.within e x
    · have hm : (Q.marg i).w (x i) = 1 := by
        obtain ⟨v,hr,ht⟩ : ∃ v, 0 < Q.w v ∧ ∀ j ∈ e, v j = x j := by
          by_contra hn
          apply not_le.mpr hv
          rw [Prob.within,Prob.mass_eq_sum]
          exact sum_nonpos fun w hw => le_of_not_gt fun h => hn ⟨w,h,(mem_filter.mp hw).2⟩
        rw [Prob.marg,Prob.map_w]
        exact (Q.avg_congr_w (g:=fun _ => 1)
          (fun u hu => by simp [(hf u v hu hr).trans (ht i hi)])).trans Q.avg_one
      rw [hm,one_mul,← hs,div_le_iff₀ (hv.trans_le hh),one_mul]
      exact hh
    · have hz := le_antisymm (not_lt.mp hv) (Q.mass_nonneg _)
      rw [← hs,hz,zero_div]
      norm_num
  intro u hu
  have hb : (Prob.pi Q.marg).avg (maskOne e u) = ∏ i ∈ e, (Q.marg i).avg (u i) :=
    Prob.avg_pi_prod _ _ _
  have hm (x) : 0 ≤ maskOne e u x := prod_nonneg fun j hj => (hu j hj _).1
  rw [← hb]
  exact ((Prob.avg_mono _ (fun x => mul_le_of_le_one_left (hm x) (hk x))).trans
    (le_mul_of_one_le_left (Prob.avg_nonneg _ hm) hl)).trans
    (le_add_of_nonneg_right (exp_pos _).le)

lemma from_old (R : Route S I) {e : Finset I} (he : e ∈ pairs (insert R.y R.A.old)) :
    e.image R.σ ∈ S.old ∪ S.mix := by
  rw [Clone.insert_pairs (Clone.not_old R.mem),mem_union] at he
  exact he.elim (fun h => mem_union_left _ (R.old_image _ h))
    (fun h => mem_union_right _ (R.mix_image _ h).1)

lemma trunc [Nonempty V] (hb : StarOutput S B) (hr : regulated S) (R : Route S I) (z : B.Ω)
    {e : Finset I} (he : e ∈ pairs (insert R.y R.A.old)) :
    (R.take (B.Q z)).avg (fun x => max 0 (log (kernel (R.take (B.Q z)) e x)-R.A.L e)) ≤
      1/sc p 175 := by
  have h := ((projection (B.Q z) R.σ R.inj).2.2 e (mem_powersetCard.mp he).2).2.2
    (fun v => max 0 (log v-R.A.L e))
  refine h.le.trans ?_
  rw [Clone.insert_pairs (Clone.not_old R.mem),mem_union] at he
  rcases he with hh|hh
  · rw [R.Lold e hh]
    exact old_trunc hb hr z (R.old_image _ hh)
  · obtain ⟨ht,hs⟩ := R.mix_image e hh
    exact (Prob.avg_mono _ (fun _ => max_le_max le_rfl (sub_le_sub_left hs _))).trans (hb.mixed z _ ht)

lemma pack_power [Nonempty V] (hb : StarOutput S B) (R : Route S I) (z : B.Ω)
    {e : Finset I} (he : e ∈ pairs (insert R.y R.A.old)) :
    PairPower (R.take (B.Q z)) e
      (fun i => (R.A.α i/(R.A.t:ℝ)^2)/sc p 610) (1+1/(10*sc p 175)) := by
  have hp := ((projection (B.Q z) R.σ R.inj).2.2 e (mem_powersetCard.mp he).2).1 _ _
    (hb.power z _ (from_old R he))
  intro i j hij he' A D
  have hi : i ∈ insert R.y R.A.old := (mem_powersetCard.mp he).1 (by simp [he'])
  have hj : j ∈ insert R.y R.A.old := (mem_powersetCard.mp he).1 (by simp [he'])
  simpa only [Route.take,Function.comp_apply,R.eq_a i hi,R.eq_a j hj] using hp i j hij he' A D

lemma input [Nonempty V] (hb : StarOutput S B) (hr : regulated S) (R : Route S I) (z : B.Ω) :
    CloneInput p (R.trialProblem (B.Q z)) R.y (R.take (B.Q z)) := by
  refine ⟨R.mem,R.size,R.fut,R.t,R.be,R.gap,R.eta,R.rates,R.same,R.Lold,R.Larm,
    ?_,?_,fun j hj hn => fixed hb R z hj hn,?_,R.swap,
    (projection (B.Q z) R.σ R.inj).2.1 _ (hb.cap z),fun _ he => pack_power hb R z he,
    fun _ he => project_ku _ _ R.inj _ (hb.ku z _ (from_old R he)),
    fun _ he => trunc hb hr R z he⟩
  · intro i hi
    exact ite_eq_right (mem_sdiff.mp hi).2
  · intro i hi
    exact ite_eq_left hi
  · intro x hx
    obtain ⟨w,hw,rfl⟩ := source_witness hb R z hx
    exact R.support _ hw

lemma prior (hb : StarOutput S B) (R : Route S I) (z : B.Ω)
    (h : sc p 660 * sc p 3 ^ 2 ≤ sc p 700) :
    Prior p R.A.future R.ref (R.prior (B.Q z)) R.A.α := by
  have hh (i : I) (hi : i ∈ insert R.y R.A.old) :
      ((R.take (B.Q z)).marg i).dom (sc p 700 / R.A.α i) (S.π (R.σ i)) := by
    rw [Route.take,project_marg]
    intro x
    apply (hb.marginal z (R.σ i) x).trans
    apply mul_le_mul_of_nonneg_right _ ((S.π (R.σ i)).nn x)
    apply Real.exp_le_exp.mpr
    rw [R.eq_a i hi,R.t,t_cast,div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right h (R.rates i).1.le
  refine ⟨?_,?_⟩
  · intro i
    unfold Route.prior Route.ref
    by_cases hi : i ∈ R.A.future
    · rw [ite_eq_left hi,ite_eq_left hi,R.same i hi]
      exact hh R.y (mem_insert_self ..)
    · rw [ite_eq_right hi,ite_eq_right hi]
      exact hh i (mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ _,hi⟩))
  · intro i hi j hj
    simp only [Route.prior,ite_eq_left hi,ite_eq_left hj]

lemma sharp_log {w : ℝ} (hw : exp (-(sc p 660*exp (sc p 10))) ≤ w) (hw' : w ≤ 1)
    (h : (p:ℝ)^660 ≤ sc p 10) (h' : 4*sc p 10 ≤ sc p 499) :
    log (2 + log (1/w)) ≤ sc p 499 := by
  have hw₀ := (exp_pos _).trans_le hw
  have h0 : 1 ≤ 1/w := (le_div_iff₀ hw₀).mpr (by simpa using hw')
  have hl := Real.log_le_log (exp_pos _) hw
  rw [log_exp] at hl
  rw [one_div,Real.log_inv]
  have hb : 2 + -log w ≤ 3*sc p 660*exp (sc p 10) := by
    have hu : 1 ≤ sc p 660 * exp (sc p 10) :=
      one_le_mul_of_one_le_of_one_le (sc_one ..) (Real.one_le_exp (sc_pos _ _).le)
    linarith
  apply le_trans (Real.log_le_log (by linarith [Real.log_nonpos hw₀.le hw']) hb)
  have hc := sc_pos p 660
  rw [log_mul (by positivity) (exp_pos _).ne', log_mul (by norm_num) hc.ne',log_exp]
  have ht : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  linarith only [ht,sc_log_le p 660,h,h',sc_one p 10]

lemma all_ku [Nonempty V] (hp : 1 ≤ p) (hb : StarOutput S B) (R : Route S I)
    (z : B.Ω) {e : Finset I} (he : e ∈ pairs univ) :
    KU (R.take (B.Q z)).marg (kernel (R.take (B.Q z))) e
      (1 + (sc p 175)⁻¹) (sc p 500) := by
  have hc := (mem_powersetCard.mp he).2
  by_cases hu : e ⊆ insert R.y R.A.old
  · have hj := from_old R (mem_powersetCard.mpr ⟨hu,hc⟩)
    have hu' := project_ku _ _ R.inj _ (hb.ku z _ hj)
    intro u h
    have hh := hu' u h
    rw [one_div] at hh
    exact hh.trans (add_le_add le_rfl (Real.exp_le_exp.mpr
      (neg_le_neg (sc_mono hp (by decide : 500 ≤ 600)))))
  · obtain ⟨i,hi,hn⟩ := not_subset.mp hu
    obtain ⟨hn',ho⟩ := not_or.mp (mt mem_insert.mpr hn)
    exact fixed_ku _ hc hi (fixed hb R z (Clone.is_new ho) hn')
      (le_add_of_nonneg_right (inv_nonneg.mpr (sc_pos _ _).le))

lemma post [Nonempty V] (hp : 660 ≤ p) (hb : StarOutput S B) (R : Route S I) :
    Posterior p χ (projected B R.σ) := by
  have hp' : 1 ≤ p := by omega
  have hu (z) : B.w z ≤ 1 := (B.w_le z).trans (hb.dom.wsum_le hb.masks)
  refine ⟨hb.lower,lt_of_lt_of_le ?_ S.small.1,?_,hu,?_,?_,fun z _ he => all_ku hp' hb R z he⟩
  · exact pow_pos (inv_pos.mpr (sc_pos _ _)) _
  · exact ((Nat.le_succ _).trans (R.size.trans_eq R.t)).trans
      (scN_mono hp' (by decide : 3 ≤ 4))
  · intro z
    apply sharp_log (hb.prob z) (hu z)
    · exact (pow_le_pow_left₀ (Nat.cast_nonneg p) (le_sc hp' (le_refl 1)) _).trans
        (sc_pow_le hp' (by decide : 1 < 10) hp)
    · have h4 := pow_le_pow_left₀ (by norm_num) (sc_two hp' 10) 2
      have hh := mul_le_mul_of_nonneg_right h4 (sc_pos p 10).le
      rw [← pow_succ] at hh
      exact le_trans (by simpa only [show (2:ℝ)^2=4 by norm_num] using hh)
        (sc_pow_le hp' (by decide : 10 < 499) (by omega : 2+1 ≤ p))
  · intro z x
    apply ((projection _ R.σ R.inj).2.1 _ (hb.cap z) x).trans
    apply mul_le_mul_of_nonneg_right _ (Prob.nn ..)
    exact Real.exp_le_exp.mpr (sc_mono hp' (by decide))

lemma charge (hp : 660 ≤ p) : sc p 660 * sc p 3 ^ 2 ≤ sc p 700 := by
  have hp' : 1 ≤ p := by omega
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sc_pos _ _).le
    (sc_mono hp' (by decide : 3 ≤ 660)) 2) (sc_pos p 660).le
  rw [← pow_succ'] at hh
  exact hh.trans (sc_pow_le hp' (by decide) (by omega))

end Routing

open Routing

theorem route_transfer :
    ∀ᶠ p : ℕ in atTop, ∀ (I G V : Type) [Fintype I] [DecidableEq I] [Fintype G]
      [DecidableEq G] [Fintype V] [Nonempty V] (χ : ℝ) (S : StarInput p χ G V)
      (B : PathBundle G V), StarOutput S B → regulated S →
      ∀ R : Route S I,
        Posterior p χ (projected B R.σ) ∧
        ∀ z, CloneInput p (R.trialProblem (B.Q z)) R.y (R.take (B.Q z)) ∧
          Prior p R.A.future R.ref (R.prior (B.Q z)) R.A.α := by
  filter_upwards [eventually_ge_atTop 660] with p hp I G V _ _ _ _ _ _ χ S B hb hr R
  exact ⟨post hp hb R, fun z => ⟨input hb hr R z,prior hb R z (charge hp)⟩⟩

theorem route_old {p : ℕ} {I G V T : Type} [Fintype I] [DecidableEq I] [Fintype G]
    [DecidableEq G] [Fintype V] [Nonempty V] [Fintype T]
    {χ : ℝ} {S : StarInput p χ G V}
    {B : PathBundle G V} (hb : StarOutput S B)
    (R : T → Route S I) (hd : ∀ i j, i ≠ j → Disjoint (R i).band (R j).band)
    (z : B.Ω) :
    (∑ i, (R i).burden (B.Q z)) ≤
      (B.Q z).avg (fun x => Real.log (mulF S.H S.old x)) + sc p 250 + 1/sc p 175 := by
  exact band_ledger hb R hd z

end R3.Transfer

end

/-! Bookkeeping for the last experiment of a transfer. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Transfer

variable {I G V B : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    [Fintype V] [Fintype B] {p : ℕ} {χ : ℝ} {S : StarInput p χ G V}

def Route.live (R : Route S I) := insert R.y R.A.old
def Route.outside (R : Route S I) :=
  ∃ (J : Type) (_ : Fintype J), Nonempty (Outside S.T (S.old ∪ S.mix) R.σ R.live J)

structure Reading (R : Route S I) where
  r₀ : (I → V) → ℝ
  r₁ : (I → V) → ℝ
  hold : (I → V) → ℝ
  holds : ∀ x, 0 ≤ hold x
  ref₀ : Ref p (R.take S.T) R.live ∅ r₀
  ref₁ : Ref p (R.take S.T) R.live (univ.erase R.y) r₁
  bound : (R.take S.T).avg (score R.A.future.card (Params.gap p) r₀ r₁ hold) ≤ sc p 8 + 1

def Reading.input {R : Route S I} (r : Reading R) :=
  (R.take S.T).avg (score R.A.future.card (Params.gap p) r.r₀ r.r₁ r.hold)

structure Batch (S : StarInput p χ G V) (I B : Type) [Fintype I] [DecidableEq I] [Fintype B] where
  R : B → Route S I
  read : ∀ i, Reading (R i)
  seen : ∀ i, (R i).outside
  size : Fintype.card B ≤ Params.t p
  separate : ∀ i j, i ≠ j → Disjoint (R i).band (R j).band
  control : regulated S
  major : ∀ x, S.good x →
    Real.log (mulF S.H S.old x) ≤ ∑ i, (read i).hold (x ∘ (R i).σ)

namespace Batch
variable (L : Batch S I B)

def furnished (ε : ℝ) : Prop :=
  ∃ (Q : Prob (G → V)) (Y : ∀ i, OptTrial ((L.R i).trialProblem Q)),
    (∀ i, Prior p (L.R i).A.future (L.R i).ref ((L.R i).prior Q) (L.R i).A.α) ∧
    (∀ i, ∀ j ∈ (L.R i).A.future, ∀ r ∈ (L.R i).A.old,
      sep (Y i).Q j r = sep ((L.R i).take Q) (L.R i).y r) ∧
    (∑ i, ((L.R i).trialProblem Q).energy (Y i).Q (Y i).M) ≤
      (∑ i, (L.read i).input) + ε

def logbook (Z : PathBundle G V)
    (Y : ∀ i z, OptTrial ((L.R i).trialProblem (Z.Q z))) : Ledger B Z.Ω where
  wt := Z.w
  wt_pos := Z.pos
  mul i := (L.R i).A.future.card
  mul_pos i := le_trans (by decide : 1 ≤ 2) (L.R i).fut
  cost i z := ((L.R i).trialProblem (Z.Q z)).energy (Y i z).Q (Y i z).M
  r₀ i z := res₀ (L.R i).A.old (L.R i).y ((L.R i).take (Z.Q z))
  r₁ i z := res₁ (L.R i).A.old (L.R i).y ((L.R i).take (Z.Q z))
  old i z := ((L.R i).take (Z.Q z)).avg (L.read i).hold
  in₀ i := ((L.R i).take S.T).avg (L.read i).r₀
  in₁ i := ((L.R i).take S.T).avg (L.read i).r₁
  oldIn i := ((L.R i).take S.T).avg (L.read i).hold

lemma book_eq (Z : PathBundle G V)
    (Y : ∀ i z, OptTrial ((L.R i).trialProblem (Z.Q z))) (i : B) :
    (L.logbook Z Y).orig (Params.gap p) i = (L.read i).input := by
  unfold Reading.input score
  simp only [Ledger.orig, logbook, Prob.avg_add, Prob.avg_const_mul]

lemma book_old {Z : PathBundle G V} (hZ : StarOutput S Z)
    (Y : ∀ i z, OptTrial ((L.R i).trialProblem (Z.Q z))) (i : B) :
    (∑ z, (L.logbook Z Y).wt z * (L.logbook Z Y).old i z) ≤ (L.logbook Z Y).oldIn i := by
  simp only [logbook, Route.take, Prob.avg_map]
  rw [Z.xi_test (fun x => (L.read i).hold (x ∘ (L.R i).σ))]
  exact sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_right (hZ.dom.xi_le hZ.masks x) ((L.read i).holds _)

lemma book_major {Z : PathBundle G V} (hZ : StarOutput S Z) (z : Z.Ω) :
    (Z.Q z).avg (fun x => Real.log (mulF S.H S.old x)) ≤
      ∑ i, ((L.R i).take (Z.Q z)).avg (L.read i).hold := by
  simp only [Route.take, Prob.avg_map]
  rw [← Prob.avg_sum (Z.Q z) univ (fun i x => (L.read i).hold (x ∘ (L.R i).σ))]
  exact (Z.Q z).avg_mono_w fun x hx => L.major _ (hZ.support z x hx)

lemma book_mul (Z : PathBundle G V)
    (Y : ∀ i z, OptTrial ((L.R i).trialProblem (Z.Q z))) (i : B) :
    ((L.logbook Z Y).mul i : ℝ) ≤ Params.t p := by
  dsimp only [logbook]
  rw [← (L.R i).t]
  have h := (L.R i).size
  exact_mod_cast (card_le_univ (L.R i).A.future).trans (Nat.le_of_succ_le h)

end Batch

structure Affordable (p : ℕ) (χ ε : ℝ) : Prop where
  t : 2 ≤ (Params.t p : ℝ)
  d : 2 ≤ sc p 8
  chi : 0 < χ
  small : χ < 1/100
  eps : 0 < ε
  total : 10*(Params.t p:ℝ)^2*Real.sqrt χ + 10*(Params.t p:ℝ)^3*(sc p 162)⁻¹ +
    Params.gap p * sc p 250 + 4*χ*(Params.t p:ℝ)*(sc p 8+1) ≤ (1-4*χ)*ε

end R3.Transfer

end

/-! The dichotomy between a cheaper comparison and a simultaneous
family of valid profiles on the old positions and a single future. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Pressure
open Params Promotion

private theorem transfer_loss {Ω : Type} [Fintype Ω] {P : Prob Ω} {f g : Ω → ℝ}
    {u δ : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/2) (hud : 5*u ≤ δ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hf' : |P.avg f-1| ≤ u) (hg' : |P.avg g-1| ≤ u)
    (A B : Ω → Prop) (h : ∀ x, A x → B x)
    (hfail : P.avg (fun x => if A x then 0 else f x) ≤ δ)
    (hdrop : P.avg (fun x => f x * (if B x then 1 else 0)) ≤
      (1+u)*P.avg (fun x => g x * (if B x then 1 else 0)) + u) :
    P.avg (fun x => if B x then 0 else g x) ≤ 2*δ := by
  have hfull : P.avg f ≤ P.avg (fun x => if A x then 0 else f x) +
      P.avg (fun x => f x * (if B x then 1 else 0)) := by
    rw [← Prob.avg_add]
    apply Prob.avg_mono
    intro x
    by_cases hx : A x
    · simp [hx,h x hx]
    simp only [ite_eq_right hx]
    exact le_add_of_nonneg_right (mul_nonneg (hf x) (by split <;> simp))
  have hone : P.avg (fun x => if B x then 0 else g x) +
      P.avg (fun x => g x * (if B x then 1 else 0)) = P.avg g := by
    rw [← Prob.avg_add]
    apply congrArg P.avg
    funext x
    split <;> simp
  have hsmall : P.avg (fun x => g x * (if B x then 1 else 0)) ≤ 2 := by
    apply le_trans (b:=P.avg g)
    · apply Prob.avg_mono
      intro x
      split <;> simp [hg x]
    linarith only [(abs_le.mp hg').2,hu']
  linarith only [hfull,hone,hud,hfail,hdrop,(abs_le.mp hf').1,(abs_le.mp hg').2,
    mul_le_mul_of_nonneg_left hsmall hu]

variable {q n a p k : ℕ} {V : Type} [Fintype V] [Nonempty V]
  {A : OptProblem (Pos q n a) V}

omit [Nonempty V] in
theorem mask_top (Z : OptResult A) (p k : ℕ) (L R : Finset (Role q n))
    (A₀ : ℝ) (hA : A.future = future a L) :
    Depends (insert (fstY q n a) A.old) (ProfileGood p k Z L R A₀) := by
  intro x y h
  apply forall_congr
  intro rep
  apply profile_depends
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  apply h
  by_cases hj : j ∈ future a L
  · rw [future_relabel L R rep _ hj]
    exact mem_insert_self _ _
  apply mem_insert_of_mem
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  rw [hA]
  exact mt (retained_future R rep (by simp) j).mp hj

theorem top_profiles (Z : OptResult A) (hp : 1000 ≤ p) (hk : k ≤ p)
    (H : Post p k Z) (he : OptEstimates p k Z) (scale : ScoreScale p k)
    (hprod : ProductEstimate p) (L R : Finset (Role q n)) (i₀ : Fin a)
    (hA : A.future = future a L) (A₀ : ℝ)
    (hbad : (Prob.pi Z.ν).avg (fun x => if EveryProfile p k Z A₀ (roles L R i₀) x then
      0 else product Z (energy p k) x) ≤ tol p) :
    GoodMass p k Z L R A₀ := by
  have hy : fstY q n a ∈ A.future := by rw [hA];simp
  have h := of_tests he he.tests hp hk
  have hs := local_size hp H univ
  have hfull := h.mass hprod id univ hs
  have hone := h.mass hprod id _ (local_size hp H (insert (fstY q n a) A.old))
  have hn := view_nn id univ h.capK h.capF
  rw [full_view,Function.comp_id] at hfull
  rw [full_view] at hn
  rw [top_view _ _ hy,Function.comp_id] at hone
  refine transfer_loss (inv_nonneg.mpr (sc_pos ..).le) (small_loss hp)
    (loss_tol hp) hn (one_nn Z _ _) hfull hone _ (ProfileGood p k Z L R A₀) ?_ hbad ?_
  · intro x hx rep
    obtain ⟨U,hu,hm⟩ := represent_all L R i₀ rep
    exact hm ▸ hx U hu
  · let M := fun x => if ProfileGood p k Z L R A₀ x then (1:ℝ) else 0
    have hm : Mask M := by intro x; unfold M;split <;> norm_num
    have hd : Depends (insert (fstY q n a) A.old) M := by
      intro x y hxy
      simp only [M,mask_top Z p k L R A₀ hA x y hxy]
    have hdrop := h.drop (proj_drop hp scale) id univ _ hs (subset_univ _) M hm hd
    rw [full_view,top_view _ _ hy,Function.comp_id] at hdrop
    exact hdrop

theorem comparison_given : ∀ᶠ p : ℕ in atTop, OptAt p → ComparisonAt p := by
  filter_upwards [eventually_ge_atTop 1000,score_scale,product_estimate,projection_at,clip_at,
    concentration_at,moves_at] with p hp hs hprod hproj hclip hconc hmov
  intro opt V _ _ q n a k hk1 hk ha A Z H c E L C R gate hC hR hA hh A₀ hA₀
  by_cases cheap : Cheap p Z c E L C R gate A₀
  · exact Or.inl cheap
  let i₀ : Fin a := ⟨0,by omega⟩
  have he := opt _ _ k hk1 hk A Z (post_scaled hp H)
  have proj : ProjectionAt p := hproj hprod
  have low := low_from_no_cheap Z hp hk1 hk ha H he (hs k hk) hmov hC hR hA hh A₀ hA₀ cheap i₀
  have ht := hconc proj (hclip hprod proj) Z hk1 hk H he A₀ _ hA₀ low
  exact Or.inr (top_profiles Z hp hk H he (hs k hk) hprod L R i₀ hA A₀ ht)

end R3.Pressure

end

/-! Pathwise estimates on the new prices. The density on the complement
of an isolated position is clipped only inside the graph integral. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Star
open Params

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {p : ℕ} {χ : ℝ} {hp : Large p}
variable {P Q : Prob (I → V)} {π : I → Prob V}
variable {H : Fac I V} {E : Finset (Finset I)} {e : Finset I}

lemma pay (hp : Large p) (Q : Prob (I → V)) (g : (I → V) → ℝ)
    {f : (I → V) → ℝ} (hn : ∀ x, 0 ≤ f x)
    (h : ∀ x, 0 < Q.w x → Q.w x * g x ≤
      Real.exp (-sc p 210) * ((Prob.pi Q.marg).w x * f x))
    (havg : (Prob.pi Q.marg).avg f ≤ 2*Real.exp (sc p 172)) :
    Q.avg g ≤ eps p := by
  have ht (x : I → V) : Q.w x * g x ≤
      Real.exp (-sc p 210) * ((Prob.pi Q.marg).w x * f x) := by
    rcases (Q.nn x).eq_or_lt with hx|hx
    · rw [← hx,zero_mul]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (Prob.nn ..) (hn _))
    exact h x hx
  refine (sum_le_sum (s:=univ) (fun x _ => ht x)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left havg (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm,← Real.exp_add]
  have hi : -sc p 210 + sc p 172 ≤ 0 - sc p 190 := by
    linarith [hp.mono (i:=172) (j:=190) (by decide),
      show 2*sc p 190 ≤ sc p 210 from hp.times (by decide)]
  have hl := (Real.exp_le_exp.mpr hi).trans (hp.exp_off (i:=175) (by decide) le_rfl)
  refine (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  have h0 := sc_pos p 175
  unfold eps
  field_simp
  linarith [hp.big 175]

private lemma price_point {x : I → V} (_hx : 0 < Q.w x)
    {a b : ℝ} (ha : 0 < a) (h : ∑ e ∈ E, max 0 (Real.log (starKernel Q e x)) ≤ b)
    (hb : Real.exp b ≤ mulF (priceKernel Q) E x) :
    a * max 0 ((∑ e ∈ E, max 0 (Real.log (starKernel Q e x))) -
        (Real.log a + sc p 250)) ≤
      Real.exp (-sc p 250) * mulF (priceKernel Q) E x := by
  have hm (u : ℝ) : max 0 u ≤ Real.exp u :=
    max_le (Real.exp_pos _).le (by linarith [Real.add_one_le_exp u])
  refine (mul_le_mul_of_nonneg_left
    ((hm _).trans (Real.exp_le_exp.mpr (sub_le_sub_right h _))) ha.le).trans ?_
  rw [Real.exp_sub, Real.exp_add,Real.exp_log ha,Real.exp_neg]
  calc
    _ = (Real.exp (sc p 250))⁻¹ * Real.exp b := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)

lemma old_point {x : I → V} (hx : 0 < Q.w x) (E : Finset (Finset I))
    {a : ℝ} (ha : 0 < a) :
    a * max 0 ((∑ e ∈ E, max 0 (Real.log (starKernel Q e x))) -
        (Real.log a + sc p 250)) ≤
      Real.exp (-sc p 250) * mulF (priceKernel Q) E x := by
  apply price_point hx ha le_rfl
  rw [Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) fun e _ => ?_
  have h := kernel_pos hx e
  unfold priceKernel
  rcases le_total 0 (Real.log (starKernel Q e x)) with hu|hu
  · rw [max_eq_right hu, Real.exp_log h]; linarith
  rw [max_eq_left hu,Real.exp_zero];linarith

lemma old_price [Nonempty V] (hp : Large p) (hs : Fintype.card I ≤ scN p 3)
    (he : ∀ e ∈ E, e.card = 2) (hc : Q.dom (sc p 420) (Prob.pi Q.marg))
    (hku : ∀ e ∈ E, KU Q.marg (starKernel Q) e (1+eps p) (sc p 600))
    (hh : ∀ x, Q.w x ≤ Real.exp (sc p 246) * (Prob.pi Q.marg).w x * mulF H E x) :
    Q.avg (fun x => max 0 ((∑ e ∈ E, max 0 (Real.log (starKernel Q e x))) -
      (Real.log (mulF H E x) + sc p 250))) ≤ eps p := by
  refine pay hp _ _ (nonneg_prod (price_dom hp hc)) ?_
    ((priced_mass hp hs he hc hku).trans (by linarith [Real.exp_pos (sc p 172)]))
  intro x hx
  have ha := pos_of_mul_pos_right (hx.trans_le (hh x))
    (mul_nonneg (Real.exp_pos _).le (Prob.nn ..))
  have hc' : sc p 246 - sc p 250 ≤ -sc p 210 := by
    linarith [hp.mono (i:=210) (j:=246) (by decide),
      show 2*sc p 246 ≤ sc p 250 from hp.times (by decide)]
  refine (mul_le_mul_of_nonneg_right (hh x) (le_max_left ..)).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (old_point hx E ha)
    (mul_nonneg (Real.exp_pos _).le (Prob.nn ..))).trans ?_
  rw [show Real.exp (sc p 246) * (Prob.pi Q.marg).w x *
       (Real.exp (-sc p 250) * mulF (priceKernel Q) E x) =
       Real.exp (sc p 246-sc p 250) * ((Prob.pi Q.marg).w x * mulF (priceKernel Q) E x) by
        rw [sub_eq_add_neg,Real.exp_add];ring]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hc')
    (mul_nonneg (Prob.nn ..) (nonneg_prod (price_dom hp hc) x))

def clippedW (p : ℕ) (W : (I → V) → ℝ) (x : I → V) := min (W x) (Real.exp (sc p 430))

def replaceOne (H : Fac I V) (Q : Prob (I → V)) (e : Finset I) : Fac I V :=
  fun f => if f = e then starKernel Q e else H f

lemma replace_bound (hK : BoundedFac H E (sc p 420))
    (hc : Q.dom (sc p 420) (Prob.pi Q.marg)) :
    BoundedFac (replaceOne H Q e) E (sc p 420) := by
  intro f hf
  by_cases h : f = e
  · subst f
    simpa only [replaceOne,ite_true] using kernel_bound hc E e hf
  simpa only [replaceOne,h,ite_false] using hK f hf

lemma replace_test [Nonempty V] (hp : Large p) (hs : Fintype.card I ≤ scN p 3)
    (he : ∀ f ∈ E, f.card = 2) (hb : BoundedFac H E (sc p 420))
    (hc : Q.dom (sc p 420) (Prob.pi Q.marg))
    (hku : KU Q.marg (starKernel Q) e (1+eps p) (sc p 600))
    (hk : ∀ f ∈ E, f ≠ e → KU Q.marg H f 10 (sc p 500))
    {i : I} (hi : ∀ f ∈ E, i ∈ f)
    {W : (I → V) → ℝ} (hd : Depends (univ.erase i) W)
    (hn : ∀ x, 0 ≤ W x) (hw : (Prob.pi Q.marg).avg W ≤ K p) :
    (Prob.pi Q.marg).avg (fun x => mulF (replaceOne H Q e) E x * clippedW p W x) ≤
      Real.exp (sc p 172) := by
  have h (f : Finset I) (hf : f ∈ E) :
      KU Q.marg (replaceOne H Q e) f 10 (sc p 500) := by
    by_cases hx : f = e
    · subst f
      have ht := ku_up hku (l':=10) (h':=sc p 500)
        (by linarith [hp.esmall]) (hp.mono (by decide))
      simpa only [KU,replaceOne,ite_true] using ht
    simpa only [KU,replaceOne,hx,ite_false] using hk f hf hx
  have hw' : (Prob.pi Q.marg).avg (clippedW p W) ≤ K p :=
    ((Prob.pi Q.marg).avg_mono (fun _ => min_le_left ..)).trans hw
  have hc' := large_factors (replace_bound (e:=e) hb hc) (hp.mono (j:=421) (by decide))
  refine (mask_delete hp hs he hc' (by norm_num : (1:ℝ) ≤ 10) h
    (clippedW p W) (S:=univ.erase i) (fun x y h => congrArg (min · _) (hd x y h))
    (fun x => le_min (hn x) (Real.exp_pos _).le) (fun _ => min_le_right ..)
    (fun f hf hsub => notMem_erase i univ (hsub (hi f hf)))).trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add_left hw' (1/8)) (by positivity)).trans
    (hp.priced (hp.card hs he))


lemma repl_eq (Q : Prob (I → V)) (he : e ∈ E) (x : I → V) :
    mulF (replaceOne H Q e) E x = starKernel Q e x * mulF H (E.erase e) x := by
  unfold mulF
  rw [← mul_prod_erase _ _ he]
  simp only [replaceOne,ite_true]
  congr 1
  exact prod_congr rfl fun f hf => by rw [ite_eq_right (mem_erase.mp hf).1]

private lemma promote (hp : Large p) {u k L w q t r : ℝ}
    (_hn : 0 ≤ u) (hu : u ≤ Real.exp (L + sc p 165)) (hk : 0 < k)
    (hq : 0 ≤ q) (ht : 0 ≤ t) (hr : 0 ≤ r)
    (hw : w ≤ Real.exp (cut p + change p) * (u * r) * q * t) :
    w * max 0 (Real.log k - (L + sc p 220)) ≤ Real.exp (-sc p 210) * (q * (k*r*t)) := by
  have h1 (x : ℝ) : max 0 x ≤ Real.exp x :=
    max_le (Real.exp_pos _).le (by linarith [Real.add_one_le_exp x])
  let g := max 0 (Real.log k - (L + sc p 220))
  have hg : 0 ≤ g := le_max_left ..
  have hu' : u * g ≤ Real.exp (sc p 165 - sc p 220) * k := by
    refine (mul_le_mul hu (h1 _) hg (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,
      show L + sc p 165 + (Real.log k - (L + sc p 220)) =
        sc p 165 - sc p 220 + Real.log k by ring,Real.exp_add,Real.exp_log hk]
  have hs : cut p + change p + (sc p 165 - sc p 220) ≤ -sc p 210 := by
    unfold cut
    linarith [hp.change_le, hp.mono (i:=180) (j:=210) (by decide),
      hp.mono (i:=165) (j:=210) (by decide),hp.mono (i:=190) (j:=210) (by decide),
      show 4*sc p 210 ≤ sc p 220 from hp.times (by decide)]
  calc
    _ ≤ Real.exp (cut p + change p) * (u*r) * q * t * g :=
      mul_le_mul_of_nonneg_right hw hg
    _ = Real.exp (cut p + change p) * (q * (r * t)) * (u * g) := by ring
    _ ≤ Real.exp (cut p + change p) * (q * (r * t)) *
        (Real.exp (sc p 165 - sc p 220) * k) :=
      mul_le_mul_of_nonneg_left hu' (by positivity)
    _ = Real.exp (cut p + change p + (sc p 165 - sc p 220)) * (q * (k*r*t)) := by
      rw [Real.exp_add (cut p + change p)];ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hs) (by positivity)

private lemma clip_tail (hp : Large p) {u k L w q : ℝ}
    (hu : Real.exp (sc p 430) ≤ u) (hk : 0 < k) (hk' : k ≤ Real.exp (sc p 420))
    (hL : 0 ≤ L) (hq : 0 ≤ q) (hw : w ≤ Real.exp (sc p 420)*q) :
    w * max 0 (Real.log k - (L + sc p 220)) ≤ Real.exp (-sc p 210) * (q * u) := by
  have hm : max 0 (Real.log k - (L + sc p 220)) ≤ Real.exp (sc p 420) := by
    apply max_le (Real.exp_pos _).le
    linarith [(Real.log_le_iff_le_exp hk).mpr hk',sc_pos p 220,Real.add_one_le_exp (sc p 420)]
  have hs : sc p 420 + sc p 420 ≤ -sc p 210 + sc p 430 := by
    linarith [hp.mono (i:=210) (j:=420) (by decide),
      show 3*sc p 420 ≤ sc p 430 from hp.times (by decide)]
  refine (mul_le_mul hw hm (le_max_left ..) (by positivity)).trans ?_
  rw [mul_right_comm, ← Real.exp_add, mul_comm q, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr hs).trans
    (by rw [Real.exp_add];exact mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le)) hq

lemma mixed_price [Nonempty V] (hp : Large p) (hs : Fintype.card I ≤ scN p 3)
    (he : ∀ f ∈ E, f.card = 2) (hb : BoundedFac H E (sc p 420))
    (hc : Q.dom (sc p 420) (Prob.pi Q.marg)) (hem : e ∈ E)
    (hku : KU Q.marg (starKernel Q) e (1+eps p) (sc p 600))
    (hk : ∀ f ∈ E, f ≠ e → KU Q.marg H f 10 (sc p 500))
    {i : I} (hi : ∀ f ∈ E, i ∈ f)
    {W : (I → V) → ℝ} (hd : Depends (univ.erase i) W)
    (hn : ∀ x, 0 ≤ W x) (hw : (Prob.pi Q.marg).avg W ≤ K p)
    {L : ℝ} (hL : 0 ≤ L)
    (hu : ∀ x, 0 < Q.w x → H e x ≤ Real.exp (L + sc p 165))
    (hQ : ∀ x, Q.w x ≤ Real.exp (cut p + change p) * mulF H E x *
      (Prob.pi Q.marg).w x * W x) :
    Q.avg (fun x => max 0 (Real.log (starKernel Q e x) - (L + sc p 220))) ≤ eps p := by
  let f (x : I → V) := mulF (replaceOne H Q e) E x * clippedW p W x
  have hfn (x : I → V) : 0 ≤ f x :=
    mul_nonneg (nonneg_prod (replace_bound hb hc) _) (le_min (hn x) (Real.exp_pos _).le)
  refine pay hp Q _ (f:=fun x => f x + W x)
    (fun x => add_nonneg (hfn x) (hn x)) ?_ ?_
  · intro x hx
    have hnq := (Prob.pi Q.marg).nn x
    by_cases h : W x ≤ Real.exp (sc p 430)
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hn x)) hnq) (Real.exp_pos _).le)
      have hr : 0 ≤ mulF H (E.erase e) x :=
        nonneg_prod (fun j hj => hb j (mem_erase.mp hj).2) _
      have heq : mulF H E x = H e x * mulF H (E.erase e) x :=
        (mul_prod_erase _ _ hem).symm
      have hg := hQ x
      rw [heq] at hg
      unfold f
      rw [repl_eq _ hem,clippedW,min_eq_left h]
      exact promote hp ((hb e hem).2 x).1 (hu x hx) (kernel_pos hx _) hnq (hn x) hr hg
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hfn x)) hnq) (Real.exp_pos _).le)
      exact clip_tail hp (le_of_not_ge h) (kernel_pos hx e) ((kernel_bound hc E e hem).2 x).2
        hL hnq (hc x)
  rw [Prob.avg_add,two_mul]
  exact add_le_add (replace_test hp hs he hb hc hku hk hi hd hn hw)
    (hw.trans ((hp.mono (i:=169) (j:=172) (by decide)).trans
      (by linarith [Real.add_one_le_exp (sc p 172)])))

end R3.Star

end
