import Conjectures.Cuts.Refute7e056058e0767656293a7779.P008
import Conjectures.Cuts.Refute7e056058e0767656293a7779.P010
import Conjectures.Cuts.Refute7e056058e0767656293a7779.P014
import Conjectures.Cuts.Refute7e056058e0767656293a7779.P015

/-! Truncating the scores of a single optimized block. -/
noncomputable section
open scoped Classical
open Finset Filter Real
namespace R3.Pressure
open Params
namespace Truncation
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
  {A : OptProblem I V} {p k : ℕ} {Z : OptResult A} {S : Finset I}

lemma small (hp : 1 ≤ p) : optPrec p A ≤ (sc p 20)⁻¹ := by
  unfold optPrec
  split
  · exact inv_anti₀ (sc_pos _ _) (sc_mono hp (by decide : 20 ≤ 170))
  · exact inv_anti₀ (sc_pos _ _) (sc_mono hp (by decide : 20 ≤ 90))

lemma host_sub (hf : S ∈ A.faces) : pairs S ⊆ A.edges := by
  intro e he
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp he
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hc⟩,?_⟩
  exact (card_le_card (inter_subset_inter_right hs)).trans (mem_filter.mp hf).2

lemma graph_pos (Z : OptResult A) {x} (hx : 0 < Z.Q.w x) (S : Finset I) :
    0 < Z.Γ S x := Transfer.graph_pos _ hx S

lemma face_pos (Z : OptResult A) (D : ℝ) {x} (hx : 0 < Z.Q.w x) (S : Finset I) :
    0 < Z.F D S x := by
  unfold OptResult.F
  split
  · exact lt_min (div_pos (Z.Q.within_pos _ hx) (graph_pos Z hx S)) (exp_pos _)
  · exact zero_lt_one

lemma product_nn (Z : OptResult A) (D : ℝ) (x : I → V) : 0 ≤ product Z D x :=
  mul_nonneg (prod_nonneg fun _ _ => K_nn _ _ _) (prod_nonneg fun _ _ => F_nn _ _ _ _)

lemma kg_upper [Nonempty V] (h : OptEstimates p k Z) (h₀ : 3 ≤ p)
    (hp : ProductEstimate p) (hf : S ∈ A.faces) :
    (Prob.pi Z.ν).avg (kg Z.K S) ≤ 2 := by
  have h1 : 1 ≤ p := by omega
  have hs : S.card = 3 := (mem_powersetCard.mp (mem_filter.mp hf).1).2
  have ha : (S.card : ℝ) ≤ sc p 4 := (Nat.cast_le.mpr (hs.le.trans h₀)).trans
    (le_sc h1 (by norm_num))
  have hu : ∀ e ∈ pairs S, KU Z.ν Z.K e (1+(sc p 40)⁻¹) (sc p 500) := by
    intro e he f hg
    exact (h.tests.ku e (host_sub hf he) f hg).trans
      (add_le_add le_rfl (exp_le_exp.mpr (neg_le_neg (sc_mono h1 (by decide : 500≤710)))))
  have hl : ∀ e ∈ pairs S, 1-(sc p 40)⁻¹ ≤ (Prob.pi Z.ν).avg (Z.K e) := by
    intro e he
    rw [h.tests.pairMean _ (host_sub hf he)]
    exact sub_le_self _ (inv_nonneg.mpr (sc_pos ..).le)
  have hh := hp Z.ν Z.K Z.K S (pairs S) ∅ ha (Subset.refl _) (empty_subset _)
    ⟨fun e he => (mem_powersetCard.mp he).2,by simp⟩
    (fun e he => h.bounded e (host_sub hf he)) (by simp [BoundedFac]) hu (by simp) hl (by simp)
  simp only [mulF,prod_empty,mul_one] at hh
  have hh' : |(Prob.pi Z.ν).avg (kg Z.K S)-1| ≤ (sc p 20)⁻¹ := hh
  linarith only [(abs_le.mp hh').2,inv_le_one_of_one_le₀ (sc_one p 20)]

lemma pos_energy : 0 ≤ energy p k := mul_nonneg (pow_nonneg (sc_pos _ _).le _) (d_pos _ _).le

lemma face_moment [Nonempty V] (h : OptEstimates p k Z) (h₀ : 3 ≤ p)
    (hp : ProductEstimate p) (hf : S ∈ A.faces) :
    Z.Q.avg (fun x => exp (-(log (Z.F (energy p k) S x)))) ≤ 3 := by
  let R := Prob.pi Z.ν
  let f := fun x => exp (-(log (Z.F (energy p k) S x)))
  let D := energy p k
  have hd : Depends S f :=
    fun x y hxy => congrArg (fun a => exp (-log a)) (F_dep Z D S _ _ hxy)
  have hl : Z.Q.avg f ≤ (Z.Q.avg (fun _ => 1) + R.avg (kg Z.K S)) := by
    let P := Z.Q
    have hu : Depends S (fun _ : I → V => (1:ℝ)) := fun _ _ _ => rfl
    rw [← Opt.disintegrate Z.ac_nu S hd, ← Opt.disintegrate Z.ac_nu S hu,
      ← Prob.avg_add]
    apply Prob.avg_mono_w
    intro x hx
    have hν := R.within_pos S hx
    have hk := Z.kg_nonneg S x
    let m := Z.Q.within S x
    let u := R.within S x
    have hmp : 0 ≤ m := Z.Q.mass_nonneg _
    have hv : 0 < u := hν
    have hbase : Z.Γ S x = u * kg Z.K S x := by
      unfold u R
      rw [Prob.within_pi];rfl
    change m/u*f x ≤ m/u*1 + kg Z.K S x
    rcases hmp.eq_or_lt with hz|hm
    · simpa only [← hz,zero_div,zero_mul,zero_add] using hk
    have hqx : ∃ z, 0 < Z.Q.w z ∧ ∀ i ∈ S,z i = x i := witness _ _ _ hm
    obtain ⟨z,hz,he⟩ := hqx
    have hxg : 0 < Z.Γ S x := (graph_pos Z hz S).trans_eq (Γ_dep Z S z x he)
    have hF : 0 < Z.F D S x := (face_pos Z D hz S).trans_eq (F_dep Z D S z x he)
    have hf' : f x = (Z.F D S x)⁻¹ := by
      change exp (-log (Z.F D S x)) = _
      rw [exp_neg,exp_log hF]
    rw [hf',OptResult.F,ite_eq_left hf,mul_one]
    rcases le_total (Z.Q.within S x / Z.Γ S x) (exp (4*D+40)) with hmin|hmin
    · rw [min_eq_left hmin,inv_div]
      have he : m/u * (Z.Γ S x / m) = kg Z.K S x := by rw [hbase];field_simp
      exact he.le.trans (le_add_of_nonneg_left (div_nonneg hmp hv.le))
    · rw [min_eq_right hmin]
      exact (mul_le_of_le_one_right (div_nonneg hmp hv.le)
        (inv_le_one_of_one_le₀ (one_le_exp (by have hD : 0 ≤ D := pos_energy;linarith)))).trans
          (le_add_of_nonneg_right hk)
  rw [Prob.avg_one] at hl
  exact hl.trans ((add_le_add le_rfl (kg_upper h h₀ hp hf)).trans (by norm_num))

lemma d_moment (Z : OptResult A) (he : S ∈ A.edges) :
    Z.Q.avg (fun x => exp (- Z.d S x)) ≤ 3 := by
  calc
    _ ≤ Z.Q.avg (fun x => 1 + exp (- Z.d S x / A.β)) := by
      apply Z.Q.avg_mono
      intro x
      rcases le_total 0 (Z.d S x) with h|h
      · exact (exp_le_one_iff.mpr (neg_nonpos.mpr h)).trans
          (le_add_of_nonneg_right (exp_pos _).le)
      · apply le_add_of_nonneg_of_le zero_le_one (exp_le_exp.mpr _)
        exact le_div_self (neg_nonneg.mpr h) Z.good.beta.1
          (by linarith [Z.good.beta.2])
    _ ≤ 3 := by
      rw [Prob.avg_add,Prob.avg_one]
      linarith only [Z.d_moment S he]

lemma clipped (J x : ℝ) : max (-J) x ≤ x + exp (-J) * exp (-x) := by
  rw [← exp_add]
  exact max_le (by linarith only [add_one_le_exp (-J + -x)]) (le_add_of_nonneg_right (exp_pos _).le)

lemma tilde_eq (Z : OptResult A) (x : I → V) :
    Z.Γ univ x = (Prob.pi Z.ν).w x * mulF Z.K A.edges x := by
  unfold OptResult.Γ kg mulF
  apply congrArg (fun a => (∏ i, (Z.ν i).w (x i))*a)
  exact (prod_subset (show A.edges ⊆ pairs univ from filter_subset ..)
    (fun e _ hn => by rw [OptResult.K,ite_eq_right hn])).symm

lemma prod_ll (Z : OptResult A) (D : ℝ) :
    let f := fun x => Z.Γ univ x * mulF (Z.F D) A.faces x / A.prior.w x
    Z.Q.avg (fun x => log (f x)) =
      Z.Q.avg (fun x => log (Z.Γ univ x / A.prior.w x)) +
      ∑ e ∈ A.faces, Z.Q.avg (fun x => log (Z.F D e x)) := by
  dsimp only
  rw [← Z.Q.avg_sum A.faces (fun e x => log (Z.F D e x)),← Prob.avg_add]
  apply Z.Q.avg_congr_w
  intro x hx
  have ha := Prob.ac_pos Z.ac hx
  have hb := graph_pos Z hx univ
  have hc : 0 < mulF (Z.F D) A.faces x := prod_pos fun e _ => face_pos Z D hx e
  rw [log_div (mul_pos hb hc).ne' ha.ne',log_mul hb.ne' hc.ne',log_div hb.ne' ha.ne',
    mulF,log_prod (fun e _ => (face_pos Z D hx e).ne')]
  ring

lemma prod_ll_cost (Z : OptResult A) (D : ℝ)
    (hu : (Prob.pi Z.ν).avg (product Z D) ≤ 1 + (sc p 20)⁻¹) :
    Z.Q.avg (fun x => log (Z.Γ univ x / A.prior.w x)) +
      (∑ e ∈ A.faces, Z.Q.avg (fun x => log (Z.F D e x))) ≤ A.D₀ Z.Q + (sc p 20)⁻¹ := by
  let f (x : I → V) := Z.Γ univ x * mulF (Z.F D) A.faces x / A.prior.w x
  have hm (x) : f x = (Prob.pi Z.ν).w x * product Z D x / A.prior.w x := by
    unfold f product
    rw [tilde_eq,mul_assoc]
  have nn (x) : 0 ≤ f x := by
    rw [hm]
    exact div_nonneg (mul_nonneg (Prob.nn ..) (product_nn _ _ _)) (Prob.nn ..)
  have hpos (x) (hx : 0 < Z.Q.w x) : 0 < f x :=
    div_pos (mul_pos (graph_pos Z hx _) (prod_pos fun e _ => face_pos Z _ hx e)) (Prob.ac_pos Z.ac hx)
  have ht : A.prior.avg f ≤ 1+(sc p 20)⁻¹ := by
    apply le_trans _ hu
    apply sum_le_sum
    intro x _
    rw [hm]
    rcases (A.prior.nn x).eq_or_lt with h|h
    · rw [← h,zero_mul]
      exact mul_nonneg (Prob.nn ..) (product_nn ..)
    · exact (mul_div_cancel₀ _ h.ne').le
  have hh := gibbs_log Z.ac f nn hpos
  obtain ⟨z,hz⟩ := Z.Q.pos_some
  have hp : 0 < A.prior.avg f := sum_pos'
    (fun i _ => mul_nonneg (Prob.nn ..) (nn _))
    ⟨z,mem_univ _,mul_pos (Prob.ac_pos Z.ac hz) (hpos _ hz)⟩
  rw [← prod_ll Z D]
  change Z.Q.avg (fun x => log (f x)) ≤ KL Z.Q A.prior + _
  linarith only [ht,hh,log_le_sub_one_of_pos hp]

lemma avg_scores (hp : 1 ≤ p) (h : OptEstimates p k Z)
    (hu : (Prob.pi Z.ν).avg (product Z (energy p k)) ≤ 1+(sc p 20)⁻¹) :
    (∑ e ∈ A.edges, Z.Q.avg (Z.d e)) +
      (∑ f ∈ A.faces, Z.Q.avg (fun x => log (Z.F (energy p k) f x))) ≤ Z.E+3 := by
  have hh := h.lowerprice
  have h1 := (abs_le.mp h.gcomp).2
  unfold OptResult.R OptProblem.residual at hh
  unfold OptResult.G₀ at h1
  linarith only [prod_ll_cost Z (energy p k) hu,hh,h1,small (A:=A) hp,inv_le_one_of_one_le₀ (sc_one p 20)]

lemma clip_small (hp : 2 ≤ p) : floorCost p ≤ sc p 9 := by
  rw [floorCost,t_cast]
  exact sc_pow_le (by omega) (by decide) hp

lemma floor_exp (hp : 20 ≤ p) : exp (-floorCost p) ≤ (sc p 20)⁻¹ := by
  rw [exp_neg]
  apply inv_anti₀ (sc_pos p 20)
  rw [← Real.log_le_iff_le_exp (sc_pos p 20)]
  have h₁ : 1 ≤ p := by omega
  have h₂ := (pow_le_pow_left₀ (Nat.cast_nonneg p)
    (le_sc h₁ (by decide : 1 ≤ 1)) 20).trans (sc_pow_le h₁ (by decide : 1<3) hp)
  rw [floorCost,t_cast]
  exact (sc_log_le _ _).trans (h₂.trans (le_self_pow₀ (sc_one p 3) (by decide)))

lemma clip_mask (hp : 2 ≤ p) (x : ℝ) : 0 ≤ clip p x + sc p 9 ∧ clip p x + sc p 9 ≤ 2*sc p 9 := by
  have hu : clip p x ≤ sc p 9 := min_le_left ..
  have hl : -sc p 9 ≤ clip p x :=
    le_min (by linarith [sc_pos p 9]) ((neg_le_neg (clip_small hp)).trans (le_max_left _ _))
  constructor <;> linarith

variable {α : Type} [Fintype α]

private lemma transfer (hp : 20 ≤ p)
    (P Q : Prob α) (W g : α → ℝ)
    (hw : |P.avg W - 1| ≤ (sc p 20)⁻¹)
    (he : Q.avg (fun x => exp (-g x)) ≤ 3)
    (ht : ∀ m : ℝ → ℝ, Mask m →
      P.avg (fun x => W x * m (g x)) ≤ Q.avg (fun x => m (g x)) + 10/(sc p 20)) :
    P.avg (fun x => W x * clip p (g x)) ≤ Q.avg g + 25*(sc p 9)*(sc p 20)⁻¹ := by
  let U := sc p 9
  let δ := (sc p 20)⁻¹
  let j := floorCost p
  have hU : 0 < U := sc_pos ..
  have hδ : 0 < δ := inv_pos.mpr (sc_pos ..)
  let m (x : ℝ) := (clip p x + U) / (2*U)
  have hm : Mask m := by
    intro x
    obtain ⟨h1,h2⟩ := clip_mask (show 2 ≤ p by omega) x
    exact ⟨div_nonneg h1 (by positivity),div_le_one_of_le₀ h2 (by positivity)⟩
  have hu := ht m hm
  have mi (x) : 2*U*m x = clip p x + U := mul_div_cancel₀ _ (by positivity)
  have h1 : 2*U * P.avg (fun x => W x * m (g x)) =
      P.avg (fun x => W x * clip p (g x)) + P.avg W * U := by
    rw [← P.avg_const_mul,← P.avg_mul,← P.avg_add]
    exact P.avg_congr_w fun x _ => by rw [mul_left_comm,mi,mul_add]
  have h2 : 2*U * Q.avg (fun x => m (g x)) = Q.avg (fun x => clip p (g x)) + U := by
    rw [← Q.avg_const_mul];simp only [mi,Q.avg_add,Q.avg_const]
  have h3 : Q.avg (fun x => clip p (g x)) ≤ Q.avg g + 3*δ := by
    have h := Q.avg_mono (g:=fun x => g x + exp (-j)*exp (-g x))
      (f:=fun x => clip p (g x)) (fun x => (min_le_right _ _).trans (clipped j (g x)))
    rw [Q.avg_add,Q.avg_const_mul] at h
    have he' : exp (-j) ≤ δ := floor_exp hp
    linarith only [h,mul_le_mul_of_nonneg_left he (exp_pos (-j)).le,he']
  have h4 := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*U)
  rw [h1,mul_add,h2,div_eq_mul_inv] at h4
  have h5 : 1 - P.avg W ≤ δ := by linarith only [(abs_le.mp hw).1]
  have h6 : 1 ≤ U := sc_one ..
  change _ ≤ _ + 25*U*δ
  linarith only [h3,h4,mul_le_mul_of_nonneg_right h5 hU.le,
    mul_le_mul_of_nonneg_right h6 hδ.le,hδ]

lemma small_step (hp : 20 ≤ p) (h : OptEstimates p k Z) [Nonempty V] (hpost : Post p k Z)
    (hk : 1 ≤ k) (hkp : k ≤ p) (ht : ProjectionAt p)
    (hs : S.card ≤ 3) (ha : A.allowed S)
    (g : (I → V) → ℝ) (hd : Depends S g)
    (he : Z.Q.avg (fun x => exp (-g x)) ≤ 3) :
    (Prob.pi Z.ν).avg (fun x => product Z (energy p k) x * clip p (g x)) ≤
      Z.Q.avg g + 25*(sc p 9)*(sc p 20)⁻¹ := by
  have hh := ht Z hk hkp hpost h
  exact transfer hp _ _ _ _ hh.1 he (fun m hm =>
    hh.2 S _ hs ha (fun x y hxy => congrArg m (hd x y hxy)) (fun _ => hm _))

omit [DecidableEq I] [Fintype V] in
lemma count (r : ℕ) :
    ((univ : Finset I).powersetCard r).card ≤ (Fintype.card I)^r := by
  rw [card_powersetCard,card_univ]
  exact Nat.choose_le_pow ..

lemma size_t (h : Post p k Z) : (Fintype.card I:ℝ) ≤ sc p 3 := by
  rw [← t_cast,←h.sz]
  exact_mod_cast (Nat.le_succ _).trans Z.good.size

lemma size_S (h : Post p k Z) {E : Finset (Finset I)} (r : ℕ) (hE : E ⊆ powersetCard r univ)
    (hr : r ≤ 3) : (E.card:ℝ) ≤ (sc p 3)^3 := by
  have he : E.card ≤ (Fintype.card I)^r := (card_le_card hE).trans (count (I:=I) r)
  have hc : (E.card:ℝ) ≤ (Fintype.card I:ℝ)^r := by exact_mod_cast he
  exact hc.trans ((pow_le_pow_left₀ (by positivity) (size_t h) _).trans
    (pow_le_pow_right₀ (sc_one ..) hr))

lemma clipped_bound [Nonempty V] (hp : 20 ≤ p) (hk : 1 ≤ k) (hkp : k ≤ p)
    (ha : Post p k Z) (h : OptEstimates p k Z) (hp0 : ProductEstimate p)
    (ht : ProjectionAt p) (hnum : 50 * (sc p 9)^4 ≤ sc p 20) :
    (Prob.pi Z.ν).avg (fun x => product Z (energy p k) x * clippedSum p k Z x) ≤ Z.E+5 := by
  let W := product Z (energy p k)
  let R := Prob.pi Z.ν
  let δ := 25*(sc p 9)*(sc p 20)⁻¹
  have hδ : 0 ≤ δ := by unfold δ;have := sc_pos p 9;have := sc_pos p 20; positivity
  have e_step (e) (he : e ∈ A.edges) :
      R.avg (fun x => W x * clip p (Z.d e x)) ≤ Z.Q.avg (Z.d e)+δ := by
    exact small_step hp h ha hk hkp ht ((mem_powersetCard.mp (mem_filter.mp he).1).2.le.trans
      (by decide)) (mem_filter.mp he).2 _ (d_dep Z he) (d_moment Z he)
  have f_step (f) (hf : f ∈ A.faces) :
      R.avg (fun x => W x * clip p (log (Z.F (energy p k) f x))) ≤
        Z.Q.avg (fun x => log (Z.F (energy p k) f x))+δ := by
    exact small_step hp h ha hk hkp ht (mem_powersetCard.mp (mem_filter.mp hf).1).2.le
      (mem_filter.mp hf).2 _ (fun x y he => congrArg log (F_dep _ _ _ x y he))
      (face_moment h (by omega) hp0 hf)
  have h_e := sum_le_sum e_step
  have h_f := sum_le_sum f_step
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at h_e h_f
  have hhi := (abs_le.mp (ht Z hk hkp ha h).1).2
  have h_avg := avg_scores (by omega) h (by linarith only [hhi])
  have he' : (A.edges.card:ℝ) ≤ (sc p 3)^3 :=
    size_S ha 2 (filter_subset ..) (by decide)
  have hf' : (A.faces.card:ℝ) ≤ (sc p 3)^3 :=
    size_S ha 3 (filter_subset ..) le_rfl
  have htol : ((A.edges.card:ℝ) + A.faces.card) * δ ≤ 1 := by
    have hc : sc p 3 ^ 3 ≤ sc p 9 ^ 3 :=
      pow_le_pow_left₀ (sc_pos ..).le (sc_mono (by omega) (by decide)) _
    have hb : (A.edges.card:ℝ) + A.faces.card ≤ 2*(sc p 9)^3 := by linarith only [hc,he',hf']
    apply le_trans (mul_le_mul_of_nonneg_right hb hδ)
    rw [show 2*(sc p 9)^3*δ = 50*(sc p 9)^4 / sc p 20 by unfold δ;ring]
    exact div_le_one_of_le₀ hnum (sc_pos ..).le
  unfold clippedSum
  simp only [mul_add,mul_sum,Prob.avg_add]
  rw [R.avg_sum A.edges (fun e x => W x * clip p (Z.d e x)),
      R.avg_sum A.faces (fun f x => W x * clip p (log (Z.F (energy p k) f x)))]
  linarith only [h_avg,h_e,h_f,htol]

lemma fail_score (Z : OptResult A) {D J : ℝ} {x : I → V} (hx : 0 < Z.Q.w x)
    (hh : ¬localOK Z D J S x) :
    (S ∈ A.edges ∧ Z.d S x < -J) ∨ (S ∈ A.faces ∧ log (Z.F D S x) < -J) := by
  by_contra h
  apply hh
  have h1 := not_or.mp h
  refine ⟨Z.Q.within_pos _ hx,fun he => ⟨Z.K_pos hx he,?_,le_of_not_gt (fun hu => h1.1 ⟨he,hu⟩)⟩,
    fun hf => ⟨face_pos _ _ hx _,le_of_not_gt (fun hu => h1.2 ⟨hf,hu⟩)⟩⟩
  exact mul_pos (Z.pos _ hx _ he) (exp_pos _)

def penalty (Z : OptResult A) (D : ℝ) (S : Finset I) (x : I → V) : ℝ :=
  (if S ∈ A.edges then exp (-(Z.d S x)) else 0) +
    (if S ∈ A.faces then exp (-log (Z.F D S x)) else 0)

lemma pen_nn (Z : OptResult A) (D : ℝ) (S : Finset I) (x : I → V) : 0 ≤ penalty Z D S x := by
  unfold penalty
  split_ifs <;> positivity

lemma bad_mass [Nonempty V] (hp : 20 ≤ p) (h : OptEstimates p k Z) (hp0 : ProductEstimate p)
    (S : Finset I) :
    Z.Q.avg (fun x => if localOK Z (energy p k) (floorCost p) S x then 0 else 1) ≤
      6 * (sc p 20)⁻¹ := by
  let F := penalty Z (energy p k) S
  have hi : Z.Q.avg F ≤ 6 := by
    unfold F penalty
    rw [Prob.avg_add]
    apply (add_le_add _ _).trans (by norm_num : (3:ℝ)+3 ≤ 6)
    · by_cases he : S ∈ A.edges
      · simpa only [ite_eq_left he] using d_moment Z he
      · simp only [ite_eq_right he,Prob.avg_zero];norm_num
    · by_cases he : S ∈ A.faces
      · simpa only [ite_eq_left he] using face_moment h (by omega) hp0 he
      · simp only [ite_eq_right he,Prob.avg_zero];norm_num
  have hle : Z.Q.avg (fun x => exp (-floorCost p) * F x) ≤ 6 * (sc p 20)⁻¹ := by
    rw [Prob.avg_const_mul,mul_comm]
    exact mul_le_mul hi (floor_exp hp) (exp_pos _).le (by norm_num)
  apply le_trans _ hle
  apply Prob.avg_mono_w
  intro x hx
  split
  · exact mul_nonneg (exp_pos _).le (pen_nn ..)
  next hh =>
    have hu : exp (floorCost p) ≤ F x := by
      rcases fail_score Z hx hh with ⟨he,hd⟩|⟨he,hd⟩
      · unfold F penalty
        rw [ite_eq_left he]
        exact le_add_of_le_of_nonneg (exp_le_exp.mpr (by linarith only [hd])) (by split <;> positivity)
      · unfold F penalty
        rw [ite_eq_left he]
        exact le_add_of_nonneg_of_le (by split <;> positivity) (exp_le_exp.mpr (by linarith only [hd]))
    rw [exp_neg]
    simpa only [inv_mul_cancel₀ (exp_pos _).ne'] using
      mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (exp (floorCost p))⁻¹)

def bad (Z : OptResult A) (p k : ℕ) (S : Finset I) (x : I → V) : ℝ :=
  if localOK Z (energy p k) (floorCost p) S x then 0 else 1

lemma bad_step [Nonempty V] (hp : 20 ≤ p) (hk : 1 ≤ k) (hkp : k ≤ p)
    (ha : Post p k Z) (h : OptEstimates p k Z) (hp0 : ProductEstimate p)
    (ht : ProjectionAt p) (hs : S.card ≤ 3) (hl : A.allowed S) :
    (Prob.pi Z.ν).avg (fun x => product Z (energy p k) x * bad Z p k S x) ≤
      16*(sc p 20)⁻¹ := by
  have hd : Depends S (bad Z p k S) := by
    intro x y hxy
    unfold bad
    rw [localOK_depends Z _ _ S x y hxy]
  have hm : Mask (bad Z p k S) := by
    intro x
    unfold bad;split <;> norm_num
  have he := (ht Z hk hkp ha h).2 S _ hs hl hd hm
  have hh : Z.Q.avg (bad Z p k S) ≤ 6*(sc p 20)⁻¹ := bad_mass hp h hp0 S
  rw [div_eq_mul_inv] at he
  linarith only [he,hh]

def short (A : OptProblem I V) : Finset (Finset I) :=
  univ.filter (fun S => S.card ≤ 3 ∧ A.allowed S)

lemma short_size (h : Post p k Z) : ((short A).card:ℝ) ≤ 4 * (sc p 3)^3 := by
  let L (r : ℕ) := powersetCard r (univ : Finset I)
  have hs : short A ⊆ (range 4).biUnion L := by
    intro e he
    have hh := (mem_filter.mp he).2.1
    exact mem_biUnion.mpr ⟨e.card,mem_range.mpr (by omega),mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
  have hc : ((short A).card:ℝ) ≤ ∑ r ∈ range 4, ((L r).card:ℝ) := by
    exact_mod_cast ((card_le_card hs).trans card_biUnion_le)
  apply hc.trans
  calc
    _ ≤ ∑ _r ∈ range 4, sc p 3 ^ 3 := sum_le_sum fun r hr =>
      size_S h r (Subset.refl _) (Nat.le_of_lt_succ (mem_range.mp hr))
    _ = _ := by simp

lemma valid_cost [Nonempty V] (hp : 20 ≤ p) (hk : 1 ≤ k) (hkp : k ≤ p)
    (ha : Post p k Z) (h : OptEstimates p k Z) (hp0 : ProductEstimate p)
    (ht : ProjectionAt p) (hnum : 64*(sc p 10)^4 ≤ sc p 20) :
    (Prob.pi Z.ν).avg (fun x => if validScores p k Z x then 0 else product Z (energy p k) x) ≤
      (sc p 10)⁻¹ := by
  let P := Prob.pi Z.ν
  let W := product Z (energy p k)
  have hm (x : I → V) (S : Finset I) : 0 ≤ W x * bad Z p k S x :=
    mul_nonneg (product_nn ..) (by unfold bad; split <;> norm_num)
  have hh : ∀ S ∈ short A, P.avg (fun x => W x * bad Z p k S x) ≤ 16*(sc p 20)⁻¹ :=
    fun _ hs => bad_step hp hk hkp ha h hp0 ht (mem_filter.mp hs).2.1 (mem_filter.mp hs).2.2
  apply le_trans (b:=P.avg (fun x => ∑ S ∈ short A, W x * bad Z p k S x))
  · apply P.avg_mono
    intro x
    split
    · exact sum_nonneg fun S _ => hm x S
    next hn =>
      unfold validScores at hn
      push Not at hn
      obtain ⟨S,hS,hA,hbad⟩ := hn
      have mem : S ∈ short A := mem_filter.mpr ⟨mem_univ _,hS,hA⟩
      exact (show product Z (energy p k) x = W x * bad Z p k S x by
        rw [bad,ite_eq_right hbad,mul_one]).le.trans
          (single_le_sum (f:=fun S => W x * bad Z p k S x) (fun j _ => hm _ j) mem)
  rw [P.avg_sum (short A) (fun S x => W x * bad Z p k S x)]
  apply (sum_le_sum hh).trans
  rw [sum_const,nsmul_eq_mul]
  have hu := sc_pos p 20
  have hl := sc_pos p 10
  have hq : 4*(sc p 3)^3 ≤ 4*(sc p 10)^3 := by
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sc_pos ..).le (sc_mono (by omega) (by decide)) _) (by norm_num)
  apply (mul_le_mul_of_nonneg_right ((short_size ha).trans hq) (by positivity :
    0 ≤ 16*(sc p 20)⁻¹)).trans
  field_simp
  linarith only [hnum]

end Truncation

theorem clip_at : ∀ᶠ p : ℕ in atTop, ProductEstimate p → ProjectionAt p → ClipAt p := by
  filter_upwards [eventually_ge_atTop 20,sc_absorb (by decide : 9<20) 50 4,
    sc_absorb (by decide : 10<20) 64 4] with p hp hu hv hpt ht I V _ _ _ _ A Z k hk hkp ha he
  exact ⟨Truncation.clipped_bound hp hk hkp ha he hpt ht hu,
    Truncation.valid_cost hp hk hkp ha he hpt ht hv⟩

end R3.Pressure

end

/-! A projection bound for local tests in Section 8 of Hexagon 2612.02598v2.
At a triple the capped density is dominated by the original law. At smaller
sets the independent refreshment costs at most four times its rate. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Pressure
open Params PacketAttach Ins

namespace SmallProjection

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : OptProblem I V} {p k : ℕ} {Z : OptResult A} {S : Finset I}

lemma trim_allowed (ha : A.allowed S) (n : ℕ) :
    trim S ((powersetCard n univ).filter A.allowed) = powersetCard n S := by
  ext e
  simp only [trim,mem_filter,mem_powersetCard,subset_univ,true_and]
  constructor
  · exact fun h => ⟨h.2,h.1.1⟩
  · rintro ⟨he,hc⟩
    exact ⟨⟨hc,(card_le_card (inter_subset_inter he (Subset.refl _))).trans ha⟩,he⟩

lemma zero_one {f : (I → V) → ℝ} (h : S.card ≤ 1) (hd : Depends S f) :
    (Prob.pi Z.ν).avg f = Z.Qtilde.avg f := by
  rcases h.eq_or_lt with h|h
  · obtain ⟨i,rfl⟩ := card_eq_one.mp h
    let g := fun y : V => f (fun _ => y)
    have he : f = (fun x => g (x i)) := funext fun x => hd _ _ (by simp)
    rw [he, Prob.avg_pi_apply Z.ν i g, ← Z.Qtilde_marg i, Opt.log_push_single]
  have he : S = ∅ := card_eq_zero.mp (by omega)
  obtain ⟨x,_⟩ := Z.Q.pos_some
  have hf : f = fun _ => f x := funext fun y => hd y x (by simp [he])
  rw [hf,Prob.avg_const,Prob.avg_const]

lemma smoothed [Nonempty V] (hs : S.card ≤ 2)
    {f : (I → V) → ℝ} (hd : Depends S f) (hm : Mask f) :
    Z.Qtilde.avg f ≤ Z.Q.avg f + 4*A.γ := by
  let extend (z : ↥S → V) := fun i => if h : i ∈ S then z ⟨i,h⟩ else Classical.arbitrary V
  let g := fun z => f (extend z)
  have hg (P : Prob (I → V)) : (P.res S).avg g = P.avg f := by
    rw [Prob.res, Prob.avg_map]
    exact congrArg P.avg (funext fun x => hd _ _ (by intro i hi; simp [extend,hi]))
  apply le_trans _ (add_le_add_right (Z.smooth_tv S hs) _)
  rw [← hg,← hg Z.Q,tv,Prob.avg,Prob.avg,← sum_add_distrib]
  apply sum_le_sum
  intro z _
  rw [← sub_le_iff_le_add',← sub_mul]
  rw [abs_sub_comm]
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) (hm (extend z)).1).trans
    (mul_le_of_le_one_right (abs_nonneg _) (hm (extend z)).2)

lemma local_test [Nonempty V] (D : ℝ) (hs : S.card ≤ 3) (ha : A.allowed S)
    {f : (I → V) → ℝ} (hd : Depends S f) (hm : Mask f) :
    masked Z.ν Z.K (Z.F D) (trim S A.edges) (trim S A.faces) f ≤ Z.Q.avg f + 4*A.γ := by
  have hE : trim S A.edges = pairs S := trim_allowed ha _
  have hT : trim S A.faces = triples S := trim_allowed ha _
  rw [hE,hT]
  rcases hs.eq_or_lt with h|h
  · have he : S ∈ A.faces :=
      mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,h⟩,ha⟩
    have ht : triples S = {S} := by rw [triples,← h,powersetCard_self]
    rw [ht]
    simp only [masked,density,mulF,prod_singleton]
    exact (Z.face_dom D S he f hd (fun x => (hm x).1)).trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) Z.good.refresh_rate.1.le))
  have ht : triples S = ∅ := powersetCard_eq_empty.mpr h
  rw [ht]
  apply le_trans _ (smoothed (Z:=Z) (by omega : S.card ≤ 2) hd hm)
  by_cases h₂ : S.card = 2
  · have he : S ∈ A.edges :=
      mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,h₂⟩,ha⟩
    have hp : pairs S = {S} := by rw [pairs,← h₂,powersetCard_self]
    rw [hp]
    simp only [masked,density,mulF,prod_singleton,prod_empty,mul_one]
    exact (Z.K_avg S he f hd).le
  have hp : pairs S = ∅ := powersetCard_eq_empty.mpr (by omega)
  rw [hp]
  simp only [masked,density,mulF,prod_empty,one_mul]
  exact (zero_one (by omega : S.card ≤ 1) hd).le

lemma refresh_le (hp : Scale p) : refresh p ≤ ρ p := by
  have hs : eta p ≤ ρ p := (Real.exp_le_exp.mpr
    (neg_le_neg (sc_mono hp.pos (by decide : 20 ≤ 740)))).trans (exp_small p)
  exact (pow_le_of_le_one (Real.exp_pos _).le (hs.trans (ρ_le_one p)) (by decide : 3 ≠ 0)).trans hs

end SmallProjection

theorem projection_at : ∀ᶠ p : ℕ in atTop, ProductEstimate p → ProjectionAt p := by
  filter_upwards [scale_ok,eventually_ge_atTop 1000] with p hp ht
  intro hP I V _ _ _ _ A Z k _ hk h hz
  have hF := opt_family h hz (Promotion.face_small ht hk)
  refine ⟨hF.close hp hP,?_⟩
  intro S f hs ha hd hm
  have h0 := hF.project hp hP hd hm
  apply h0.trans
  apply (add_le_add_left (SmallProjection.local_test (Z:=Z) (energy p k) hs ha hd hm) _).trans
  rw [h.ref]
  have hc := SmallProjection.refresh_le hp
  rw [div_eq_mul_inv]
  change _ ≤ Z.Q.avg f + 10*ρ p
  linarith only [hc, ρ_pos p]

end R3.Pressure

end

/-!
Cutting the incident weights down to a transferable cost. We use the
unrefined cost at a single level of the Ramsey argument.
-/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Certification
open Params Promotion

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
  {p k : ℕ} {A : OptProblem I V} {Z : OptResult A}

theorem scaled (hp : 10000 ≤ p) (h : Pressure.Post p k Z) : OptScaled p k Z := by
  have hv : 100 ≤ vbase p :=
    le_trans (by norm_num : (100:ℝ) ≤ 1000) (base_large (by omega : 1000 ≤ p) (by decide))
  have ht := alpha_order (by omega : 1 ≤ p) hv k
  exact ⟨h.sz,h.be,h.gap,h.eta,h.ref,h.penalty.le,
    fun i => ht.1.trans (h.rates i).1,fun i => (h.rates i).2.trans ht.2.2.2.2.1,
    h.old,h.arm,h.cost⟩

theorem score_pos (p k : ℕ) : 1 ≤ score p k :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (sc_one ..)) (d_one p k)

theorem score_step (hp : 10000 ≤ p) (k : ℕ) : score p k ≤ dCost p (k+1) := by
  rw [score,d_step,mul_comm]
  exact mul_le_mul_of_nonneg_left (sc_pow_le (by omega) (by decide) (by omega)) (d_pos ..).le

theorem score_cap (hp : 10000 ≤ p) (hk : k ≤ p) :
    score p k ≤ gap p * oldCap p := by
  have h1 : 1 ≤ p := by omega
  have he : score p k ≤ sc p 8 := local_upper h1 hk (by omega : 20+1 ≤ p)
  rw [gap,oldCap,inv_mul_eq_div,le_div_iff₀ (sc_pos _ _)]
  calc
    _ ≤ sc p 260 * sc p 260 :=
      mul_le_mul_of_nonneg_right (he.trans (sc_mono h1 (by decide))) (sc_pos _ _).le
    _ = sc p 260 ^ 2 := (sq _).symm
    _ ≤ _ := sc_pow_le h1 (by decide) (by omega)

theorem tol_large (hp : 10000 ≤ p) :
    4 * (sc p 90)⁻¹ ≤ weightTol p := by
  have h1 : 1 ≤ p := by omega
  have ht : 10000 ≤ sc p 3 := large_t hp
  have hu := sc_pos p 3
  rw [weightTol,t_cast,← div_eq_mul_inv,div_le_div_iff₀ (sc_pos ..) (by positivity), one_mul]
  calc
    _ ≤ sc p 3 * (sc p 3 * sc p 3)^5 := by gcongr <;> linarith
    _ = sc p 3 ^ 11 := by ring
    _ ≤ _ := sc_pow_le h1 (by decide) (by omega)

theorem loss_small (hp : 10000 ≤ p) : weightLoss p ≤ 1/2 := by
  have h1 : 1 ≤ p := by omega
  have hv := v_pos p
  have hb := sc_pos p 80
  have hm : 4 ≤ vbase p := (by norm_num : (4:ℝ) ≤ 1000).trans
    (base_large (by omega : 1000 ≤ p) (by decide))
  have hc : sc p 80 ≤ vbase p := sc_mono h1 (by decide)
  have he : 4 * sc p 80 ≤ vbase p ^ 10 := by
    calc
      _ ≤ vbase p * vbase p := mul_le_mul hm hc hb.le hv.le
      _ = vbase p^2 := (sq _).symm
      _ ≤ _ := pow_le_pow_right₀ (v_one _) (by decide)
  rw [weightLoss,alphaZero,beta]
  field_simp
  linarith only [he]

theorem deficit_bd (h : Pressure.Post p k Z) (budget : OptBudget p k Z) (i : I) :
    0 ≤ A.deficit i ∧ A.deficit i ≤ weightLoss p := by
  have hb : 0 < beta p := inv_pos.mpr (sc_pos _ _)
  have hi := (Z.good.small i).1
  have he := Z.good.eta.1
  rw [OptProblem.deficit,h.be,weightLoss]
  exact ⟨by positivity,div_le_div_of_nonneg_right
    (by linarith only [(h.rates i).2,budget.eta_small i]) hb.le⟩

private theorem scaled_loss {R : ℝ} (hp : 10000 ≤ p)
    (h : Pressure.Post p k Z) (budget : OptBudget p k Z) (i : I)
    (hR : 0 ≤ R) (hs : A.α i * R ≤ 1 / vbase p ^ 2) :
    A.deficit i * R ≤ (sc p 90)⁻¹ := by
  have h1 : 1 ≤ p := by omega
  have hb := sc_pos p 80
  have hv := v_pos p
  have hs' : (A.α i + A.η) * R ≤ 2 / vbase p ^ 2 := by
    rw [show 2 / vbase p ^ 2 = 2 * (1 / vbase p ^ 2) by ring]
    linarith only [mul_le_mul_of_nonneg_right (budget.eta_small i) hR,hs]
  rw [OptProblem.deficit,h.be,beta,div_inv_eq_mul,mul_right_comm]
  apply (mul_le_mul_of_nonneg_right hs' hb.le).trans
  have h90 := sc_pos p 90
  have hm : 2 * sc p 80 ≤ sc p 90 := by
    calc
      _ ≤ sc p 80 * sc p 80 := mul_le_mul_of_nonneg_right (sc_two h1 _) hb.le
      _ = sc p 80 ^ 2 := (sq _).symm
      _ ≤ _ := sc_pow_le h1 (by decide) (by omega)
  have hu : sc p 90 ≤ vbase p := sc_mono h1 (by decide)
  rw [div_mul_eq_mul_div,← one_div,div_le_div_iff₀ (by positivity) h90,one_mul,sq]
  exact mul_le_mul (hm.trans hu) hu h90.le hv.le

private theorem exp_allowance {d u : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1/2) (hu : u ≤ d) :
    (1+d)*Real.exp u ≤ 1+4*d := by
  apply (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hu).trans
    (Real.exp_bound_div_one_sub_of_interval hd (by linarith))) (by positivity : 0 ≤ 1+d)).trans
  rw [← mul_div_assoc,div_le_iff₀ (by linarith)]
  nlinarith

theorem post_weight (hp : 10000 ≤ p) (h : Pressure.Post p k Z)
    (budget : OptBudget p k Z) (i : I) {R : ℝ}
    (hr : 0 ≤ R) (hs : A.α i * R ≤ 1 / vbase p ^ 2) :
    (1 + optPrec p A) * Real.exp (A.deficit i * R) ≤ 1 + weightTol p := by
  have ho : A.ω ≠ 0 := by
    rw [h.penalty,omegaPrice]
    exact (inv_pos.mpr (sc_pos _ _)).ne'
  rw [optPrec, ite_eq_right ho]
  have hh : (sc p 90)⁻¹ ≤ 1/2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (sc_two (by omega) _)
  exact (exp_allowance (inv_pos.mpr (sc_pos ..)).le hh (scaled_loss hp h budget i hr hs)).trans
    (add_le_add_right (tol_large hp) _)

def clip (p k : ℕ) (w : ℝ) : ℝ :=
  if gap p * Real.log w ≤ score p k then w else 0

theorem clip_bd {w : ℝ} (hw : 0 ≤ w) : 0 ≤ clip p k w ∧ clip p k w ≤ w := by
  unfold clip
  split <;> simp [hw]

theorem clip_score {w : ℝ} (h : 0 < clip p k w) : gap p * Real.log (clip p k w) ≤ score p k := by
  unfold clip at *
  by_cases he : gap p * Real.log w ≤ score p k
  · rw [ite_eq_left he]; exact he
  simp [he] at h

theorem clip_cap (hp : 10000 ≤ p) (hk : k ≤ p) {w : ℝ} (hw : 0 ≤ w) :
    clip p k w ≤ Real.exp (oldCap p) := by
  rcases (clip_bd (p:=p) (k:=k) hw).1.eq_or_lt with h|h
  · rw [← h]; exact (Real.exp_pos _).le
  rw [← Real.log_le_iff_le_exp h]
  exact (mul_le_mul_iff_right₀ (show 0 < gap p from inv_pos.mpr (sc_pos _ _))).mp
    ((clip_score h).trans (score_cap hp hk))


private theorem clipped_of_power
    {ν : I → Prob V} {K : Fac I V} {d : I → ℝ} {i j : I} {c : ℝ}
    (hp : 10000 ≤ p) (hk : k ≤ p) (hij : i ≠ j)
    (hd : Depends {i,j} (K {i,j})) (hn : ∀ x, 0 ≤ K {i,j} x)
    (hu : c ≤ 1 + weightTol p)
    (hl : ∀ l, d l ≤ weightLoss p)
    (hr : RectPower ν K {i,j} d c) :
    Weight p (dCost p (k+1)) (ν i) (ν j) (fun v w => clip p k (pairAt K i j v w)) := by
  have nn (v w) : 0 ≤ pairAt K i j v w := hn _
  refine ⟨fun v w => (clip_bd (nn v w)).1,fun v w => clip_cap hp hk (nn v w),
    fun v w h => (clip_score h).trans (score_step hp k),?_⟩
  intro S T
  have cmp (l : I) (U : V → Prop) :
      (ν l).mass U ^ (1-d l) ≤ (ν l).mass U ^ (1-weightLoss p) :=
    Real.rpow_le_rpow_of_exponent_ge' ((ν l).mass_nonneg _) ((ν l).mass_le_one _)
      (by linarith [loss_small hp]) (by linarith [hl l])
  rw [← Opt.pair_avg ν hij (fun v w => if S v ∧ T w then clip p k (pairAt K i j v w) else 0)]
  apply le_trans _ ((hr i j hij rfl S T).trans ?_)
  · refine (Prob.pi ν).avg_mono ?_
    intro x
    rw [pairAt_eq hij hd]
    split
    · exact (clip_bd (hn x)).2
    exact le_rfl
  have h1 := Real.rpow_nonneg ((ν i).mass_nonneg S) (1-d i)
  have h2 := Real.rpow_nonneg ((ν j).mass_nonneg T) (1-d j)
  have h3 := Real.rpow_nonneg ((ν i).mass_nonneg S) (1-weightLoss p)
  have hl' : 0 ≤ 1+weightTol p := by unfold weightTol; positivity
  exact mul_le_mul (mul_le_mul hu (cmp i S) h1 hl') (cmp j T) h2 (mul_nonneg hl' h3)

theorem cut_weight (hp : 10000 ≤ p) (hk : k ≤ p)
    (h : Pressure.Post p k Z) (budget : OptBudget p k Z) (test : OptEstimates p k Z)
    {i j : I} (hij : i ≠ j) (he : ({i,j} : Finset I) ∈ A.edges)
    {ξ : Prob V} {R : ℝ} (hr : 0 ≤ R) (hs : A.α i * R ≤ 1 / vbase p ^ 2)
    (hξ : ξ.dom R (Z.ν i)) :
    Weight p (dCost p (k+1)) ξ (Z.ν j) (fun v w => clip p k (pairAt Z.K i j v w)) := by
  let ν' := Function.update Z.ν i ξ
  let u := fun l : I => if l = i then R else 0
  have hν (l) (_ : l ∈ ({i,j} : Finset I)) : (ν' l).dom (u l) (Z.ν l) := by
    by_cases hl : l = i
    · subst l; simpa [ν',u] using hξ
    simpa [ν',u,hl] using (dom_self (Z.ν l) (le_refl 0))
  have hd (l) (_ : l ∈ ({i,j} : Finset I)) :
      0 ≤ A.deficit l ∧ A.deficit l ≤ 1/2 :=
    ⟨(deficit_bd h budget l).1, (deficit_bd h budget l).2.trans (loss_small hp)⟩
  have hdep := (test.bounded _ he).1
  have h' := power_shift (show ({i,j} : Finset I).card = 2 by simp [hij]) hdep
    (show 0 ≤ 1 + optPrec p A by linarith [budget.prec_small.1]) hd hν
    (test.kernelPower _ he)
  rw [sum_pair hij] at h'
  simp only [u,ite_eq_left (rfl : i = i),ite_eq_right (Ne.symm hij),mul_zero,add_zero] at h'
  have hw := clipped_of_power hp hk hij hdep (fun z => ((test.bounded _ he).2 z).1)
    (post_weight hp h budget i hr hs) (fun l => (deficit_bd h budget l).2) h'
  simpa only [ν',Function.update_self,Function.update_of_ne hij.symm] using hw

theorem cut_old (hp : 10000 ≤ p) (hk : k ≤ p)
    (h : Pressure.Post p k Z) (budget : OptBudget p k Z) (test : OptEstimates p k Z)
    {i j : I} (hij : i ≠ j) (he : ({i,j} : Finset I) ∈ A.edges) :
    Weight p (dCost p (k+1)) (Z.ν i) (Z.ν j)
      (fun v w => clip p k (pairAt Z.K i j v w)) :=
  cut_weight hp hk h budget test hij he (le_refl 0)
    (by rw [mul_zero]; positivity) (dom_self _ (le_refl 0))

end R3.Certification

end

/-!
One-pair tails on the raw and refreshed laws. The old pairs share one
logarithmic budget. On a mixed pair the optimizer's input bound suffices.
-/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Certification
open Params Promotion

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
  {p k : ℕ} {A : OptProblem I V} {Z : OptResult A}

private theorem big_score (hp : 10000 ≤ p) (k : ℕ) :
    energy p k + 1 ≤ score p k * tiny p := by
  have h1 : 1 ≤ p := by omega
  have h2 := sc_two h1 4
  have h3 := sc_pos p 3
  have h4 := sc_pos p 4
  have hd := d_pos p k
  have hE : 1 ≤ energy p k := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (sc_one ..)) (d_one ..)
  rw [tiny,t_cast,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  calc
    _ ≤ (2 * energy p k) * sc p 4 := by
      apply mul_le_mul (by linarith only [hE])
        (sc_pow_le h1 (by decide) (by omega)) (by positivity) (by linarith)
    _ ≤ (sc p 4)*energy p k*sc p 4 := by gcongr
    _ = sc p 4 ^ 12 * dCost p k := by unfold energy; ring
    _ ≤ score p k := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (sc_one ..) (by decide)) hd.le

private theorem mixed_score (hp : 10000 ≤ p) (k : ℕ) :
    gap p * (mixedCap p + sc p 165) ≤ score p k := by
  have h1 : 1 ≤ p := by omega
  rw [gap,mixedCap,inv_mul_eq_div]
  apply le_trans _ (score_pos p k)
  rw [div_le_iff₀ (sc_pos ..),one_mul]
  calc
    _ ≤ sc p 240 ^ 2 := by
      nlinarith only [sc_two h1 240,sc_mono (p:=p) h1 (show 165 ≤ 240 by decide)]
    _ ≤ _ := sc_pow_le h1 (by decide) (by omega)

private theorem raw_old (hp : 10000 ≤ p) (h : Pressure.Post p k Z)
    (budget : OptBudget p k Z) (test : OptEstimates p k Z)
    {e : Finset I} (he : e ∈ pairs A.old) :
    Z.Q.mass (fun x => ¬ gap p * Real.log (Z.K e x) ≤ score p k) ≤ tiny p := by
  have hg : 0 ≤ gap p := (inv_pos.mpr (sc_pos _ _)).le
  have hag : 0 ≤ A.g := h.gap.symm ▸ hg
  have hlow := test.lowerold
  rw [← Z.Q.avg_sum (pairs A.old) (fun f x => max 0 (Real.log (Z.K f x)))] at hlow
  have ht : 2 * (A.t:ℝ)^2 * A.g + optPrec p A ≤ 1 := by
    apply le_trans _ budget.old_floor
    rw [h.sz]
    gcongr
    linarith
  have h0 := score_pos p k
  apply le_of_mul_le_mul_left _ (show 0 < score p k by linarith)
  apply le_trans _ (big_score hp k)
  apply le_trans _ (show A.g * Z.Q.avg (fun x =>
    ∑ f ∈ pairs A.old, max 0 (Real.log (Z.K f x))) ≤ energy p k + 1 from
    by linarith only [hlow,Z.R_nonneg,h.cost,ht])
  rw [Prob.mass,h.gap,← Prob.avg_const_mul,← Prob.avg_const_mul]
  apply Z.Q.avg_mono
  intro x
  have hl : max 0 (Real.log (Z.K e x)) ≤ ∑ f ∈ pairs A.old, max 0 (Real.log (Z.K f x)) :=
    single_le_sum (f := fun f => max 0 (Real.log (Z.K f x))) (fun _ _ => le_max_left _ _) he
  apply le_trans _ (mul_le_mul_of_nonneg_left hl hg)
  split
  · rename_i h'
    rw [mul_one]
    exact (le_of_not_ge h').trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hg)
  rw [mul_zero]
  exact mul_nonneg hg (le_max_left _ _)

private theorem raw_mixed (hp : 10000 ≤ p) (h : Pressure.Post p k Z)
    (test : OptEstimates p k Z) {i j : I} (hi : i ∈ A.old) (hj : j ∈ A.future) :
    Z.Q.mass (fun x => ¬ gap p * Real.log (Z.K {i,j} x) ≤ score p k) ≤ tiny p := by
  have h1 : 1 ≤ p := by omega
  apply le_trans _ (test.inputcaps.trans ?_)
  · apply Z.Q.mass_mono
    intro x hx hx'
    exact hx ((mul_le_mul_of_nonneg_left
      (((hx'.2 i hi j hj).1).trans (add_le_add_left (h.arm i hi j hj) _))
      (show 0 ≤ gap p from inv_nonneg.mpr (sc_pos ..).le)).trans (mixed_score hp k))
  rw [inv_pow]
  exact le_trans (inv_anti₀ (sc_pos ..) ((sc_mono h1 (show 20 ≤ 164 by decide)).trans
    (le_self_pow₀ (sc_one ..) (by decide)))) (tiny_s20 (by omega))

private theorem raw_tail (hp : 10000 ≤ p) (h : Pressure.Post p k Z)
    (budget : OptBudget p k Z) (test : OptEstimates p k Z)
    {e : Finset I} (he : e ∈ A.edges) :
    Z.Q.mass (fun x => ¬ gap p * Real.log (Z.K e x) ≤ score p k) ≤ tiny p := by
  obtain ⟨hcard,hallowed⟩ := mem_filter.mp he
  have hc := (mem_powersetCard.mp hcard).2
  by_cases ho : e ⊆ A.old
  · exact raw_old hp h budget test (mem_powersetCard.mpr ⟨ho,hc⟩)
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp hc
  have hold (l : I) (hl : l ∉ A.future) : l ∈ A.old := mem_sdiff.mpr ⟨mem_univ _,hl⟩
  by_cases hi : i ∈ A.future
  · have hj : j ∉ A.future := fun hj => hij (card_le_one.mp hallowed i
      (mem_inter.mpr ⟨mem_insert_self ..,hi⟩) j (mem_inter.mpr ⟨by simp,hj⟩))
    rw [pair_comm]
    exact raw_mixed hp h test (hold j hj) hi
  by_cases hj : j ∈ A.future
  · exact raw_mixed hp h test (hold i hi) hj
  exact (ho (insert_subset_iff.mpr ⟨hold i hi,singleton_subset_iff.mpr (hold j hj)⟩)).elim

theorem refresh_tiny (hp : 10000 ≤ p) : refresh p ≤ tiny p := by
  have he : eta p ≤ tiny p := by
    apply le_trans _ (exp_tiny (by omega))
    rw [eta,priceA,t_cast]
    exact Real.exp_le_exp.mpr (neg_le_neg (sc_pow_le (by omega) (by decide) (by omega)))
  exact le_trans (pow_le_of_le_one (Real.exp_pos _).le
    (he.trans ((tiny_half (by omega)).trans (by norm_num))) (by decide)) he

variable [Nonempty V]

theorem mass_tv {P Q : Prob (I → V)} {e : Finset I} {D : (I → V) → Prop}
    (hd : Depends e D) : Q.mass D ≤ P.mass D + tv P Q e := by
  let D' := fun z : (↥e → V) => D (fun i => if h : i ∈ e then z ⟨i,h⟩ else Classical.arbitrary V)
  have he (R : Prob (I → V)) : (R.res e).mass D' = R.mass D := by
    rw [Prob.res,Prob.mass,Prob.avg_map]
    refine congrArg R.avg ?_
    funext x
    unfold D'
    rw [hd _ x (by intro i hi; simp [hi])]
  rw [← he Q,← he P,tv,Prob.mass,Prob.mass,Prob.avg,Prob.avg,← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  split
  · simp only [mul_one]
    linarith only [neg_le_abs ((P.res e).w z - (Q.res e).w z)]
  simp only [mul_zero,zero_add]
  exact abs_nonneg _

theorem cut_tail (hp : 10000 ≤ p) (h : Pressure.Post p k Z)
    (budget : OptBudget p k Z) (test : OptEstimates p k Z)
    {e : Finset I} (he : e ∈ A.edges) :
    Z.Qtilde.mass (fun x => ¬ gap p * Real.log (Z.K e x) ≤ score p k) ≤ 5 * tiny p := by
  have hD : Depends e (fun x => ¬ gap p * Real.log (Z.K e x) ≤ score p k) := by
    intro x y hxy
    dsimp only
    rw [(test.bounded e he).1 x y hxy]
  have hγ := Z.smooth_tv e (mem_powersetCard.mp (mem_filter.mp he).1).2.le
  rw [h.ref] at hγ
  apply (mass_tv hD).trans
  linarith only [hγ,refresh_tiny hp,raw_tail hp h budget test he]

end R3.Certification

end

/-!
Projection onto an edge and onto the leaf. The edge estimate pays
for cutting the kernel. The leaf estimate controls the upper tail of
the resulting conditional mass, giving a lower bound off a small set.
-/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Certification
open Params Promotion PacketAttach

variable {I V : Type} [DecidableEq I] {p k : ℕ}

def body (K F : Fac I V) (S : Finset I) (z : I → V) : ℝ :=
  mulF K (pairs S) z * mulF F (triples S) z

def clean (p k : ℕ) (K : Fac I V) (S : Finset I) (z : I → V) : Prop :=
  ∀ e ∈ pairs S, gap p * Real.log (K e z) ≤ score p k

def kept (p k : ℕ) (K F : Fac I V) (S : Finset I) (z : I → V) : ℝ :=
  if clean p k K S z then body K F S z else 0

omit [DecidableEq I] in
private theorem too_small {S : Finset I} {n : ℕ} (hS : S.card < n) :
    powersetCard n S = ∅ := by
  refine eq_empty_of_forall_notMem fun e he => ?_
  obtain ⟨h,h'⟩ := mem_powersetCard.mp he
  exact hS.not_ge (h' ▸ card_le_card h)

omit [DecidableEq I] in
private theorem body_two (K F : Fac I V) {e : Finset I} (hc : e.card = 2) (z : I → V) :
    body K F e z = K e z := by
  have he : pairs e = {e} := by
    ext f
    rw [mem_singleton,pairs,mem_powersetCard]
    exact ⟨fun h => eq_of_subset_of_card_le h.1 (h.2.symm ▸ hc.le),by rintro rfl; exact ⟨Subset.rfl,hc⟩⟩
  simp only [body,he,triples,too_small (show e.card < 3 by omega),mulF,prod_empty,mul_one,
    prod_singleton]

omit [DecidableEq I] in
private theorem body_one (K F : Fac I V) (i : I) (z : I → V) :
    body K F {i} z = 1 := by
  simp only [body,pairs,triples,too_small (show ({i} : Finset I).card < 3 by simp),
    too_small (show ({i} : Finset I).card < 2 by simp),mulF,prod_empty,mul_one]

variable [Fintype I] [Fintype V] {A : OptProblem I V} {Z : OptResult A}

theorem size (h : Pressure.Post p k Z) : Fintype.card I ≤ t p := by
  rw [← h.sz]
  exact le_trans (Nat.le_succ _) Z.good.size

theorem size_set (hp : 10000 ≤ p) (h : Pressure.Post p k Z) (S : Finset I) :
    (S.card:ℝ) ≤ sc p 4 := by
  apply le_trans _ (sc_mono (by omega : 1 ≤ p) (show 3 ≤ 4 by decide))
  rw [← t_cast]
  exact_mod_cast (card_le_univ S).trans (size h)

theorem allowed_mono {S D : Finset I} (h : A.allowed S) (hD : D ⊆ S) : A.allowed D :=
  (card_le_card (inter_subset_inter hD (Subset.refl _))).trans h

theorem allowed_edges {S : Finset I} (h : A.allowed S) : pairs S ⊆ A.edges := by
  intro e he
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp he
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hc⟩,allowed_mono h hs⟩

theorem allowed_faces {S : Finset I} (h : A.allowed S) : triples S ⊆ A.faces := by
  intro e he
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp he
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hc⟩,allowed_mono h hs⟩

variable [Nonempty V]

theorem body_id (test : OptEstimates p k Z) {S : Finset I} (h : A.allowed S) :
    view id S A.edges A.faces Z.K (Z.F (energy p k)) =
    body Z.K (Z.F (energy p k)) S := by
  have he : A.edges.filter (· ⊆ S) = pairs S := by
    ext e
    rw [mem_filter]
    exact ⟨fun H => mem_powersetCard.mpr ⟨H.2,(mem_powersetCard.mp (mem_filter.mp H.1).1).2⟩,
      fun H => ⟨allowed_edges h H,(mem_powersetCard.mp H).1⟩⟩
  have hf : A.faces.filter (· ⊆ S) = triples S := by
    ext f
    rw [mem_filter]
    exact ⟨fun H => mem_powersetCard.mpr ⟨H.2,(mem_powersetCard.mp (mem_filter.mp H.1).1).2⟩,
      fun H => ⟨allowed_faces h H,(mem_powersetCard.mp H).1⟩⟩
  funext z
  rw [view_id S (fun e H => (test.bounded e H).1) (fun e H => (test.boundedF e H).1),he,hf]
  rfl

theorem body_nonneg (test : OptEstimates p k Z) {S : Finset I} (h : A.allowed S)
    (z : I → V) : 0 ≤ body Z.K (Z.F (energy p k)) S z := by
  rw [← body_id test h]
  exact view_nn _ _ test.bounded test.boundedF z

theorem body_mass (hp : 10000 ≤ p) (hk : k ≤ p) (h : Pressure.Post p k Z)
    (test : OptEstimates p k Z) (prod : ProductEstimate p) {S : Finset I} (hs : A.allowed S) :
    |(Prob.pi Z.ν).avg (body Z.K (Z.F (energy p k)) S) - 1| ≤ tiny p := by
  have hM := (of_tests test test.tests (by omega) hk).mass prod id S (size_set hp h S)
  rw [body_id test hs] at hM
  exact hM.trans (tiny_s20 (by omega))

theorem body_drop (hp : 10000 ≤ p) (hk : k ≤ p) (h : Pressure.Post p k Z)
    (test : OptEstimates p k Z) {S D : Finset I} (hs : A.allowed S) (hd : D ⊆ S)
    {M : (I → V) → ℝ} (hm : Mask M) (hdep : Depends D M) :
    (Prob.pi Z.ν).avg (fun z => body Z.K (Z.F (energy p k)) S z * M z) ≤
    (1+tiny p)*(Prob.pi Z.ν).avg (fun z => body Z.K (Z.F (energy p k)) D z * M z) + tiny p := by
  have hM := (of_tests test test.tests (by omega) hk).drop (drop_ready (by omega)) id S D
    (size_set hp h S) hd M hm hdep
  rw [body_id test hs,body_id test (allowed_mono hs hd)] at hM
  exact hM.trans (add_le_add le_rfl (err_tiny (by omega)))

def flag {α : Type} (D : α → Prop) (z : α) : ℝ := if D z then 1 else 0

private def bad (p k : ℕ) (K : Fac I V) (e : Finset I) (z : I → V) : ℝ :=
  flag (fun x => ¬gap p * Real.log (K e x) ≤ score p k) z

private theorem tiny_mult (p : ℕ) : 0 ≤ 11*tiny p :=
  mul_nonneg (by norm_num : (0:ℝ) ≤ 11) (Promotion.tiny_pos p).le

private theorem basic_step {x t : ℝ} (ht : 0 < t) (hu : t ≤ 1/2) (h : x ≤ 5*t) :
    (1+t)*x+t ≤ 11*t := by
  have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1+t)
  nlinarith only [ht,h',hu]

private theorem tiny_step (hp : 10000 ≤ p) {x : ℝ} (h : x ≤ 5*tiny p) :
    (1+tiny p)*x + tiny p ≤ 11*tiny p :=
  basic_step (Promotion.tiny_pos p) (Promotion.tiny_half (by omega)) h

private theorem lost_one (hp : 10000 ≤ p) (hk : k ≤ p) (h : Pressure.Post p k Z)
    (budget : OptBudget p k Z) (test : OptEstimates p k Z) {S : Finset I} (hs : A.allowed S)
    {e : Finset I} (he : e ∈ pairs S) :
    (Prob.pi Z.ν).avg (fun z => body Z.K (Z.F (energy p k)) S z * bad p k Z.K e z) ≤
      11*tiny p := by
  have hd : Depends e (bad p k Z.K e) := by
    intro z w H
    exact congrArg (fun a => flag (fun _ : Unit => ¬gap p * Real.log a ≤ score p k) ())
      ((test.bounded _ (allowed_edges hs he)).1 z w H)
  have hm : Mask (bad p k Z.K e) := by intro z; unfold bad flag; split <;> norm_num
  obtain ⟨hsub,hc⟩ := mem_powersetCard.mp he
  apply (body_drop hp hk h test hs hsub hm hd).trans
  simp only [body_two _ _ hc]
  rw [Z.K_avg _ (allowed_edges hs he) _ hd]
  have he' : Z.Qtilde.avg (bad p k Z.K e) ≤ 5*tiny p :=
    cut_tail hp h budget test (allowed_edges hs he)
  exact tiny_step hp he'

theorem kept_mass (hp : 10000 ≤ p) (hk : k ≤ p) (h : Pressure.Post p k Z)
    (budget : OptBudget p k Z) (test : OptEstimates p k Z) (prod : ProductEstimate p)
    {S : Finset I} (hs : A.allowed S) :
    1-(1+11*(t p:ℝ)^2)*tiny p ≤ (Prob.pi Z.ν).avg (kept p k Z.K (Z.F (energy p k)) S) := by
  let B := body Z.K (Z.F (energy p k)) S
  let L := fun e z => B z * bad p k Z.K e z
  have hn (z) : 0 ≤ B z := body_nonneg test hs z
  have hl (z) (e) (_ : e ∈ pairs S) : 0 ≤ L e z :=
    mul_nonneg (hn z) (by unfold bad flag; split <;> norm_num)
  have point (z) : B z - ∑ e ∈ pairs S, L e z ≤ kept p k Z.K (Z.F (energy p k)) S z := by
    unfold kept
    split
    · exact sub_le_self _ (sum_nonneg (hl z))
    rename_i h'
    unfold clean at h'
    push Not at h'
    obtain ⟨e,he,he'⟩ := h'
    have hu : L e z = B z := by simp only [L,bad,flag,ite_eq_left he'.not_ge,mul_one]
    exact sub_nonpos.mpr (hu.symm.le.trans (single_le_sum (hl z) he))
  apply le_trans _ ((Prob.pi Z.ν).avg_mono point)
  rw [Prob.avg_sub,Prob.avg_sum _ _ L]
  have hl' : ∑ e ∈ pairs S, (Prob.pi Z.ν).avg (L e) ≤ (t p:ℝ)^2 * (11*tiny p) := by
    apply (sum_le_sum (s:=pairs S) (g:=fun _ => 11*tiny p)
      (fun e he => lost_one hp hk h budget test hs he)).trans
    rw [sum_const,nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (tiny_mult p)
    rw [pairs,card_powersetCard]
    exact_mod_cast (Nat.choose_le_pow _ 2).trans
      (Nat.pow_le_pow_left ((card_le_univ S).trans (size h)) 2)
  have hb : -tiny p ≤ (Prob.pi Z.ν).avg B - 1 :=
    (abs_le.mp (body_mass hp hk h test prod hs)).1
  linarith only [hl',hb]

omit [Nonempty V] in
private theorem resample (ξ : I → Prob V) (j : I) (f : (I → V) → ℝ) :
    (Prob.pi ξ).avg f = (ξ j).avg (fun u =>
        (Prob.pi ξ).avg (fun x => f (Function.update x j u))) := by
  rw [← Prob.avg_pi_splice ξ (univ.erase j) f,Prob.avg_comm (ξ j)]
  apply congrArg (Prob.pi ξ).avg
  funext x
  have h (y : I → V) : splice (univ.erase j) x y = Function.update x j (y j) := by
    funext i
    by_cases he : i = j <;> simp [he,splice]
  simp only [h]
  exact Prob.avg_pi_apply ξ j (fun u => f (Function.update x j u))

private theorem scale_screen {x : ℝ} (hx : 1000 ≤ x) :
    (3+11*x^2)*(x^60)⁻¹ ≤ ((1000*x)^8)⁻¹ * (1000*x)⁻¹^6 := by
  have hx' : 0 < x := by linarith
  rw [inv_pow,← mul_inv,← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity)
    (by positivity),one_mul]
  have h : 3+11*x^2 ≤ x^3 := by
    have h2 : 1 ≤ x^2 := one_le_pow₀ (by linarith)
    linarith only [h2,mul_le_mul_of_nonneg_right hx (sq_nonneg x)]
  calc
    _ ≤ x^3 * ((x*x)^8*(x*x)^6) := by gcongr
    _ = x^31 := by ring
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)

theorem tiny_small (hp : 10000 ≤ p) : tiny p ≤ small p := by
  have hx := t_high (by omega : 1000 ≤ p)
  have hx' : 0 < (t p:ℝ) := by linarith
  rw [tiny,small,inv_le_inv₀ (by positivity) (by positivity)]
  calc
    _ ≤ ((t p:ℝ)*t p)^8 := by gcongr
    _ = (t p:ℝ)^16 := by ring
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)

omit [Nonempty V] in
private theorem conditional {x t b d : ℝ} (ht : 0 ≤ t) (hb : 0 < b)
    (hd : (3+11*x^2)*t ≤ b*d) {D : V → ℝ} (P : Prob V)
    (hl : 1-(1+11*x^2)*t ≤ P.avg D)
    (hu : ∀ S : V → Prop, P.avg (fun v => D v * flag S v) ≤ (1+t)*P.mass S + t) :
    P.mass (fun v => ¬ 1-b ≤ D v) ≤ d := by
  let S := fun v => 1-b ≤ D v
  let T := fun v => ¬ S v
  have hpoint (v : V) : D v ≤ D v * flag S v + (1-b)*flag T v := by
    by_cases hv : S v
    · simp [flag,T,hv]
    simp only [flag,T,ite_eq_right hv,ite_eq_left hv,mul_one,mul_zero,zero_add]
    exact le_of_not_ge hv
  have ha := P.avg_mono hpoint
  rw [Prob.avg_add,Prob.avg_const_mul] at ha
  have he : P.mass S + P.mass T = 1 := by
    rw [Prob.mass,Prob.mass,← Prob.avg_add]
    apply Eq.trans _ P.avg_one
    refine congrArg P.avg (funext fun v => ?_)
    by_cases hv : S v <;> simp [T,hv]
  change P.avg D ≤ P.avg (fun v => D v * flag S v) + (1-b)*P.mass T at ha
  change P.mass T ≤ d
  apply le_of_mul_le_mul_left _ hb
  linarith only [he,ha,hu S,hl,hd,mul_le_mul_of_nonneg_left (P.mass_le_one S) ht]

theorem projected_screen (hp : 10000 ≤ p) (hk : k ≤ p) (h : Pressure.Post p k Z)
    (budget : OptBudget p k Z) (test : OptEstimates p k Z) (prod : ProductEstimate p)
    {S : Finset I} (hs : A.allowed S) {i : I} (hi : i ∈ S) :
    (Z.ν i).mass (fun v => ¬ 1-small p ≤ (Prob.pi Z.ν).avg (fun z =>
      kept p k Z.K (Z.F (energy p k)) S (Function.update z i v))) ≤ testLoss p := by
  let f := kept p k Z.K (Z.F (energy p k)) S
  have h0 : 0 < small p := by
    have ht : 0 < (t p:ℝ) := sc_pos p 3
    unfold small
    positivity
  have hfull := kept_mass hp hk h budget test prod hs
  rw [resample Z.ν i] at hfull
  refine conditional (Promotion.tiny_pos p).le h0 (scale_screen (t_high (by omega : 1000 ≤ p)))
    (Z.ν i) hfull ?_
  intro R
  let M := fun z : I → V => flag R (z i)
  have hm : Mask M := by intro z; unfold M flag; split <;> norm_num
  have hd : Depends {i} M := by
    intro z w H
    exact congrArg (flag R) (H i (mem_singleton_self _))
  have hup := body_drop hp hk h test hs (singleton_subset_iff.mpr hi) hm hd
  have hmass : (Prob.pi Z.ν).avg M = (Z.ν i).mass R := Prob.avg_pi_apply _ _ (flag R)
  simp only [body_one,one_mul,hmass] at hup
  have hbound : (Prob.pi Z.ν).avg (fun z => f z * M z) ≤ (1+tiny p)*(Z.ν i).mass R + tiny p := by
    refine le_trans ((Prob.pi Z.ν).avg_mono ?_) hup
    intro z
    apply mul_le_mul_of_nonneg_right _ (hm z).1
    unfold f kept
    split
    · exact le_rfl
    exact body_nonneg test hs z
  rw [resample Z.ν i] at hbound
  simp only [M,Function.update_self,Prob.avg_mul] at hbound
  exact hbound

end R3.Certification

end

/-!
A common screen for all substitutions of one future coordinate. The tuple of
old positions stays fixed throughout the choice of the new leaf measures.
-/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Certification
open Params Promotion PacketAttach

structure Panel (I : Type) (a : ℕ) where
  y : I
  m : Fin a → I
  inj : Function.Injective m
  sep : ∀ j, m j ≠ y

namespace Panel
variable {I V : Type} {a p k : ℕ} [DecidableEq I] (d : Panel I a)

def row := univ.image d.m
def all := insert d.y d.row
def E := pairs d.all
def T := triples d.all

theorem off : d.y ∉ d.row := by
  intro h
  obtain ⟨j,_,e⟩ := mem_image.mp h
  exact d.sep j e

theorem tag (j : Fin a) : d.m j ∈ d.row := mem_image_of_mem _ (mem_univ j)
theorem pivot : d.y ∈ d.all := mem_insert_self ..
theorem mem (j : Fin a) : d.m j ∈ d.all := mem_insert_of_mem (d.tag j)
omit [DecidableEq I] in
theorem a_aux (d : Panel I a) [Fintype I] : a ≤ Fintype.card I := by
  simpa using Fintype.card_le_of_injective d.m d.inj

theorem edge (j : Fin a) : ({d.y,d.m j} : Finset I) ∈ d.E :=
  mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨d.pivot,singleton_subset_iff.mpr (d.mem j)⟩,
    by simp [(d.sep j).symm]⟩

theorem inner {i j : Fin a} (h : i ≠ j) : ({d.m i,d.m j} : Finset I) ∈ d.E :=
  mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨d.mem i,singleton_subset_iff.mpr (d.mem j)⟩,
    by simp [d.inj.ne h]⟩

theorem simple : SimpleScopes d.E d.T := by
  refine ⟨fun _ h => (mem_powersetCard.mp h).2,fun f hf => ⟨(mem_powersetCard.mp hf).2,?_⟩⟩
  intro e he
  obtain ⟨h,hc⟩ := mem_powersetCard.mp he
  exact mem_powersetCard.mpr ⟨h.trans (mem_powersetCard.mp hf).1,hc⟩

theorem rest_eq (n : ℕ) : rest d.y (powersetCard n d.all) = powersetCard n d.row := by
  ext e
  rw [rest,mem_filter,mem_powersetCard,mem_powersetCard]
  constructor
  · rintro ⟨⟨h,h'⟩,h''⟩
    refine ⟨fun i hi => ?_,h'⟩
    rcases mem_insert.mp (h hi) with rfl|hm
    · exact (h'' hi).elim
    exact hm
  exact fun ⟨h,hc⟩ => ⟨⟨h.trans (subset_insert ..),hc⟩,fun h' => d.off (h h')⟩

theorem center (K F : Fac I V) :
    base K F d.E d.T d.y = body K F d.row := by
  funext z
  rw [base,E,T,pairs,triples,d.rest_eq,d.rest_eq]
  rfl

def gate (p k : ℕ) (K : Fac I V) (_ : Fin a) (z : I → V) (v : V) : ℝ :=
  flag (clean p k K d.all) (Function.update z d.y v)

theorem gate_bd (p k : ℕ) (K : Fac I V) (j : Fin a) (z : I → V) (v : V) :
    0 ≤ d.gate p k K j z v ∧ d.gate p k K j z v ≤ 1 := by
  unfold gate flag
  split <;> norm_num

def branch (p k : ℕ) (K F : Fac I V) :=
  factor K F d.E d.T d.y (d.gate p k K)

private theorem combine {K : Fac I V} {U : Finset (Finset I)}
    (hk : ∀ e ∈ U, Depends e (K e)) (z : I → V) (v : V) :
    mulF K (rest d.y U) z * mulF K (arms d.y U) (Function.update z d.y v) =
      mulF K U (Function.update z d.y v) := by
  have hr : mulF K (rest d.y U) z = mulF K (rest d.y U) (Function.update z d.y v) := by
    refine prod_congr rfl fun e he => hk _ (mem_filter.mp he).1 _ _ ?_
    intro i hi
    have hne : i ≠ d.y := fun h => (mem_filter.mp he).2 (h ▸ hi)
    rw [Function.update_of_ne hne]
  rw [hr,mul_comm]
  exact prod_filter_mul_prod_filter_not _ (fun e => d.y ∈ e) _

theorem branch_eq {K F : Fac I V} (p k : ℕ)
    (hk : ∀ e ∈ d.E, Depends e (K e)) (hf : ∀ f ∈ d.T, Depends f (F f))
    (j : Fin a) (z : I → V) (v : V) :
    base K F d.E d.T d.y z * d.branch p k K F j z v =
      kept p k K F d.all (Function.update z d.y v) := by
  have h : base K F d.E d.T d.y z * arm K F d.E d.T d.y z v =
      body K F d.all (Function.update z d.y v) := by
    rw [base,arm,mul_mul_mul_comm,d.combine hk,d.combine hf]
    rfl
  rw [branch,factor,← mul_assoc,h,gate,flag,kept]
  split <;> simp

variable [Fintype I] [Fintype V] {A : OptProblem I V} {Z : OptResult A}

theorem allowed (hold : ∀ j, d.m j ∈ A.old) : A.allowed d.all := by
  have h (i) (hi : i ∈ d.all ∩ A.future) : i = d.y := by
    rcases mem_insert.mp (mem_inter.mp hi).1 with he|he
    · exact he
    obtain ⟨j,_,rfl⟩ := mem_image.mp he
    exact ((mem_sdiff.mp (hold j)).2 (mem_inter.mp hi).2).elim
  exact card_le_one.mpr (fun i hi j hj => (h i hi).trans (h j hj).symm)

def Screened (p k : ℕ) (Z : OptResult A) (S : V → Prop) : Prop :=
  ∀ ξ : Prob V, OnScreen (Z.ν d.y) S (rCost p k+1) ξ →
    OptTests p k Z (Function.update Z.ν d.y ξ) ∧
    ∀ j v, 0 < ξ.w v → 1 - small p ≤ (Prob.pi Z.ν).avg (fun z =>
      base Z.K (Z.F (energy p k)) d.E d.T d.y z *
      d.branch p k Z.K (Z.F (energy p k)) j z v)

private theorem overlap (P : Prob V) (S T : V → Prop) {b : ℝ}
    (h0 : 0 ≤ b) (hs : 1-b/2 ≤ P.mass S) (ht : P.mass (fun v => ¬T v) ≤ b) :
    P.mass (fun v => ¬(S v ∧ T v)) ≤ 3*b := by
  have hi : P.mass (fun v => ¬(S v ∧ T v)) ≤ 1 - P.mass S + P.mass (fun v => ¬T v) := by
    rw [← P.avg_one,Prob.mass,Prob.mass,Prob.mass,← Prob.avg_sub,← Prob.avg_add]
    refine P.avg_mono fun v => ?_
    by_cases a : S v <;> by_cases e : T v <;> norm_num [a,e]
  linarith

variable [Nonempty V]

theorem screening (hp : 10000 ≤ p) (hk : k ≤ p) (h : Pressure.Post p k Z)
    (budget : OptBudget p k Z) (test : OptEstimates p k Z) (prod : ProductEstimate p)
    (hs : A.allowed d.all) (ha : A.α d.y = alphaOne p k) :
    ∃ S : V → Prop, (Z.ν d.y).mass (fun v => ¬ S v) ≤ 3*testLoss p ∧ d.Screened p k Z S := by
  have hp' : 1000 ≤ p := by omega
  have hlo : 0 ≤ shiftPost p k := mul_nonneg (r_pos ..).le (by unfold vbase; positivity)
  obtain ⟨U,hU,hu⟩ := test.shifted d.y (shiftPost p k) hlo (by rw [ha]; exact shift_bound p k)
  let W := fun v => 1 - small p ≤ (Prob.pi Z.ν).avg (fun z =>
    kept p k Z.K (Z.F (energy p k)) d.all (Function.update z d.y v))
  have hW : (Z.ν d.y).mass (fun v => ¬ W v) ≤ testLoss p :=
    projected_screen hp hk h budget test prod hs d.pivot
  refine ⟨fun v => U v ∧ W v,overlap _ U W (Marker.loss_pos p).le
    ((sub_le_sub_left (delta_small hp') _).trans hU) hW,?_⟩
  intro ξ hξ
  refine ⟨hu ξ (dom_raise hξ.1 (first_shift hp')) (fun v hv => (hξ.2 v hv).1),?_⟩
  intro j v hv
  simp only [d.branch_eq p k (fun e he => (test.bounded _ (allowed_edges hs he)).1)
    (fun f hf => (test.boundedF _ (allowed_faces hs hf)).1)]
  exact (hξ.2 v hv).2

theorem center_mean (hp : 10000 ≤ p) (hk : k ≤ p) (h : Pressure.Post p k Z)
    (test : OptEstimates p k Z) (prod : ProductEstimate p) (hs : A.allowed d.all) :
    |(Prob.pi Z.ν).avg (base Z.K (Z.F (energy p k)) d.E d.T d.y) - 1| ≤ small p := by
  rw [d.center]
  exact (body_mass hp hk h test prod (allowed_mono hs (subset_insert ..))).trans (tiny_small hp)

end Panel
end R3.Certification

end

/-!
The permutation of the old pairs and the incident pairs into the two
halves of a longer list. Each weight is cut at the current threshold.
-/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Certification
open Params Promotion PacketAttach

abbrev Mark (a : ℕ) := Fin a × {u : Fin a × Fin a // u.1 ≠ u.2}

theorem marks_card {a t : ℕ} (ha : a ≤ t) : Fintype.card (Mark a) ≤ t^3 := by
  have h := Fintype.card_subtype_le (fun u : Fin a × Fin a => u.1 ≠ u.2)
  rw [Fintype.card_prod,Fintype.card_fin]
  rw [Fintype.card_prod,Fintype.card_fin] at h
  calc
    _ ≤ a*(a*a) := Nat.mul_le_mul_left a h
    _ = a^3 := by ring
    _ ≤ _ := Nat.pow_le_pow_left ha _

namespace Panel
variable {I V : Type} {a p k : ℕ} [DecidableEq I] (d : Panel I a)

def innerW (p k : ℕ) (K : Fac I V) (i j : Fin a) (v w : V) :=
  clip p k (pairAt K (d.m i) (d.m j) v w)

def crossW (p k : ℕ) (K : Fac I V) (_ j : Fin a) (v w : V) :=
  clip p k (pairAt K d.y (d.m j) v w)

def demand (c : Finset V → Bool) (x : Fin a → V) (z : I → V) (u : Mark a) :=
  1-blueMark c (z (d.m u.1)) (x u.2.1.1) (x u.2.1.2)

def value (p k : ℕ) (K F : Fac I V) (c : Finset V → Bool) (x : Fin a → V) (z : I → V) :=
  base K F d.E d.T d.y z * PairStar.val (d.branch p k K F) univ x z *
    ∏ u, d.demand c x z u

omit [DecidableEq I] in
theorem demand_bd (c : Finset V → Bool) (x : Fin a → V) (z : I → V) (u : Mark a) :
    0 ≤ d.demand c x z u ∧ d.demand c x z u ≤ 1 :=
  ⟨sub_nonneg.mpr (blueMark_bd ..).2,sub_le_self _ (blueMark_bd ..).1⟩

theorem clean_of_ne {K F : Fac I V} {c : Finset V → Bool} {x : Fin a → V} {z : I → V}
    (h : d.value p k K F c x z ≠ 0) (i : Fin a) :
    clean p k K d.all (Function.update z d.y (x i)) := by
  intro e he
  by_contra h'
  have hf : d.branch p k K F i z (x i) = 0 := by
    have hn : ¬ clean p k K d.all (Function.update z d.y (x i)) := fun hg => h' (hg e he)
    rw [branch,factor,gate,flag,ite_eq_right hn,mul_zero]
  have ht : PairStar.val (d.branch p k K F) univ x z = 0 :=
    prod_eq_zero (mem_univ i) hf
  exact h (by rw [value,ht,mul_zero,zero_mul])

private theorem old_index {i j i' j' : Fin a} (h : i < j) (h' : i' < j')
    (he : ({d.m i,d.m j} : Finset I) = {d.m i',d.m j'}) : i = i' ∧ j = j' := by
  have hi : d.m i ∈ ({d.m i',d.m j'} : Finset I) := he ▸ mem_insert_self ..
  have hj : d.m j ∈ ({d.m i',d.m j'} : Finset I) := by rw [← he]; simp
  simp only [mem_insert,mem_singleton,d.inj.eq_iff] at hi hj
  omega

private theorem old_surj {e : Finset I} (he : e ∈ pairs d.row) :
    ∃ i j, i < j ∧ ({d.m i,d.m j} : Finset I) = e := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp he
  obtain ⟨u,v,huv,rfl⟩ := card_eq_two.mp hc
  obtain ⟨i,_,rfl⟩ := mem_image.mp (hs (mem_insert_self ..))
  obtain ⟨j,_,rfl⟩ := mem_image.mp (hs (show v ∈ ({d.m i,v} : Finset I) by simp))
  rcases lt_or_gt_of_ne (show i ≠ j from fun h => huv (congrArg _ h)) with lt|gt
  · exact ⟨i,j,lt,rfl⟩
  exact ⟨j,i,gt,pair_comm ..⟩

theorem old_factor {K : Fac I V} (hk : ∀ e ∈ d.E, Depends e (K e))
    {z : I → V} {v : V} (hclean : clean p k K d.all (Function.update z d.y v)) :
    pairProd (d.innerW p k K) (z ∘ d.m) = mulF K (rest d.y d.E) z := by
  rw [pairProd,prod_sigma',mulF,E,pairs,d.rest_eq]
  refine prod_bij (fun u _ => {d.m u.1,d.m u.2}) ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ h
    have hij : i < j := (mem_filter.mp (mem_sigma.mp h).2).2
    exact mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨d.tag i,singleton_subset_iff.mpr (d.tag j)⟩,
      by simp [d.inj.ne hij.ne]⟩
  · rintro ⟨i,j⟩ h ⟨i',j'⟩ h' e
    obtain ⟨rfl,rfl⟩ := d.old_index (i:=i) (j:=j) (i':=i') (j':=j')
      (mem_filter.mp (mem_sigma.mp h).2).2 (mem_filter.mp (mem_sigma.mp h').2).2 e
    rfl
  · intro e he
    obtain ⟨i,j,hij,h⟩ := d.old_surj he
    exact ⟨⟨i,j⟩,mem_sigma.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,hij⟩⟩,h⟩
  rintro ⟨i,j⟩ h
  have hij : i < j := (mem_filter.mp (mem_sigma.mp h).2).2
  have hd := hk _ (d.inner hij.ne)
  have he : K {d.m i,d.m j} (Function.update z d.y v) = K {d.m i,d.m j} z := by
    apply hd
    intro l hl
    simp only [mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl <;> exact Function.update_of_ne (d.sep _) _ _
  have hg := hclean _ (d.inner hij.ne)
  rw [he] at hg
  change clip p k (pairAt K (d.m i) (d.m j) (z (d.m i)) (z (d.m j))) = _
  rw [pairAt_eq (d.inj.ne hij.ne) hd,clip,ite_eq_left hg]

private theorem cross_surj {e : Finset I} (he : e ∈ arms d.y d.E) :
    ∃ j, ({d.y,d.m j} : Finset I) = e := by
  obtain ⟨he,hy⟩ := mem_filter.mp he
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp he
  have hn : (e.erase d.y).card = 1 := by rw [card_erase_of_mem hy,hc]
  obtain ⟨l,hl⟩ := card_eq_one.mp hn
  have hmem : l ∈ e.erase d.y := by rw [hl]; simp
  obtain ⟨hne,hme⟩ := mem_erase.mp hmem
  have hm := (mem_insert.mp (hs hme)).resolve_left hne
  obtain ⟨j,_,rfl⟩ := mem_image.mp hm
  exact ⟨j,by rw [← hl,insert_erase hy]⟩

theorem cross_factor {K : Fac I V} (hk : ∀ e ∈ d.E, Depends e (K e))
    {z : I → V} {x : Fin a → V} {i : Fin a}
    (hclean : clean p k K d.all (Function.update z d.y (x i))) :
    (∏ j, d.crossW p k K i j (x i) (z (d.m j))) =
      mulF K (arms d.y d.E) (Function.update z d.y (x i)) := by
  refine prod_bij (fun j _ => {d.y,d.m j}) ?_ ?_ ?_ ?_
  · exact fun j _ => mem_filter.mpr ⟨d.edge j,mem_insert_self ..⟩
  · intro j _ j' _ he
    have hm : d.m j ∈ ({d.y,d.m j'} : Finset I) := by rw [← he]; simp
    exact d.inj (mem_singleton.mp ((mem_insert.mp hm).resolve_left (d.sep j)))
  · intro e he
    obtain ⟨j,hj⟩ := d.cross_surj he
    exact ⟨j,mem_univ _,hj⟩
  intro j _
  have ha := pairAt_eq (d.sep j).symm (hk _ (d.edge j)) (Function.update z d.y (x i))
  rw [Function.update_self,Function.update_of_ne (d.sep j)] at ha
  rw [crossW,ha,clip,ite_eq_left (hclean _ (d.edge j))]

def faceBill (p k a : ℕ) := (1+(a:ℝ))*(sc p 4 * faceCap p k)

private theorem pay_aux {a s d : ℝ} (hs : 1000 ≤ s) (hd : 1 ≤ d)
    (hle : a ≤ s) :
    (1+a)*(s*(4*(s^10*d)+40)) + d + 8 ≤ d*s^13 := by
  have hs' : 1 ≤ s := by linarith
  have hs0 : 0 ≤ s := by linarith
  have hd0 : 0 ≤ d := by linarith
  have hx : 1 ≤ s^10*d := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hs') hd
  have hr : d ≤ s^12*d := le_mul_of_one_le_left hd0 (one_le_pow₀ hs')
  calc
    _ ≤ (2*s)*(s*(44*(s^10*d))) + d + 8 := by gcongr <;> linarith
    _ ≤ 1000*(s^12*d) := by linarith only [hd,hr]
    _ ≤ s*(s^12*d) := by gcongr
    _ = _ := by ring

theorem pay_faces (hp : 10000 ≤ p) (ha : a ≤ t p) (k : ℕ) :
    faceBill p k a + dCost p k + 8 ≤ dCost p (k+1) := by
  have h1 : 1 ≤ p := by omega
  have hs : 1000 ≤ sc p 4 := base_large (by omega) (by decide)
  have ha' : (a:ℝ) ≤ sc p 4 :=
    (Nat.cast_le.mpr ha).trans (show (t p:ℝ) ≤ sc p 4 from sc_mono h1 (by decide : 3 ≤ 4))
  rw [d_step]
  exact (pay_aux hs (d_one p k) ha').trans
    (mul_le_mul_of_nonneg_left (sc_pow_le h1 (by decide) (by omega)) (d_pos ..).le)

theorem face_num [Fintype I] (hp : 10000 ≤ p) (hi : Fintype.card I ≤ t p) :
    (d.T.card:ℝ) ≤ sc p 4 := by
  have h : d.T.card ≤ (t p)^3 := by
    rw [T,triples,card_powersetCard]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left ((card_le_univ _).trans hi) _)
  exact (Nat.cast_le.mpr h).trans (by
    rw [Nat.cast_pow,t_cast]
    exact sc_pow_le (by omega) (by decide) (by omega))

private theorem mul_bound_pair {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : y ≤ z)
    {b : ℝ} (hb : b ≤ 1) : x*y*b ≤ x*z :=
  (mul_le_of_le_one_right (mul_nonneg hx hy) hb).trans (mul_le_mul_of_nonneg_left hc hx)

theorem value_bound [Fintype I] (hp : 10000 ≤ p) (hi : Fintype.card I ≤ t p) (j : Fin a)
    {K F : Fac I V} (hk : BoundedFac K d.E (cap p)) (hf : BoundedFac F d.T (faceCap p k))
    {c : Finset V → Bool} {x : Fin a → V} {z : I → V} (hv : 0 < d.value p k K F c x z) :
    d.value p k K F c x z ≤ Real.exp (faceBill p k a) *
      (pairProd (d.innerW p k K) (z ∘ d.m) * crossProd (d.crossW p k K) x (z ∘ d.m)) := by
  let D := sc p 4 * faceCap p k
  have hf0 : 0 ≤ faceCap p k := by
    have hd := d_pos p k
    have hs := sc_pos p 4
    unfold faceCap energy
    positivity
  have cardT := d.face_num hp hi
  have hdep := fun e he => (hk e he).1
  have cleanX := d.clean_of_ne hv.ne'
  have oldN : 0 ≤ pairProd (d.innerW p k K) (z ∘ d.m) := by
    rw [d.old_factor hdep (cleanX j)]
    exact mul_nonnegative hk (filter_subset _ _) _
  have h1 : base K F d.E d.T d.y z ≤ pairProd (d.innerW p k K) (z ∘ d.m) * Real.exp D := by
    rw [d.old_factor hdep (cleanX j),base]
    exact mul_le_mul_of_nonneg_left (mul_bound hf (filter_subset _ _) hf0 cardT _)
      (mul_nonnegative hk (filter_subset _ _) _)
  have hpos (i) : 0 ≤ d.branch p k K F i z (x i) :=
    mul_nonneg (arm_nn hk hf _ _ _) (d.gate_bd _ _ _ _ _ _).1
  have h2 : PairStar.val (d.branch p k K F) univ x z ≤
      crossProd (d.crossW p k K) x (z ∘ d.m) * Real.exp D ^ a := by
    rw [crossProd,← Fin.prod_const,← prod_mul_distrib]
    refine prod_le_prod₀ (fun i _ => hpos i) ?_
    intro i _
    simp only [Function.comp_apply,d.cross_factor hdep (cleanX i)]
    exact mul_bound_pair (mul_nonnegative hk (filter_subset _ _) _)
      (mul_nonnegative hf (filter_subset _ _) _) (mul_bound hf (filter_subset _ _) hf0 cardT _)
      (d.gate_bd _ _ _ _ _ _).2
  have h0 : 0 ≤ PairStar.val (d.branch p k K F) univ x z := prod_nonneg (fun i _ => hpos i)
  have hn : 0 ≤ base K F d.E d.T d.y z := base_nn hk hf _ _
  unfold value
  apply (mul_le_of_le_one_right (mul_nonneg hn h0)
    (prod_le_one₀ (fun u _ => (d.demand_bd c x z u).1) (fun u _ => (d.demand_bd c x z u).2))).trans
  apply (mul_le_mul h1 h2 h0 (mul_nonneg oldN (Real.exp_pos _).le)).trans_eq
  rw [← Real.exp_nat_mul,faceBill,add_mul,one_mul,Real.exp_add]
  change _ = Real.exp D * Real.exp ((a:ℝ)*D) * _
  ring

end Panel
end R3.Certification

end

/-!
Support of the glued tuple. Positivity of a face factor permits a lift to
one configuration in the support of the optimizer. A different lift may
be used for each individual pair or triple.
-/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Certification
open Params PacketAttach

namespace Panel
variable {I V : Type} {a p k : ℕ} [DecidableEq I] (d : Panel I a)
  {c : Finset V → Bool} {B E : V → V → Prop} {x : Fin a → V} {z : I → V}

theorem marked {K F : Fac I V} (hv : 0 < d.value p k K F c x z)
    (i j l : Fin a) (hij : i ≠ j) : c {x i,x j,z (d.m l)} = true := by
  let u : Mark a := ⟨l,⟨(i,j),hij⟩⟩
  have hu : d.demand c x z u ≠ 0 := by
    intro h
    apply hv.ne'
    rw [value,prod_eq_zero (mem_univ _) h,mul_zero]
  have hb := (d.demand_bd c x z u).1.lt_of_ne hu.symm
  rw [pair_comm (x j),insert_comm]
  exact blueMark_lt (sub_pos.mp hb)

theorem supported_face {K F : Fac I V} (hv : 0 < d.value p k K F c x z)
    (hk : ∀ e ∈ d.E, Depends e (K e)) (hf : ∀ f ∈ d.T, Depends f (F f))
    (i : Fin a) {f : Finset I} (h : f ∈ d.T) :
    F f (Function.update z d.y (x i)) ≠ 0 := by
  intro he
  have hz : mulF F (triples d.all) (Function.update z d.y (x i)) = 0 := prod_eq_zero h he
  have hb := d.branch_eq p k hk hf i z (x i)
  rw [kept,body,hz,mul_zero,ite_self] at hb
  apply hv.ne'
  rcases mul_eq_zero.mp hb with b|b
  · rw [value,b,zero_mul,zero_mul]
  have h₀ : PairStar.val (d.branch p k K F) univ x z = 0 := prod_eq_zero (mem_univ i) b
  rw [value,h₀,mul_zero,zero_mul]

theorem mixed_face {j l : Fin a} (h : j ≠ l) :
    ({d.m j,d.m l,d.y} : Finset I) ∈ d.T := by
  refine mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨d.mem j,insert_subset_iff.mpr
    ⟨d.mem l,singleton_subset_iff.mpr d.pivot⟩⟩,?_⟩
  exact card_eq_three.mpr ⟨_,_,_,d.inj.ne h,d.sep j,d.sep l,rfl⟩

theorem old_face {i j l : Fin a} (h : i ≠ j) (h' : i ≠ l) (h'' : j ≠ l) :
    ({d.m i,d.m j,d.m l} : Finset I) ∈ d.T := by
  refine mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨d.mem i,insert_subset_iff.mpr
    ⟨d.mem j,singleton_subset_iff.mpr (d.mem l)⟩⟩,?_⟩
  exact card_eq_three.mpr ⟨_,_,_,d.inj.ne h,d.inj.ne h',d.inj.ne h'',rfl⟩

variable [Fintype I] [Fintype V] {A : OptProblem I V} {Z : OptResult A}

def HardAt (A : OptProblem I V) (c : Finset V → Bool) (E : V → V → Prop) : Prop :=
  ∀ u, A.hard u →
    (∀ j, E (u (d.m j)) (u d.y)) ∧
    (∀ i j, i ≠ j → E (u (d.m i)) (u (d.m j)) ∧ c {u (d.m i),u (d.m j),u d.y} = true) ∧
    ∀ i j l, i ≠ j → i ≠ l → j ≠ l → c {u (d.m i),u (d.m j),u (d.m l)} = true

private theorem face_lift (test : OptEstimates p k Z) (hs : A.allowed d.all)
    (hv : 0 < d.value p k Z.K (Z.F (energy p k)) c x z)
    (i : Fin a) {f : Finset I} (h : f ∈ d.T) :
    ∃ u, A.hard u ∧ ∀ l ∈ f, u l = Function.update z d.y (x i) l := by
  have hne := d.supported_face hv (fun e he => (test.bounded _ (allowed_edges hs he)).1)
    (fun e he => (test.boundedF _ (allowed_faces hs he)).1) i h
  have hh : 0 < Z.Q.within f (Function.update z d.y (x i)) := by
    apply (Z.Q.mass_nonneg _).lt_of_ne
    intro h₀
    apply hne
    rw [OptResult.F,ite_eq_left (allowed_faces hs h),Prob.within,← h₀,zero_div,min_eq_left (Real.exp_pos _).le]
  obtain ⟨u,hu,hm⟩ := Site.pos_point Z.Q _ hh
  exact ⟨u,Z.hard u hu,hm⟩

private theorem see_tags (test : OptEstimates p k Z) (hs : A.allowed d.all)
    (hard : d.HardAt A c E) (hv : 0 < d.value p k Z.K (Z.F (energy p k)) c x z)
    (i j l : Fin a) (h : j ≠ l) :
    E (z (d.m j)) (x i) ∧ E (z (d.m j)) (z (d.m l)) ∧
    c {z (d.m j),z (d.m l),x i} = true := by
  obtain ⟨u,hu,hm⟩ := d.face_lift test hs hv i (d.mixed_face h)
  have hj := hm (d.m j) (by simp)
  have hl := hm (d.m l) (by simp)
  have hy := hm d.y (by simp)
  rw [Function.update_of_ne (d.sep j)] at hj
  rw [Function.update_of_ne (d.sep l)] at hl
  rw [Function.update_self] at hy
  rw [← hj,← hl,← hy]
  exact ⟨(hard u hu).1 j,(hard u hu).2.1 j l h⟩

private theorem see_three (test : OptEstimates p k Z) (hs : A.allowed d.all)
    (hard : d.HardAt A c E) (hv : 0 < d.value p k Z.K (Z.F (energy p k)) c x z)
    (i j l : Fin a) (h : i ≠ j) (h' : i ≠ l) (h'' : j ≠ l) :
    c {z (d.m i),z (d.m j),z (d.m l)} = true := by
  obtain ⟨u,hu,hm⟩ := d.face_lift test hs hv i (d.old_face h h' h'')
  have hi := hm (d.m i) (by simp)
  have hj := hm (d.m j) (by simp)
  have hl := hm (d.m l) (by simp)
  rw [Function.update_of_ne (d.sep i)] at hi
  rw [Function.update_of_ne (d.sep j)] at hj
  rw [Function.update_of_ne (d.sep l)] at hl
  rw [← hi,← hj,← hl]
  exact (hard u hu).2.2 i j l h h' h''

theorem joined (test : OptEstimates p k Z) (hs : A.allowed d.all)
    (hard : d.HardAt A c E) (he : PairOK E) (ha : 2 ≤ a) (hb : ∀ v w, B v w → E v w)
    (hx : Clique c true B x) (hv : 0 < d.value p k Z.K (Z.F (energy p k)) c x z) :
    Clique c true E (Fin.append x (z ∘ d.m)) := by
  have htag (i j : Fin a) (h : i ≠ j) : E (z (d.m i)) (z (d.m j)) :=
    (d.see_tags test hs hard hv i i j h).2.1
  have hz : Clique c true E (z ∘ d.m) := by
    refine ⟨?_,htag,d.see_three test hs hard hv⟩
    intro i j hij
    by_contra h
    have hne := htag i j h
    rw [Function.comp_apply,Function.comp_apply] at hij
    rw [hij] at hne
    exact he.1 _ hne
  refine clique_append he hb hx hz ?_ (d.marked hv) ?_
  · intro i j
    obtain ⟨l,hjl⟩ : ∃ l : Fin a, j ≠ l := by
      by_cases h : j.val = 0
      · exact ⟨⟨1,by omega⟩,fun e => by have := congrArg Fin.val e; simp [h] at this⟩
      exact ⟨⟨0,by omega⟩,fun e => h (congrArg Fin.val e)⟩
    exact he.2 _ _ (d.see_tags test hs hard hv i j l hjl).1
  exact fun i j l hij => (d.see_tags test hs hard hv l i j hij).2.2

end Panel

variable {V : Type} {q n a : ℕ}

def sameRole (a : ℕ) (r : Role q n) : Panel (Pos q n a) a where
  y := fstY q n a
  m := fun j => Sum.inl (r,j)
  inj := fun _ _ h => congrArg Prod.snd (Sum.inl.inj h)
  sep := fun _ h => by cases h

variable [Fintype V] {A : OptProblem (Pos q n a) V} {r : Role q n} {L C : Finset (Role q n)}
    {gate : Gate q n a V} {c : Finset V → Bool} {E : Fin q → V → V → Prop}

theorem hard_same (hh : A.hard = hard c E L C gate) (hc : C ⊆ L) (hr : r ∈ C) :
    (sameRole a r).HardAt A c (E r.1) := by
  intro u hu
  rw [hh] at hu
  have h := hu _ (fstY_mem a L)
  exact ⟨h.1 r (hc hr),h.2.2.2.2.1 r hr,h.2.2.2.2.2 r hr⟩

theorem allowed_same (hf : A.future = future a L) (hr : r ∈ L) :
    A.allowed (sameRole a r).all := by
  apply Panel.allowed
  intro i
  rw [OptProblem.old,hf]
  simp [sameRole,hr]

end R3.Certification

end

/-!
The certified case of the split, Section 11 of Hexagon 2612.02598v2.
Every failed weighted child would extend at bounded cost to a red list
of double length, contradicting the parent rarity bound.
-/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3
open Params Promotion PacketAttach
namespace Certification

variable {I V : Type} {a p k : ℕ}

private theorem error_bound (hp : 10000 ≤ p) (hk : k ≤ p) (ha : a ≤ t p) :
    dCost p k + (a:ℝ)^2*cap p + 10 ≤ errorExp p + 10 := by
  have h1 : 1 ≤ p := by omega
  have hc := sc_two h1 400
  have hd := (d_upper h1 hk).trans (sc_mono h1 (show 6 ≤ 400 by decide))
  have ht : (a:ℝ) ≤ sc p 400 :=
    (Nat.cast_le.mpr ha).trans (show (t p:ℝ) ≤ sc p 400 from sc_mono h1 (by decide : 3 ≤ 400))
  rw [cap,errorExp]
  refine add_le_add ?_ le_rfl
  calc
    _ ≤ sc p 400 + sc p 400 ^ 2 * sc p 400 := by gcongr
    _ ≤ sc p 400 ^ 4 := by
      have h3 : sc p 400 ≤ sc p 400 ^ 3 := le_self_pow₀ (by linarith) (by decide)
      linarith only [h3,mul_le_mul_of_nonneg_right hc (pow_nonneg (sc_pos p 400).le 3)]
    _ ≤ _ := sc_pow_le h1 (by decide) (by omega)

private theorem cap_le (hp : 10000 ≤ p) : oldCap p ≤ cap p :=
  sc_mono (by omega : 1 ≤ p) (by decide : 280 ≤ 400)

namespace Panel
variable [DecidableEq I] [Fintype I] [Fintype V] {A : OptProblem I V} {Z : OptResult A}
  (d : Panel I a) {c : Finset V → Bool} {B E : V → V → Prop}
  {ξ : Fin a → Prob V} {W : Fin a → Fin a → V → V → ℝ}

def Low (p : ℕ) (Z : OptResult A) (c : Finset V → Bool) (B : V → V → Prop) : Prop :=
  ∀ v w, B v w → ∀ i,
    response (Z.ν (d.m i)) (pairAt Z.K d.y (d.m i)) (blueMark c) v w < pzero p

private theorem price (hp : 10000 ≤ p) (hb : d.Low p Z c B)
    (hw : ∀ i j, i < j → Weight p (dCost p k) (ξ i) (ξ j) (W i j)) (u : Mark a) :
    (Prob.pi ξ).avg (fun x => packetMask (Clique c true B) W (cap p) x *
      response (Z.ν (d.m u.1)) (pairAt Z.K d.y (d.m u.1)) (blueMark c)
        (x u.2.1.1) (x u.2.1.2)) ≤
    5 * cost p * (Prob.pi ξ).avg (packetMask (Clique c true B) W (cap p)) := by
  rw [← Prob.avg_const_mul]
  apply Prob.avg_mono
  intro x
  have hm := (packetMask_mask (Clique c true B) (cap_le hp) hw x).1
  rcases hm.eq_or_lt with h|h
  · rw [← h,mul_zero,zero_mul]
  have hx := packetMask_pos h
  have hr := hb _ _ (hx.2.1 _ _ u.2.2) u.1
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ h.le
  have he : pzero p = cost p := by unfold pzero cost; norm_num
  have hn : 0 ≤ cost p := by unfold cost; positivity
  exact hr.le.trans (by rw [he]; linarith only [hn])

private theorem packet_test {ν : I → Prob V} (hs : A.allowed d.all) (h : OptTests p k Z ν) :
    Tests p ν Z.K (Z.F (energy p k)) d.E d.T :=
  ⟨fun _ he => h.ku _ (allowed_edges hs he),fun _ he => h.fu _ (allowed_faces hs he)⟩

variable [Nonempty V]

theorem earned (hp : 10000 ≤ p) (hk : k ≤ p) (h : Pressure.Post p k Z)
    (test : OptEstimates p k Z) (prod : ProductEstimate p) (att : Estimate p)
    (hs : A.allowed d.all) {S : V → Prop} (hS : d.Screened p k Z S)
    (hξ : ∀ i, OnScreen (Z.ν d.y) S (rCost p k+1) (ξ i)) (hb : d.Low p Z c B)
    (hw : ∀ i j, i < j → Weight p (dCost p k) (ξ i) (ξ j) (W i j)) :
    1/2 * (Prob.pi ξ).avg (packetMask (Clique c true B) W (cap p)) -
        Real.exp (-(dCost p k + (a:ℝ)^2*cap p + 10)) ≤
      (Prob.pi ξ).avg (fun x => packetMask (Clique c true B) W (cap p) x *
        (Prob.pi Z.ν).avg (d.value p k Z.K (Z.F (energy p k)) c x)) := by
  have ha : a ≤ t p := d.a_aux.trans (size h)
  have h0 : 1 ≤ dCost p k + (a:ℝ)^2*cap p + 10 := by
    have hc : 0 < cap p := sc_pos p 400
    linarith only [d_one p k,mul_nonneg (sq_nonneg (a:ℝ)) hc.le]
  have ht := of_tests test test.tests (by omega) hk
  exact att Z.ν ξ Z.K (Z.F (energy p k)) d.E d.T d.y (d.gate p k Z.K)
    (packetMask (Clique c true B) W (cap p)) (fun u : Mark a => d.m u.1)
    (fun u => u.2.1.1) (fun u => u.2.1.2) (fun _ => blueMark c)
    (dCost p k + (a:ℝ)^2*cap p + 10)
    (size h) (by simpa using ha) (marks_card ha) h0 (error_bound hp hk ha) d.simple
    (fun e he => test.bounded _ (allowed_edges hs he))
    (fun f hf => ht.capF _ (allowed_faces hs hf)) (d.packet_test hs test.tests)
    (fun i => d.packet_test hs (hS _ (hξ i)).1) (d.gate_bd p k Z.K)
    (packetMask_mask _ (cap_le hp) hw) (fun u => ⟨d.sep _,d.edge _,u.2.2⟩)
    (fun _ => blueMark_bd _) (d.center_mean hp hk h test prod hs)
    (fun i => (hS _ (hξ i)).2 i) (d.price hp hb hw)

def coveredValue (p k : ℕ) (c : Finset V → Bool) (E : V → V → Prop) (K : Fac I V)
    (x w : Fin a → V) := if Clique c true E (Fin.append x w) then
      Real.exp (faceBill p k a) * (pairProd (d.innerW p k K) w * crossProd (d.crossW p k K) x w)
    else 0

omit [Fintype I] [Fintype V] [Nonempty V] in
private theorem cover_bounds {x w : Fin a → V} {K : Fac I V}
    (h : 0 < d.coveredValue p k c E K x w) :
    Clique c true E (Fin.append x w) ∧ d.coveredValue p k c E K x w ≤
      Real.exp (faceBill p k a) * (pairProd (d.innerW p k K) w * crossProd (d.crossW p k K) x w) := by
  unfold coveredValue at *
  split at h
  · rename_i hh
    exact ⟨hh,(ite_eq_left hh).le⟩
  exact (lt_irrefl _ h).elim

private theorem support_bound (hp : 10000 ≤ p) (h : Pressure.Post p k Z)
    (test : OptEstimates p k Z) (hs : A.allowed d.all) (hard : d.HardAt A c E)
    (he : PairOK E) (ha : 2 ≤ a) (hb : ∀ v w, B v w → E v w)
    (hinn : ∀ i j, i < j → Weight p (dCost p (k+1)) (Z.ν (d.m i)) (Z.ν (d.m j))
      (d.innerW p k Z.K i j))
    (hcross : ∀ i j, Weight p (dCost p (k+1)) (ξ i) (Z.ν (d.m j)) (d.crossW p k Z.K i j))
    {x : Fin a → V} (hx : Clique c true B x) :
    (Prob.pi Z.ν).avg (d.value p k Z.K (Z.F (energy p k)) c x) ≤
      (Prob.pi (Z.ν ∘ d.m)).avg (d.coveredValue p k c E Z.K x) := by
  have hd : Depends univ (d.coveredValue p k c E Z.K x) :=
    fun _ _ heq => congrArg _ (funext fun i => heq i (mem_univ _))
  rw [avg_comp_injOn Z.ν d.inj.injOn hd]
  refine Prob.avg_mono _ fun z => ?_
  by_cases hv : 0 < d.value p k Z.K (Z.F (energy p k)) c x z
  · have hjoin := d.joined test hs hard he ha hb hx hv
    rw [coveredValue,ite_eq_left hjoin]
    exact d.value_bound hp (size h) ⟨0,by omega⟩
      (fun _ he => test.bounded _ (allowed_edges hs he))
      (fun _ hf => test.boundedF _ (allowed_faces hs hf)) hv
  apply (not_lt.mp hv).trans
  unfold coveredValue
  split
  · exact mul_nonneg (Real.exp_pos _).le (mul_nonneg
      (pairProd_nonneg (fun i j hij => (hinn i j hij).nn) _)
      (crossProd_nonneg (fun i j => (hcross i j).nn) _ _))
  exact le_rfl

theorem no_list (hp : 10000 ≤ p) (hk : k ≤ p) (h : Pressure.Post p k Z)
    (budget : OptBudget p k Z) (test : OptEstimates p k Z) (prod : ProductEstimate p)
    (att : Estimate p) (hs : A.allowed d.all) (hard : d.HardAt A c E)
    (hα : A.α d.y = alphaOne p k) (he : PairOK E) (ha : 2 ≤ a) (hsize : 2^k = a)
    (hb : ∀ v w, B v w → E v w) (low : d.Low p Z c B)
    {S : V → Prop} (hS : d.Screened p k Z S)
    (hξ : ∀ i, OnScreen (Z.ν d.y) S (rCost p k+1) (ξ i))
    {π : Prob V} (hparent : Rare p c (k+1) π E)
    (hbase : ∀ i, (ξ i).dom (rCost p (k+1)) π)
    (htags : ∀ j, (Z.ν (d.m j)).dom (rCost p (k+1)) π)
    (hw : ∀ i j, i < j → Weight p (dCost p k) (ξ i) (ξ j) (W i j))
    (hhi : Real.exp (-(dCost p k)) <
      (Prob.pi ξ).avg (fun x => if Clique c true B x then pairProd W x else 0)) : False := by
  have hold (i j) (hij : i < j) : Weight p (dCost p (k+1)) (Z.ν (d.m i)) (Z.ν (d.m j))
      (d.innerW p k Z.K i j) :=
    cut_old hp hk h budget test (d.inj.ne hij.ne) (allowed_edges hs (d.inner hij.ne))
  have hlo : 0 ≤ shiftPost p k := mul_nonneg (r_pos ..).le (by unfold vbase; positivity)
  have hshift : A.α d.y * shiftPost p k ≤ 1 / vbase p^2 := by rw [hα]; exact shift_bound p k
  have hcross (i j) : Weight p (dCost p (k+1)) (ξ i) (Z.ν (d.m j)) (d.crossW p k Z.K i j) :=
    cut_weight hp hk h budget test (d.sep j).symm (allowed_edges hs (d.edge j)) hlo hshift
      (dom_raise (hξ i).1 (first_shift (by omega)))
  refine paid_extension_false hparent hsize hbase htags hw hold hcross (Clique c true B)
    (d.coveredValue p k c E Z.K) (faceBill p k a) (cap p)
    (pay_faces hp (d.a_aux.trans (size h)) k) hhi (fun _ _ _ _ _ ht => d.cover_bounds ht) ?_
  apply (d.earned hp hk h test prod att hs hS hξ low hw).trans
  refine Prob.avg_mono _ (fun x => ?_)
  have hn := (packetMask_mask (Clique c true B) (cap_le hp) hw x).1
  rcases hn.eq_or_lt with hn|hn
  · rw [← hn,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left
    (d.support_bound hp h test hs hard he ha hb hold hcross (packetMask_pos hn)) hn.le

end Panel
end Certification

open Certification Site

theorem certified_at : ∀ᶠ p : ℕ in atTop, CertifiedAt p := by
  filter_upwards [eventually_ge_atTop 10000,opt_budget_at,product_estimate,packet_attach]
    with p hp hbud hprod hatt
  intro V _ _ k q G A Z L C gate hpost test hCL hfuture hhard hα hcenter htags r hr
  have budget := hbud _ _ k G.hk G.small.le A Z (scaled hp hpost)
  let d := sameRole (2^k) r
  have hs : A.allowed d.all := allowed_same hfuture (hCL hr)
  have hh : d.HardAt A G.c (G.E r.1) := hard_same hhard hCL hr
  have hy : A.α d.y = alphaOne p k := hα d.y (by rw [hfuture]; exact fstY_mem _ _)
  obtain ⟨S,hsmall,hS⟩ := d.screening hp G.small.le hpost budget test hprod hs hy
  refine ⟨S,hsmall,?_⟩
  intro B _ hb ξ hξ W hw hhi
  have h2 : 2 ≤ 2^k := by
    simpa only [pow_one] using Nat.pow_le_pow_right (n:=2) (by decide) G.hk
  exact d.no_list hp G.small.le hpost budget test hprod hatt hs hh hy (G.valid r.1) h2 rfl
    (fun v w h => (hb v w h).1) (fun v w h i => (hb v w h).2 i (.inl hr))
    hS hξ (G.rare r.1) (fun i => screen_to_parent (G:=G) hcenter (hξ i).1)
    (fun j => extension_admissible (by omega) (htags (r,j) (hCL hr))) hw hhi

end R3

end
