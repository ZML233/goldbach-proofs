import Conjectures.Cuts.Refute7e056058e0767656293a7779.P008

noncomputable section
open scoped Classical
open Finset Filter
namespace R3
open Params Opt

namespace LowerAux
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] {A : OptProblem I V}
variable {p k : ℕ} (Z : OptResult A)

/- The reference refresh already controls every vertex log loss. Only
edge scores need a tail bound in the mass estimate of Section 4. -/

private def coef (A : OptProblem I V) (i : I) : ℝ :=
  ∑ e ∈ A.edges, if i ∈ e then A.b i else 0

private def weight (x : I → V) : ℝ := (Prob.pi Z.ν).w x * mulF Z.K A.edges x

private lemma edge_pos {x : I → V} {e : Finset I} (hq : 0 < Z.Q.within e x) :
    0 < Z.K e x := by
  unfold OptResult.K
  split
  next he =>
    have ht : 0 < Z.Qtilde.within e x := by linarith only [Z.smooth_le e he x,hq]
    exact div_pos ht (prod_pos fun i hi => within_marg ht hi)
  · exact one_pos

private lemma weight_pos {x : I → V} (hx : 0 < Z.Q.w x) : 0 < weight Z x := by
  have hn : ∀ i, 0 < (Z.ν i).w (x i) :=
    fun i => Z.nu_pos (pi_pos (Prob.ac_pos Z.ac hx) i)
  exact mul_pos (prod_pos fun i _ => hn i)
    (prod_pos fun e _ => edge_pos Z (Z.Q.within_pos e hx))

private lemma sterm (b : OptBudget p k Z) {x : I → V} (hx : 0 < Z.Q.w x) (i : I) :
    A.β * Real.log ((A.π i).w (x i)) +
      (A.β - A.α i) * Real.log ((Z.Q.marg i).w (x i)/(A.π i).w (x i)) +
      coef A i * Real.log ((Z.ν i).w (x i)/(A.π i).w (x i)) ≤
    A.β * Real.log ((Z.ν i).w (x i)) + 2*A.β := by
  have hp : 0 < (A.π i).w (x i) := pi_pos (Prob.ac_pos Z.ac hx) i
  have hq : 0 < (Z.Q.marg i).w (x i) := hx.trans_le (Z.Q.marg_ge _ _)
  have hn := Z.nu_pos hp
  have hcoef : 0 ≤ coef A i := sum_nonneg fun e _ => by
    split
    · exact (Z.good.b_pos i).le
    · exact le_rfl
  have hi : coef A i ≤ A.α i := sum_incident A Z.good i
  have hr := Z.good.refresh_rate
  have hl : Real.log ((Z.Q.marg i).w (x i)/(Z.ν i).w (x i)) ≤ 1 := by
    have hl : (Z.Q.marg i).w (x i)/(Z.ν i).w (x i) ≤ 2 := by
      apply (div_le_iff₀ hn).mpr
      nlinarith only [Z.q_lower i (x i), hq, hr.2]
    linarith only [hl,Real.log_le_sub_one_of_pos (div_pos hq hn)]
  have hγ : Real.log A.γ ≤ Real.log ((Z.ν i).w (x i)/(A.π i).w (x i)) :=
    Real.log_le_log hr.1 ((le_div_iff₀ hp).mpr (Z.nu_lower _ _))
  have hx' := Z.good.small i
  have h₁ := mul_le_mul_of_nonneg_left hl (show 0 ≤ A.β - A.α i by linarith)
  have h₂ := mul_le_mul_of_nonneg_left hγ (sub_nonneg.mpr hi)
  have h₃ := mul_nonpos_of_nonneg_of_nonpos hcoef
    (Real.log_nonpos hr.1.le (show A.γ ≤ 1 by linarith))
  rw [Real.log_div hq.ne' hn.ne'] at h₁
  rw [Real.log_div hn.ne' hp.ne'] at h₂
  rw [Real.log_div hq.ne' hp.ne',Real.log_div hn.ne' hp.ne']
  linarith only [h₁,h₂,h₃,b.ref_small i,hx'.1]

private lemma charge_eq {x : I → V} (hx : 0 < Z.Q.w x) :
    A.charge Z.M x = A.β * Real.log (mulF Z.K A.edges x) - ∑ e ∈ A.edges, Z.d e x +
      ∑ i, coef A i * Real.log ((Z.ν i).w (x i)/(A.π i).w (x i)) := by
  let v := fun i => Real.log ((Z.ν i).w (x i)/(A.π i).w (x i))
  have hsum : (∑ i, coef A i * v i) = ∑ e ∈ A.edges, ∑ i ∈ e, A.b i * v i := by
    simp only [coef,Finset.sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro e _
    rw [← sum_filter]
    simp
  change _ = _ - _ + ∑ i, coef A i * v i
  rw [hsum,mulF,Real.log_prod (fun e _ => (edge_pos Z (Z.Q.within_pos e hx)).ne'),
    mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro e he
  unfold OptResult.d v
  rw [Z.mdagger_log hx he]
  ring

private lemma grad_le (b : OptBudget p k Z) (h : OptScaled p k Z)
    {x : I → V} (hx : 0 < Z.Q.w x) :
    Real.log (Z.Q.w x) ≤ (1-A.β) * Real.log (Z.W.w x) + A.β * Real.log (weight Z x)
      + energy p k + 1 + (Fintype.card I : ℝ) * (2*A.β) -
        ∑ e ∈ A.edges, Z.d e x := by
  have hp := Prob.ac_pos Z.ac hx
  have hp' : ∀ i, 0 < (A.π i).w (x i) := fun i => pi_pos hp i
  have hn : ∀ i, 0 < (Z.ν i).w (x i) := fun i => Z.nu_pos (hp' i)
  have hg : 0 < (Prob.pi Z.ν).w x := prod_pos fun i _ => hn i
  have hk : 0 < mulF Z.K A.edges x := prod_pos fun e _ => edge_pos Z (Z.Q.within_pos e hx)
  have ht : Real.log (A.norm Z.H) ≤ 0 := Real.log_nonpos Z.adm.2.1.le
    (A.prior.avg_le fun x => (OptProblem.weight_mask Z.adm.1 x).2)
  have hw : Real.log (Z.W.w x) =
      Real.log (A.prior.w x) + A.logH Z.H x - Real.log (A.norm Z.H) := by
    have hh : 0 < mulF Z.H A.scopes x := prod_pos (Z.adm.2.2 x hx)
    change Real.log (A.prior.w x * mulF Z.H A.scopes x / A.norm Z.H) = _
    rw [Real.log_div (mul_pos hp hh).ne' Z.adm.2.1.ne',Real.log_mul hp.ne' hh.ne',
      mulF,Real.log_prod (fun i hi => (Z.adm.2.2 x hx i hi).ne')]
    rfl
  have hc := sum_le_sum (s:=univ) fun i _ => sterm Z b hx i
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_add_distrib,← mul_sum,
    sum_const,card_univ,nsmul_eq_mul,← Real.log_prod (fun i _ => (hp' i).ne'),
    ← Real.log_prod (fun i _ => (hn i).ne')] at hc
  have hc' : A.β * Real.log (A.prior.w x) +
      (∑ i, (A.β-A.α i) * Real.log ((Z.Q.marg i).w (x i)/(A.π i).w (x i))) +
      ∑ i, coef A i * Real.log ((Z.ν i).w (x i)/(A.π i).w (x i)) ≤
      A.β * Real.log ((Prob.pi Z.ν).w x) + (Fintype.card I:ℝ) * (2*A.β) := hc
  have hj := Z.grad_upper x hx
  rw [OptResult.grad,Real.log_div hx.ne' hp.ne',charge_eq Z hx] at hj
  rw [hw,weight,Real.log_mul hg.ne' hk.ne']
  have hτ := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (show 0 ≤ 1-A.β by linarith [Z.good.beta.2]) Z.good.eta.1.le) ht
  have ho := b.omega
  unfold OptProblem.u₀ at ho
  linarith only [hj,hc',hτ,h.cost,ho]

private structure Scale (p : ℕ) : Prop where
  hp : 1 ≤ p
  beta : (sc p 3)^2 * sc p 60 + 2*sc p 3 ≤ sc p 80
  lose : 4*(sc p 3)^2*sc p 50 ≤ sc p 60
  mul : (sc p 3)^2 ≤ sc p 100
  sharp : (sc p 3)^2 + (sc p 3)^2*cap p + sc p 720 ≤ sc p 780
  data : ∀ k ≤ p, energy p k + 3 + 16*sc p 50 ≤ sc p 720

private lemma scale_exists : ∀ᶠ p : ℕ in atTop, Scale p := by
  filter_upwards [eventually_ge_atTop 1,score_scale,
    sc_absorb (by decide : 60<80) 3 3,sc_absorb (by decide : 50<60) 4 3,
    sc_absorb (by decide : 3<100) 1 2,sc_absorb (by decide : 720<780) 3 2,
    sc_absorb_one (by decide : 50<720) 20] with p hp h0 h₁ h₂ h₃ h₄ h₅
  rw [one_mul] at h₃
  refine ⟨hp,?_,?_,h₃,?_,?_⟩
  · have h : sc p 3 ≤ sc p 60 := sc_mono hp (by decide)
    have hsq := pow_le_pow_left₀ (sc_pos p 3).le h 2
    have hu := mul_le_mul_of_nonneg_right hsq (sc_pos p 60).le
    have hx : sc p 60 ≤ (sc p 60)^3 :=
      (pow_one _).symm.trans_le (pow_le_pow_right₀ (sc_one _ _) (by decide : 1 ≤ 3))
    linarith only [h₁,h,hu,hx]
  · have hsq := pow_le_pow_left₀ (sc_pos p 3).le (sc_mono hp (by decide : 3 ≤ 50)) 2
    have hu := mul_le_mul_of_nonneg_right hsq (sc_pos p 50).le
    linarith only [h₂,hu]
  · have h : sc p 3 ^ 2 ≤ sc p 720 := h₃.trans (sc_mono hp (by decide))
    have ht : cap p ≤ sc p 720 := sc_mono hp (by decide : 400 ≤ 720)
    have hu := mul_le_mul h ht (sc_pos p 400).le (sc_pos p 720).le
    nlinarith only [h,hu,h₄,sc_one p 720]
  · intro k hk
    have he := (h0 k hk).energy_le.trans (sc_mono hp (by decide : 8 ≤ 50))
    linarith only [he,h₅,sc_one p 50]

private def penalty (p : ℕ) (x : I → V) : ℝ :=
  (∑ e ∈ A.edges, Real.exp (-Z.d e x / A.β)) / sc p 60

private lemma penalty_nn (x : I → V) : 0 ≤ penalty Z p x :=
  div_nonneg (sum_nonneg fun _ _ => (Real.exp_pos _).le) (sc_pos _ _).le

private lemma edge_count (h : OptScaled p k Z) : (A.edges.card : ℝ) ≤ (sc p 3)^2 := by
  have hh := edge_card A Z.good
  rw [h.sz] at hh
  exact hh

private lemma penalty_cost (hs : Scale p) (h : OptScaled p k Z)
    (hd : ∀ e ∈ A.edges, Z.Q.avg (fun x => Real.exp (-Z.d e x / A.β)) ≤ 2) :
    Z.Q.avg (penalty Z p) ≤ (sc p 50)⁻¹ / 2 := by
  have he : Z.Q.avg (fun x => ∑ e ∈ A.edges, Real.exp (-Z.d e x / A.β)) ≤
      (sc p 3)^2 * 2 := by
    rw [Z.Q.avg_sum A.edges (fun e x => Real.exp (-Z.d e x / A.β))]
    apply (sum_le_sum hd).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (edge_count Z h) (by norm_num)
  unfold penalty
  simp only [div_eq_mul_inv,Prob.avg_mul] at he ⊢
  have h50 := sc_pos p 50
  have h60 := sc_pos p 60
  apply (mul_le_mul_of_nonneg_right he (inv_nonneg.mpr h60.le)).trans
  field_simp
  linarith only [hs.lose]

private lemma penalty_low (hs : Scale p) (h : OptScaled p k Z)
    {x : I → V} (hle : penalty Z p x < 1) :
    (Fintype.card I:ℝ) * (2*A.β) - (∑ e ∈ A.edges, Z.d e x) ≤ 1 := by
  have hsq : (∑ e ∈ A.edges, Real.exp (-Z.d e x / A.β)) ≤ sc p 60 := by
    rw [penalty,div_lt_iff₀ (sc_pos _ _),one_mul] at hle
    exact hle.le
  have hu : ∀ e ∈ A.edges, -Z.d e x ≤ sc p 60 * A.β := by
    intro e he
    have ht := single_le_sum (s := A.edges) (f:=fun e => Real.exp (-Z.d e x / A.β))
      (fun _ _ => (Real.exp_pos _).le) he
    apply (div_le_iff₀ Z.good.beta.1).mp
    linarith only [Real.add_one_le_exp (-Z.d e x / A.β),ht,hsq]
  have hv := sum_le_sum hu
  rw [sum_neg_distrib,sum_const,nsmul_eq_mul] at hv
  have hc : (Fintype.card I:ℝ) ≤ sc p 3 := by
    have hn := Z.good.size
    rw [h.sz] at hn
    unfold sc
    exact_mod_cast (show Fintype.card I ≤ scN p 3 from Nat.le_of_succ_le hn)
  have hw := mul_le_mul_of_nonneg_right (edge_count Z h)
    (mul_pos (sc_pos p 60) Z.good.beta.1).le
  have hβ : ((sc p 3)^2 * sc p 60 + 2*sc p 3) * A.β ≤ 1 := by
    rw [h.be,Params.beta,←div_eq_mul_inv,div_le_one (sc_pos _ _)]
    exact hs.beta
  have hC := mul_le_mul_of_nonneg_right hc Z.good.beta.1.le
  linarith only [hβ,hC,hw,hv]

private lemma upper_pointwise (hs : Scale p) (h : OptScaled p k Z) (b : OptBudget p k Z)
    (x : I → V) (hx : 0 < Z.Q.w x) :
    Z.Q.w x ≤ Real.exp (energy p k+3) * (Z.W.w x + weight Z x) +
      Z.Q.w x * penalty Z p x := by
  have hw := Prob.ac_pos Z.ac_W hx
  have hg := weight_pos Z hx
  by_cases hh : penalty Z p x < 1
  · apply le_add_of_le_of_nonneg _ (mul_nonneg hx.le (penalty_nn Z x))
    apply (Real.log_le_log_iff hx (mul_pos (Real.exp_pos _) (add_pos hw hg))).mp
    rw [Real.log_mul (Real.exp_pos _).ne' (add_pos hw hg).ne',Real.log_exp]
    have hu := mul_le_mul_of_nonneg_left (Real.log_le_log hw (le_add_of_nonneg_right hg.le))
      (show 0 ≤ 1-A.β by linarith [Z.good.beta.2])
    have hv := mul_le_mul_of_nonneg_left (Real.log_le_log hg (le_add_of_nonneg_left hw.le))
      Z.good.beta.1.le
    linarith only [grad_le Z b h hx,penalty_low Z hs h hh,hu,hv]
  · exact (le_mul_of_one_le_right hx.le (le_of_not_gt hh)).trans
      (le_add_of_nonneg_left (mul_pos (Real.exp_pos _) (add_pos hw hg)).le)

private lemma masked (hs : Scale p) (h : OptScaled p k Z) (b : OptBudget p k Z)
    (hd : ∀ e ∈ A.edges, Z.Q.avg (fun x => Real.exp (-Z.d e x / A.β)) ≤ 2)
    (g : (I → V) → ℝ) (hg : Mask g) :
    Z.Q.avg g ≤ Real.exp (energy p k+3) * (Z.W.avg g +
      (Prob.pi Z.ν).avg (fun x => mulF Z.K A.edges x * g x)) + (sc p 50)⁻¹ / 2 := by
  apply le_trans _ (add_le_add_right (penalty_cost Z hs h hd) _)
  unfold Prob.avg
  rw [← sum_add_distrib, mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have hw : 0 ≤ weight Z x := mul_nonneg ((Prob.pi _).nn _)
    (prod_nonneg fun _ _ => Z.K_nonneg _ _)
  rcases (Z.Q.nn x).eq_or_lt with he|he
  · have h1 := mul_nonneg hw (hg x).1
    unfold weight at h1
    rw [mul_assoc] at h1
    rw [← he,zero_mul,zero_mul,add_zero]
    exact mul_nonneg (Real.exp_pos _).le (add_nonneg
      (mul_nonneg (Z.W.nn _) (hg _).1) h1)
  have h₁ := mul_le_mul_of_nonneg_right (upper_pointwise Z hs h b x he) (hg x).1
  have h₂ := mul_le_of_le_one_right (mul_nonneg he.le (penalty_nn Z (p:=p) x)) (hg x).2
  unfold weight at h₁
  linarith only [h₁,h₂]

private lemma gamma_dep (f : Finset I) : Depends f (Z.Γ f) := by
  intro x y hxy
  unfold OptResult.Γ kg mulF
  exact congrArg₂ (· * ·) (prod_congr rfl (fun i hi => congrArg (Z.ν i).w (hxy i hi)))
    (prod_congr rfl fun e he =>
      Z.K_dep e x y (fun i hi => hxy _ ((mem_powersetCard.mp he).1 hi)))

private lemma face_pairs {f : Finset I} (hf : f ∈ A.faces) : pairs f ⊆ A.edges := by
  intro e he
  have hh := mem_powersetCard.mp he
  apply mem_filter.mpr
  constructor
  · exact mem_powersetCard.mpr ⟨subset_univ e,hh.2⟩
  · exact (card_le_card (inter_subset_inter hh.1 (Subset.refl _))).trans (mem_filter.mp hf).2

private lemma toll (hs : Scale p) (h : OptScaled p k Z) {d : ℕ} (hd : d ≤ A.edges.card) :
    (1+optTol p A)^d ≤ 3 ∧
    (d:ℝ) * Real.exp ((A.edges.card:ℝ)*cap p-sc p 780) ≤ Real.exp (-sc p 720) := by
  have he := edge_count Z h
  have hds := (show (d:ℝ) ≤ A.edges.card by exact_mod_cast hd).trans he
  have hoc : (d:ℝ) ≤ sc p (optFitIndex A+5) := (hds.trans hs.mul).trans
    (sc_mono hs.hp (by unfold optFitIndex;split <;> decide))
  have ht : (d:ℝ)*optTol p A ≤ 1 := by
    rw [optTol, ← div_eq_mul_inv,div_le_one (sc_pos _ _)]
    exact hoc
  have hp : 0 ≤ optTol p A := inv_nonneg.mpr (sc_pos _ _).le
  constructor
  · calc
      _ ≤ Real.exp (optTol p A)^d :=
        pow_le_pow_left₀ (by positivity) ((add_comm _ _).trans_le (Real.add_one_le_exp _)) _
      _ = Real.exp ((d:ℝ)*optTol p A) := (Real.exp_nat_mul ..).symm
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr ht
      _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
  · have h' : (d:ℝ) ≤ Real.exp d := by linarith [Real.add_one_le_exp d]
    apply (mul_le_mul_of_nonneg_right h' (Real.exp_pos _).le).trans
    rw [← Real.exp_add,Real.exp_le_exp]
    have hcap : 0 ≤ cap p := (sc_pos _ _).le
    linarith only [mul_le_mul_of_nonneg_right he hcap,hs.sharp,hds]

private lemma project [Nonempty V] (hs : Scale p) (h : OptScaled p k Z)
    (b : OptBudget p k Z) {f : Finset I} (hf : f ∈ A.faces)
    (g : (I → V) → ℝ) (hg : Mask g) (hd : Depends f g) :
    (Prob.pi Z.ν).avg (fun x => mulF Z.K A.edges x * g x) ≤
      3*((Prob.pi Z.ν).avg (fun x => kg Z.K f x * g x) + Real.exp (-sc p 720)) := by
  have hc : ∀ e ∈ A.edges, e.card = 2 := fun _ he =>
    (mem_powersetCard.mp (mem_filter.mp he).1).2
  have hpair : ∀ e ∈ A.edges \ pairs f, ¬e ⊆ f := fun e he h' =>
    (mem_sdiff.mp he).2 (mem_powersetCard.mpr ⟨h',hc _ (mem_sdiff.mp he).1⟩)
  have h₁ := graph_delete Z.ν Z.K A.edges (pairs f) (1+optTol p A) (cap p) (sc p 780)
    (fun _ : Unit => f) (fun _ => g) (face_pairs hf) hc (Z.bounded h b)
    (by linarith only [b.tol_small.1]) (sc_pos _ _).le
    (fun e he => (Z.rect_bounds h b e (mem_sdiff.mp he).1 (Z.raw_rect e (mem_sdiff.mp he).1)).2.2.1)
    (fun _ => ⟨hd,hg⟩) (fun _ => hpair)
  simp only [Fintype.prod_unique] at h₁
  obtain ⟨hm,hr⟩ := toll Z hs h (card_le_card (sdiff_subset (s:=A.edges) (t:=pairs f)))
  have hn : 0 ≤ (Prob.pi Z.ν).avg (fun x => kg Z.K f x * g x) :=
    Prob.avg_nonneg _ fun x => mul_nonneg
      (prod_nonneg fun _ _ => Z.K_nonneg _ _) (hg x).1
  apply h₁.trans
  exact mul_le_mul hm (add_le_add_right hr _) (add_nonneg hn (by positivity)) (by norm_num)

private lemma limited [Nonempty V] (hs : Scale p) (hk : k ≤ p)
    (h : OptScaled p k Z) (b : OptBudget p k Z) (hu : OptUpper p Z)
    (hd : ∀ e ∈ A.edges, Z.Q.avg (fun x => Real.exp (-Z.d e x / A.β)) ≤ 2)
    {f : Finset I} (hf : f ∈ A.faces)
    (g : (I → V) → ℝ) (hg : Mask g) (hdp : Depends f g) :
    Z.Q.avg g ≤ Real.exp (4*energy p k+40) *
      (Prob.pi Z.ν).avg (fun x => kg Z.K f x * g x) + (sc p 50)⁻¹ := by
  let D := energy p k
  let ε := Real.exp (-sc p 720)
  let G := (Prob.pi Z.ν).avg (fun x => kg Z.K f x * g x)
  let Q := (Prob.pi Z.ν).avg (fun x => mulF Z.K A.edges x * g x)
  have hQ : 0 ≤ Q := Prob.avg_nonneg _ fun x => mul_nonneg
    (prod_nonneg fun _ _ => Z.K_nonneg _ _) (hg x).1
  have hG : 0 ≤ G := Prob.avg_nonneg _ fun x => mul_nonneg
    (prod_nonneg fun _ _ => Z.K_nonneg _ _) (hg x).1
  have hε : 0 ≤ ε := (Real.exp_pos _).le
  have hU : Z.W.avg g + Q ≤ 8*G + 8*ε := by
    have h₀ : Z.W.avg g ≤ (1+optPrec p A)*Q + ε := hu g hg
    have hm : Q ≤ 3*(G+ε) := project Z hs h b hf g hg hdp
    have hv := mul_le_mul_of_nonneg_right b.prec_small.2 hQ
    linarith only [h₀,hm,hv,hG,hε]
  have hD : 2 ≤ D := b.dpos
  have h8 : Real.exp (D+3) * 8 ≤ Real.exp (4*D+40) := by
    calc
      _ ≤ Real.exp (D+3)*Real.exp 8 := mul_le_mul_of_nonneg_left
        (by linarith only [Real.add_one_le_exp 8]) (Real.exp_pos _).le
      _ ≤ _ := by rw [← Real.exp_add,Real.exp_le_exp];linarith
  have hsmall : Real.exp (D+3)*ε*8 ≤ (sc p 50)⁻¹/2 := by
    unfold ε
    rw [← Real.exp_add]
    have he : D+3 + (-sc p 720) ≤ -(16*sc p 50) := by linarith only [show D+3+16*sc p 50 ≤ sc p 720 from hs.data k hk]
    apply (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) (show (0:ℝ) ≤ 8 by norm_num)).trans
    rw [Real.exp_neg]
    have ht := sc_pos p 50
    have hp := Real.exp_pos (16*sc p 50)
    field_simp
    linarith [Real.add_one_le_exp (16*sc p 50)]
  have hm := masked Z hs h b hd g hg
  change Z.Q.avg g ≤ Real.exp (D+3) * (Z.W.avg g + Q) + (sc p 50)⁻¹/2 at hm
  change Z.Q.avg g ≤ Real.exp (4*D+40) * G + (sc p 50)⁻¹
  linarith only [hm,mul_le_mul_of_nonneg_left hU (Real.exp_pos (D+3)).le,
    mul_le_mul_of_nonneg_right h8 hG,hsmall]

private lemma density_eq (f : Finset I) (x : I → V) :
    Z.Q.within f x / (Prob.pi Z.ν).within f x =
      kg Z.K f x * (Z.Q.within f x / Z.Γ f x) := by
  rw [Prob.within_pi,OptResult.Γ]
  rcases (Z.Q.mass_nonneg (fun y => ∀ i ∈ f, y i = x i)).eq_or_lt with h|h
  · change 0 = Z.Q.within f x at h
    rw [← h,zero_div,zero_div,mul_zero]
  have hk : 0 < kg Z.K f x := by
    apply prod_pos
    intro e he
    apply edge_pos Z
    exact h.trans_le (Z.Q.mass_mono (fun _ hz i hi => hz i ((mem_powersetCard.mp he).1 hi)))
  rw [div_mul_eq_div_div, mul_div_cancel₀ _ hk.ne']

private lemma finish [Nonempty V] (hs : Scale p) (hk : k ≤ p)
    (h : OptScaled p k Z) (b : OptBudget p k Z) (hu : OptUpper p Z)
    (hd : ∀ e ∈ A.edges, Z.Q.avg (fun x => Real.exp (-Z.d e x / A.β)) ≤ 2) :
    OptFaceLower p k Z Z.ν ((sc p 50)⁻¹) := by
  intro f hf
  let C := Real.exp (4*energy p k+40)
  let D := fun x => Z.Q.within f x / (Prob.pi Z.ν).within f x
  let g := fun x => if C < Z.Q.within f x / Z.Γ f x then (1:ℝ) else 0
  have hg : Mask g := by
    intro x
    unfold g
    split <;> norm_num
  have hdep : Depends f g := by
    intro x y hxy
    unfold g
    rw [within_dep Z.Q f x y hxy,gamma_dep Z f x y hxy]
  have hm := limited Z hs hk h b hu hd hf g hg hdep
  have h₁ : (Prob.pi Z.ν).avg D = 1 := by
    have he := disintegrate Z.ac_nu f
      (show Depends f (fun _ : I → V => (1:ℝ)) from fun _ _ _ => rfl)
    simpa only [D,mul_one,Prob.avg_one] using he
  have h₂ : (Prob.pi Z.ν).avg (fun x => D x * g x) = Z.Q.avg g :=
    disintegrate Z.ac_nu f hdep
  have he : ∀ x, kg Z.K f x * Z.F (energy p k) f x =
      (D x - D x * g x) + C * (kg Z.K f x * g x) := by
    intro x
    unfold OptResult.F D g C
    rw [ite_eq_left hf,density_eq]
    split
    next hc =>
      rw [min_eq_right hc.le]
      ring
    next hc =>
      rw [min_eq_left (le_of_not_gt hc)]
      ring
  simp_rw [he]
  rw [Prob.avg_add,Prob.avg_sub,Prob.avg_const_mul,h₁,h₂]
  unfold C
  linarith only [hm]

end LowerAux

theorem opt_face_lower_at : ∀ᶠ p : ℕ in atTop, OptFaceLowerAt p := by
  filter_upwards [LowerAux.scale_exists] with p hs
  intro I V _ _ _ _ k _ hk A Z h b hu hd
  exact LowerAux.finish Z hs hk h b hu hd

end R3

end

/-!
Selecting the rows on which a truncated triple keeps its mass.
The dominating measure on a face is the true marginal, so no
extra shift budget is required in the lower estimate.
-/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3
open Params
namespace RowScreen

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : OptProblem I V} {p k : ℕ}

lemma update_avg (ν : I → Prob V) (i : I) (ξ : Prob V) (F : (I → V) → ℝ) :
    (Prob.pi (Function.update ν i ξ)).avg F =
      ξ.avg (fun z => (Prob.pi ν).avg (fun y => F (Function.update y i z))) := by
  let P := (Prob.pi ν).prod ξ
  let Q := (Prob.pi (Function.update ν i ξ)).prod (ν i)
  let sw (z : (I → V) × V) := (Function.update z.1 i z.2, z.1 i)
  have hi : Function.Involutive sw := by
    intro z
    simp [sw]
  let e := hi.toPerm
  have hw (z : (I → V) × V) : Q.w (e z) = P.w z := by
    change (∏ j, (Function.update ν i ξ j).w (Function.update z.1 i z.2 j)) *
      (ν i).w (z.1 i) = (∏ j, (ν j).w (z.1 j)) * ξ.w z.2
    rw [← mul_prod_erase _ _ (mem_univ i),
      ← mul_prod_erase _ (fun j => (ν j).w (z.1 j)) (mem_univ i)]
    have h : (∏ j ∈ univ.erase i, (Function.update ν i ξ j).w (Function.update z.1 i z.2 j))
        = ∏ j ∈ univ.erase i, (ν j).w (z.1 j) := by
      apply prod_congr rfl
      intro j hj
      simp [Function.update_of_ne (mem_erase.mp hj).1]
    rw [h, Function.update_self, Function.update_self]
    ring
  calc
    _ = Q.avg (fun z => F z.1) := by
      dsimp only [Q]
      rw [Prob.avg_prod]
      simp only [Prob.avg_const]
    _ = P.avg (fun z => F (e z).1) := by
      simpa only [Prob.avg, hw] using (Equiv.sum_comp e (fun z => Q.w z * F z.1)).symm
    _ = _ := by
      dsimp only [P]
      rw [Prob.avg_prod,Prob.avg_comm]
      rfl

lemma rows (ν : I → Prob V) (i : I) (F : (I → V) → ℝ) :
    (Prob.pi ν).avg F =
      (ν i).avg (fun z => (Prob.pi ν).avg (fun y => F (Function.update y i z))) := by
  simpa only [Function.update_eq_self] using update_avg ν i (ν i) F

lemma mass_not (P : Prob V) (S : V → Prop) :
    P.mass (fun x => ¬ S x) + P.mass S = 1 := by
  rw [Prob.mass, Prob.mass, ← P.avg_add]
  apply Eq.trans _ P.avg_one
  exact Opt.avg_eq fun x _ => by by_cases h : S x <;> simp [h]

lemma mass_bad {P : Prob V} (S : V → Prop) (g : V → ℝ) (r : ℝ)
    (h : ∀ z, ¬S z → g z ≤ r) :
    P.avg g ≤ P.avg (fun z => if S z then g z else 0) + r*P.mass (fun z => ¬S z) := by
  rw [Prob.mass, ← P.avg_const_mul, ← P.avg_add]
  apply P.avg_mono
  intro z
  by_cases h₁ : S z
  · simp [h₁]
  · simpa [h₁] using h z h₁

lemma union (P : Prob V) {α : Type} (s : Finset α) (A : α → V → Prop) :
    P.mass (fun z => ¬∀ i ∈ s, A i z) ≤ ∑ i ∈ s, P.mass (fun z => ¬ A i z) := by
  simp only [Prob.mass]
  rw [← Prob.avg_sum]
  apply P.avg_mono
  intro z
  let g := fun i => @ite ℝ (¬ A i z) (Classical.propDecidable _) 1 0
  have hu (i : α) (_ : i ∈ s) : (0:ℝ) ≤ g i := by
    unfold g
    split <;> norm_num
  split
  next h =>
    push Not at h
    obtain ⟨i,hi,hn⟩ := h
    have hg : 1 ≤ g i := by simp [g,hn]
    exact hg.trans (single_le_sum hu hi)
  next => exact sum_nonneg hu

variable (Z : OptResult A)

def test (D : ℝ) (f : Finset I) (x : I → V) :=
  kg Z.K f x * Z.F D f x

def row (D : ℝ) (i : I) (f : Finset I) (z : V) :=
  (Prob.pi Z.ν).avg (fun x => test Z D f (Function.update x i z))

lemma row_major (D : ℝ) (i : I) (f : Finset I) (hf : f ∈ A.faces) (hi : i ∈ f)
    (S : V → Prop) :
    (Z.ν i).avg (fun z => if S z then row Z D i f z else 0) ≤ (Z.Q.marg i).mass S := by
  let φ := fun z => if S z then (1:ℝ) else 0
  have hφ : Depends f (fun x : I → V => φ (x i)) := fun x y h => congrArg φ (h i hi)
  have hn (x : I → V) : 0 ≤ φ (x i) := by unfold φ; split <;> norm_num
  have hh := Z.face_dom D f hf _ hφ hn
  rw [rows Z.ν i] at hh
  have he : Z.Q.avg (fun x => φ (x i)) = (Z.Q.marg i).mass S := by
    rw [Prob.marg,Prob.mass,Prob.avg_map]
  rw [he] at hh
  apply le_trans _ hh
  apply Z.ν i |>.avg_mono
  intro z
  by_cases h : S z <;> simp [φ,h,row,test,Prob.avg_zero]

lemma mass_refresh (i : I) (S : V → Prop) :
    (Z.Q.marg i).mass S ≤ (Z.ν i).mass S + A.γ := by
  have hm : (Z.ν i).mass S =
      (1-A.γ)*(Z.Q.marg i).mass S + A.γ*(A.π i).mass S := by
    simp only [Prob.mass, Prob.avg,OptResult.ν,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  rw [hm]
  linarith only [mul_nonneg Z.good.refresh_rate.1.le ((A.π i).mass_nonneg S),
    mul_le_of_le_one_right Z.good.refresh_rate.1.le ((Z.Q.marg i).mass_le_one S)]

lemma row_const (D : ℝ) (i : I) (f : Finset I) (hi : i ∉ f) (z : V) :
    row Z D i f z = (Prob.pi Z.ν).avg (test Z D f) := by
  apply Opt.avg_eq
  intro x _
  exact Z.face_density_dep D f _ _ (fun j hj =>
    Function.update_of_ne (by rintro rfl; exact hi hj) _ _)

private lemma row_good {d ε : ℝ} (hd : 0 < d) (he : ε ≤ d)
    (hγ : A.γ ≤ ε) (D : ℝ) (i : I) (f : Finset I) (hf : f ∈ A.faces)
    (hm : 1-ε ≤ (Prob.pi Z.ν).avg (test Z D f)) :
    (Z.ν i).mass (fun z => ¬ 1-d ≤ row Z D i f z) ≤ (2*ε)/d := by
  let S := fun z => 1-d ≤ row Z D i f z
  have hoff : 0 ≤ ε := Z.good.refresh_rate.1.le.trans hγ
  change (Z.ν i).mass (fun z => ¬ S z) ≤ _
  by_cases hi : i ∈ f
  · rw [rows Z.ν i] at hm
    have h₁ : 1-ε ≤ (Z.ν i).avg (row Z D i f) := hm
    have h₂ := h₁.trans (mass_bad S _ (1-d) (fun _ h => (not_le.mp h).le))
    have h₃ := (row_major Z D i f hf hi S).trans (mass_refresh Z i S)
    rw [le_div_iff₀ hd]
    linarith only [h₂,h₃,hγ,mass_not (Z.ν i) S]
  · have hS : ∀ z, S z := by
      intro z
      unfold S
      rw [row_const Z D i f hi z]
      linarith
    apply le_trans _ (div_nonneg (by positivity : 0 ≤ 2*ε) hd.le)
    apply Prob.avg_le
    intro z
    simp [hS z]

include Z in
lemma faces_card : (A.faces.card : ℝ) ≤ (A.t:ℝ)^3 := by
  have hn : (A.faces.card : ℕ) ≤ A.t^3 := by
    apply le_trans (Finset.card_filter_le _ _)
    rw [triples,card_powersetCard,card_univ]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.le_of_succ_le Z.good.size) _)
  exact_mod_cast hn

end RowScreen

open RowScreen in
theorem opt_screen_at : ∀ᶠ p : ℕ in atTop, OptScreenAt p := by
  filter_upwards [eventually_ge_atTop 1, sc_absorb (by decide : 40 < 50) 4 5]
    with p hp hscale I V _ _ _ _ k _ _ A Z h _ _ hl i
  have h₁ := sc_pos p 40
  have h₂ := sc_pos p 50
  have hd : 0 < delta p := inv_pos.mpr h₁
  have hε : (sc p 50)⁻¹ ≤ delta p :=
    inv_anti₀ h₁ (sc_mono hp (by decide : 40 ≤ 50))
  have hη : eta p ≤ (sc p 50)⁻¹ := by
    rw [eta,Real.exp_neg]
    exact inv_anti₀ h₂ ((sc_mono hp (by decide : 50 ≤ 740)).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))
  have hγ : A.γ ≤ (sc p 50)⁻¹ := by
    rw [h.ref, Params.refresh]
    refine le_trans ?_ hη
    have hu := hη.trans (inv_le_one_of_one_le₀ (sc_one _ _))
    simpa [eta] using pow_le_pow_of_le_one (Real.exp_pos _).le hu (by decide : 1 ≤ 3)
  let ok := fun f z => 1 - delta p ≤ row Z (energy p k) i f z
  let good := fun z => ∀ f ∈ A.faces, ok f z
  have bad : (Z.ν i).mass (fun z => ¬ good z) ≤ delta p / 2 := by
    apply (RowScreen.union (Z.ν i) A.faces ok).trans
    apply (sum_le_sum (fun f hf =>
      row_good Z hd hε hγ (energy p k) i f hf (hl f hf))).trans
    rw [sum_const,nsmul_eq_mul]
    have hu : (A.faces.card:ℝ) ≤ sc p 40^3 := by
      have H := faces_card Z
      rw [h.sz,t_cast] at H
      exact H.trans (pow_le_pow_left₀ (sc_pos p 3).le (sc_mono hp (by decide : 3 ≤ 40)) 3)
    apply (mul_le_mul_of_nonneg_right hu (by positivity :
      0 ≤ (2*(sc p 50)⁻¹)/delta p)).trans
    unfold delta
    field_simp
    linarith only [hscale]
  refine ⟨good, by linarith only [bad,mass_not (Z.ν i) good], ?_⟩
  intro ξ hξ f hf
  rw [update_avg Z.ν i ξ]
  apply le_trans (ξ.avg_const (1-delta p)).symm.le
  exact ξ.avg_mono_w (fun z hz => hξ z hz f hf)

end R3

end

/-! Screening only the row totals of the positive error measure. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.FaceTest
open Opt Params

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : OptProblem I V} {p : ℕ} {Z : OptResult A}

def excess (p : ℕ) (Z : OptResult A) (x : I → V) : ℝ :=
  max (Z.W.w x - ((1+optPrec p A)*(Prob.pi Z.ν).w x * mulF Z.K A.edges x)) 0

lemma ex_pos (p : ℕ) (Z : OptResult A) (x : I → V) : 0 ≤ excess p Z x :=
  le_max_right .. 

lemma ex_sum (h : OptUpper p Z) : ∑ x, excess p Z x ≤ Real.exp (-sc p 720) := by
  let g (x : I → V) := if 0 < excess p Z x then (1:ℝ) else 0
  have hh := h g (by intro x; unfold g; split <;> norm_num)
  apply le_trans _ (sub_le_iff_le_add'.mpr hh)
  unfold Prob.avg
  rw [mul_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro x _
  by_cases hx : 0 < excess p Z x
  · simp only [g,ite_eq_left hx,mul_one]
    unfold excess at *
    have ht := (lt_max_iff.mp hx).resolve_right (lt_irrefl _)
    rw [max_eq_left ht.le]
    exact le_of_eq (by ring)
  · simp only [g,ite_eq_right hx,mul_zero,sub_zero]
    exact le_of_not_gt hx

def exRow (p : ℕ) (Z : OptResult A) (i : I) (y : V) : ℝ :=
  ∑ x : I → V, if x i = y then excess p Z x else 0

lemma row_sum (p : ℕ) (Z : OptResult A) (i : I) (r : V → ℝ) :
    ∑ y, exRow p Z i y * r y = ∑ x : I → V, excess p Z x * r (x i) := by
  simp only [exRow,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

def screen (p : ℕ) (Z : OptResult A) (i : I) (y : V) : Prop :=
  exRow p Z i y ≤ Real.exp (-sc p 715) * (Z.ν i).w y

lemma screen_mass (h : OptUpper p Z) (i : I)
    (hd : Real.exp (-sc p 720) ≤ Real.exp (-sc p 715) * (delta p / 2)) :
    1 - delta p / 2 ≤ (Z.ν i).mass (screen p Z i) := by
  apply sub_le_comm.mp
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-sc p 715))
  have ht := row_sum p Z i (fun _ => 1)
  simp only [mul_one] at ht
  apply le_trans _ (ht.le.trans ((ex_sum h).trans hd))
  rw [← (Z.ν i).total, Prob.mass,Prob.avg,← sum_sub_distrib,mul_sum]
  apply sum_le_sum
  intro y _
  by_cases hy : screen p Z i y
  · simp only [ite_eq_left hy,mul_one,sub_self,mul_zero]
    exact sum_nonneg fun x _ => by split; exact ex_pos _ _ _; exact le_rfl
  · rw [ite_eq_right hy,mul_zero,sub_zero]
    exact (lt_of_not_ge hy).le

structure Shift (p : ℕ) (Z : OptResult A) (i : I) (ξ : Prob V) (L : ℝ) (r : V → ℝ) : Prop where
  nn : ∀ y, 0 ≤ r y
  ub : ∀ y, r y ≤ Real.exp L
  eq : ∀ y, (Z.ν i).w y * r y = ξ.w y
  error : ∑ x, excess p Z x * r (x i) ≤ Real.exp (-sc p 715)

variable {i : I} {ξ : Prob V} {L : ℝ} {r : V → ℝ}

lemma no_shift (h : OptUpper p Z) (hp : 1 ≤ p) (i : I) :
    Shift p Z i (Z.ν i) 0 (fun _ => 1) := by
  refine ⟨fun _ => zero_le_one,fun _ => by simp,fun _ => mul_one _,?_⟩
  simp only [mul_one]
  exact (ex_sum h).trans (Real.exp_le_exp.mpr (neg_le_neg (sc_mono hp (by decide))))

lemma screen_shift (h : ξ.dom L (Z.ν i))
    (hs : ∀ y, 0 < ξ.w y → screen p Z i y) :
    Shift p Z i ξ L (fun y => ξ.w y / (Z.ν i).w y) := by
  have he (y : V) : (Z.ν i).w y * (ξ.w y / (Z.ν i).w y) = ξ.w y := by
    rcases (ξ.nn y).eq_or_lt with hy|hy
    · simp [← hy]
    exact mul_div_cancel₀ _ (pos_of_mul_pos_right (hy.trans_le (h y))
      (Real.exp_pos _).le).ne'
  refine ⟨fun y => div_nonneg (ξ.nn y) ((Z.ν i).nn y),
    fun y => div_le_of_le_mul₀ ((Z.ν i).nn _) (Real.exp_pos _).le (h y),he,?_⟩
  rw [← row_sum p Z i (fun y => ξ.w y / (Z.ν i).w y)]
  calc
    _ ≤ ∑ y, Real.exp (-sc p 715) * ξ.w y := by
      apply sum_le_sum
      intro y _
      rcases (ξ.nn y).eq_or_lt with hy|hy
      · simp [← hy]
      apply (mul_le_mul_of_nonneg_right (hs y hy)
        (div_nonneg (ξ.nn y) ((Z.ν i).nn y))).trans_eq
      rw [mul_assoc,he]
    _ = _ := by rw [← mul_sum,ξ.total,mul_one]

lemma Shift.dom (h : Shift p Z i ξ L r) : ξ.dom L (Z.ν i) := by
  intro y
  rw [← h.eq, mul_comm (Real.exp L)]
  exact mul_le_mul_of_nonneg_left (h.ub y) ((Z.ν i).nn y)

lemma Shift.pi (h : Shift p Z i ξ L r) (x : I → V) :
    (Prob.pi (Function.update Z.ν i ξ)).w x = (Prob.pi Z.ν).w x * r (x i) := by
  simp only [Prob.pi]
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ (fun j => (Z.ν j).w (x j))
    (mem_univ i), Function.update_self, mul_right_comm _ _ (r (x i)),h.eq]
  congr 1
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

lemma Shift.avg (h : Shift p Z i ξ L r) (g : (I → V) → ℝ) :
    (Prob.pi (Function.update Z.ν i ξ)).avg g =
      (Prob.pi Z.ν).avg (fun x => r (x i) * g x) := by
  simp only [Prob.avg,h.pi,mul_assoc]

lemma Shift.upper (h : Shift p Z i ξ L r) (g : (I → V) → ℝ) (hg : Mask g) :
    Z.W.avg (fun x => r (x i) * g x) ≤
      (1 + optPrec p A) * (Prob.pi (Function.update Z.ν i ξ)).avg
        (fun x => mulF Z.K A.edges x * g x) + Real.exp (-sc p 715) := by
  apply le_trans _ (add_le_add_right h.error _)
  rw [h.avg]
  unfold Prob.avg
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have hh : Z.W.w x ≤ (1+optPrec p A)*(Prob.pi Z.ν).w x * mulF Z.K A.edges x +
      excess p Z x := sub_le_iff_le_add'.mp (le_max_left ..)
  apply (mul_le_mul_of_nonneg_right hh (mul_nonneg (h.nn _) (hg x).1)).trans
  rw [add_mul,mul_left_comm (excess p Z x), ← mul_assoc (r (x i))]
  apply add_le_add
  · exact le_of_eq (by ring)
  rw [mul_comm (r (x i))]
  exact mul_le_of_le_one_right (mul_nonneg (ex_pos _ _ _) (h.nn _)) (hg x).2

end R3.FaceTest

end

/-! Quantitative exchange of a star for one, for arbitrary root masks.
The star estimate is used at two different tolerances, both inverse
polynomial in the multiplier parameter alone. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Fitting

variable {m M : ℝ}

lemma Scale.coarse (s : Scale m M) : 1000 ≤ M := by
  have hu := s.pw (by decide : 2 ≤ 500)
  nlinarith [s.big]

lemma Scale.ExpCost (s : Scale m M) {i j k : ℕ} (_hk : 1 ≤ k) (hi : i ≤ k) (hj : k < j) :
    Real.exp (M^i) * Real.exp (-(M^j)) ≤ Real.exp (-(M^k)) := by
  rw [← Real.exp_add,Real.exp_le_exp]
  have h := s.large_pow hj (by norm_num : (2:ℝ) ≤ 100)
  linarith only [pow_le_pow_right₀ s.Mo hi,h]

lemma Scale.star_precision (s : Scale m M) {n : ℕ} (hs : (n:ℝ) ≤ M)
    {b : ℝ} (hb : (m^140)⁻¹ ≤ b) :
    (100*((n:ℝ)+M+M^20+1/b))^6 ≤ M^160 := by
  have hp := s.mp
  have hq := s.Mp
  have hi : 1/b ≤ M := by
    rw [one_div]
    have h := inv_anti₀ (by positivity : 0 < (m^140)⁻¹) hb
    rw [inv_inv] at h
    exact h.trans (s.pw (by decide))
  have hh := le_self_pow₀ s.Mo (by decide : (20:ℕ) ≠ 0)
  have h1 : 100*((n:ℝ)+M+M^20+1/b) ≤ M^21 := by
    rw [pow_succ]
    linarith only [hs,hi,hh,mul_le_mul_of_nonneg_left s.coarse
      (by positivity : 0 ≤ M^20),show 0 ≤ M^20 by positivity]
  have hb' : 0 < b := lt_of_lt_of_le (by positivity) hb
  exact (pow_le_pow_left₀ (by positivity) h1 6).trans (by
    rw [← pow_mul];exact pow_le_pow_right₀ s.Mo (by decide))

lemma Scale.star_mult (s : Scale m M) {n : ℕ} (hn : 1 ≤ n)
    (hs : (n:ℝ) ≤ 2*m) {b : ℝ} (hb : (m^140)⁻¹ ≤ b) :
    (m^200)⁻¹ ≤ b/(100*(n:ℝ)) := by
  have hp := s.mp
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ hb
  calc
    _ ≤ (m^200)⁻¹ * (m^2*m) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hu : 200 ≤ m^2 := by nlinarith only [s.big]
      linarith only [hs,mul_le_mul_of_nonneg_right hu hp.le]
    _ = (m^197)⁻¹ := by field_simp
    _ ≤ _ := s.inv_le (by decide)

lemma Scale.star_loss (s : Scale m M) {n : ℕ} (hs : (n:ℝ) ≤ 2*m)
    {i : ℕ} : (10*(n:ℝ))^5 * (m^(i+10))⁻¹ ≤ (m^i)⁻¹ := by
  have hp := s.mp
  have h : 10*(n:ℝ) ≤ m^2 := by nlinarith [s.big]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 5)
    (by positivity : 0 ≤ (m^(i+10))⁻¹)).trans_eq ?_
  rw [pow_add,← pow_mul]
  norm_num
  field_simp

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {Q : Prob (I → V)} {O S : Finset I} {E A : Finset (Finset I)} {i : I}

def badStar (π : Prob V) (T : I → V → V → ℝ) (S : Finset I) (b : ℝ) (n : ℕ)
    (x : I → V) :=
  (∀ j ∈ S, 1-b ≤ π.avg (fun w => T j w (x j))) ∧
    (10*(n:ℝ))^5*b < |PairStar.Z π T S x-1|

lemma Setup.star_count (s : Setup Q O E m M) :
    ((Fintype.card I+1:ℕ):ℝ) ≤ 2*m := by
  push_cast
  linarith [s.size,s.big]

lemma Setup.star_test (s : Setup Q O E m M)
    (ha : A ⊆ E ∪ pairs O) (i : I) (π : Prob V) {b : ℝ}
    (hb : (m^140)⁻¹ ≤ b) (hb' : b ≤ 1/10)
    (hu : PairStar.Upper π Q.marg (row Q A i) ((m^200)⁻¹) (M^160)) :
    (independent Q).mass (badStar π (row Q A i) (leaves A i) b (Fintype.card I+1)) ≤
      Real.exp (-(M^20)) := by
  have hm := s.toScale
  have hp := hm.mp
  have hM := hm.Mp
  have hsize : ((Fintype.card I+1:ℕ):ℝ) ≤ M := by
    refine s.star_count.trans (le_trans ?_ (hm.pw (by decide : 2 ≤ 500)))
    nlinarith [s.big]
  exact pair_star π Q.marg (row Q A i) (leaves A i) (Fintype.card I+1)
    M (M^20) b ((m^200)⁻¹) (M^160) (by omega) (by omega) hm.Mo (one_le_pow₀ hm.Mo)
      (lt_of_lt_of_le (by positivity) hb) hb' (by positivity)
      (hm.star_mult (by omega) s.star_count hb) (hm.star_precision hsize hb)
      (s.row_cap ha i) hu

lemma Setup.star_test_exact (s : Setup Q O E m M)
    (ha : A ⊆ E ∪ pairs O) (i : I) :
    (independent Q).mass
      (badStar (Q.marg i) (row Q A i) (leaves A i) ((m^140)⁻¹) (Fintype.card I+1)) ≤
      Real.exp (-(M^20)) := by
  apply s.star_test ha i _ le_rfl ((s.toScale.inv_small (by decide)).trans (by norm_num))
  intro j u v hu hv
  refine (s.row_upper ha i j u v hu hv).trans (add_le_add le_rfl ?_)
  exact Real.exp_le_exp.mpr (neg_le_neg (pow_le_pow_right₀ s.toScale.Mo (by decide)))

lemma weighted_lower {α : Type} [Fintype α] (π : Prob α) {f w : α → ℝ}
    {a B : ℝ} (ha : a ≤ 1) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ B) (hf : ∀ x, 0 ≤ f x)
    (bad : α → Prop) (h : ∀ x, 0 < π.w x → ¬bad x → a ≤ f x) :
    a*π.avg w - B*π.mass bad ≤ π.avg (fun x => w x*f x) := by
  rw [Prob.mass,← Prob.avg_const_mul,← Prob.avg_const_mul,← Prob.avg_sub]
  apply π.avg_mono_w
  intro x hx
  by_cases hh : bad x
  · rw [ite_eq_left hh,mul_one]
    exact le_trans (sub_nonpos.mpr
      ((mul_le_of_le_one_left (hw x).1 ha).trans (hw x).2))
      (mul_nonneg (hw _).1 (hf _))
  rw [ite_eq_right hh,mul_zero,sub_zero,mul_comm]
  exact mul_le_mul_of_nonneg_left (h x hx hh) (hw x).1

omit [Fintype I] [DecidableEq I] in
lemma goodStar_lower {π : Prob V} {T : I → V → V → ℝ} {S : Finset I} {b c : ℝ}
    {n : ℕ} {x : I → V}
    (hdeg : ∀ j ∈ S, 1-b ≤ π.avg (fun w => T j w (x j)))
    (hb : ¬badStar π T S b n x) (hc : (10*(n:ℝ))^5*b ≤ c) :
    1-c ≤ PairStar.Z π T S x := by
  have h1 : |PairStar.Z π T S x -1| ≤ (10*(n:ℝ))^5*b :=
    le_of_not_gt (fun h => hb ⟨hdeg,h⟩)
  linarith only [(abs_le.mp (h1.trans hc)).1]

lemma Setup.drop_star (s : Setup Q O E m M) (ha : A ⊆ E ∪ pairs O)
    {f : (I → V) → ℝ} (hf : Depends S f) (hi : i ∉ S) (hm : Mask f) :
    (1-(m^130)⁻¹) * (independent Q).avg
      (fun x => mulF (kernel Q) (without A i) x * f x) - Real.exp (-(M^19)) ≤
    (independent Q).avg (fun x => mulF (kernel Q) A x * f x) := by
  let w := fun x => mulF (kernel Q) (without A i) x * f x
  let T := row Q A i
  have hu : (without A i).card ≤ A.card := card_filter_le _ _
  have hcap (x : I → V) : 0 ≤ w x ∧ w x ≤ Real.exp (M^2) := by
    have hn : 0 ≤ mulF (kernel Q) (without A i) x :=
      prod_nonneg (fun _ _ => Opt.kernel_nn _ _ _)
    refine ⟨mul_nonneg hn (hm x).1,(mul_le_of_le_one_right hn (hm x).2).trans ?_⟩
    calc
      _ ≤ ∏ _e ∈ without A i, Real.exp M :=
        Finset.prod_le_prod₀ (fun _ _ => Opt.kernel_nn _ _ _) (fun _ he =>
          ((s.kc _ (mem_insert_of_mem (ha (mem_filter.mp he).1))).2 x).2)
      _ = Real.exp (((without A i).card:ℝ)*M) := by rw [prod_const,Real.exp_nat_mul]
      _ ≤ _ := by
        rw [Real.exp_le_exp,sq]
        exact mul_le_mul_of_nonneg_right
          (((Nat.cast_le.mpr hu).trans (s.num_le ha)).trans (s.toScale.pw (by decide)))
          s.toScale.Mp.le
  have hnn (x) : 0 ≤ PairStar.Z (Q.marg i) T (leaves A i) x :=
    (Q.marg i).avg_nonneg fun w => prod_nonneg fun j _ => (s.row_cap ha i j w (x j)).1
  have hp := s.toScale.mp
  have h1 := s.star_test_exact ha i
  rw [s.row_integral ha hf hi]
  refine (sub_le_sub_left ((mul_le_mul_of_nonneg_left h1 (Real.exp_pos (M^2)).le).trans
    (s.toScale.ExpCost (by decide : 1 ≤ 19) (by decide) (by decide))) _).trans ?_
  refine weighted_lower (independent Q) (sub_le_self _ (by positivity)) hcap hnn
    (badStar (Q.marg i) (row Q A i) (leaves A i) ((m^140)⁻¹) (Fintype.card I+1)) ?_
  intro x hx hbad
  have hdeg (j) (_ : j ∈ leaves A i) :
      1-(m^140)⁻¹ ≤ (Q.marg i).avg (fun w => row Q A i j w (x j)) := by
    rw [s.degree ha i hx j]
    exact sub_le_self _ (by positivity)
  exact goodStar_lower (π := Q.marg i) (T := row Q A i) (x:=x)
    (S:=leaves A i) (b := (m^140)⁻¹) (n:=Fintype.card I+1)
    hdeg hbad (s.toScale.star_loss (i:=130) s.star_count)

end R3.Fitting

end

/-! Assemble the mean and mask estimates both at the original law and
on a common screen for changes of a single coordinate. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3
open Params

namespace OptResult
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : OptProblem I V} {p k : ℕ} (Z : OptResult A)

theorem bounded_faces (p k : ℕ) :
    BoundedFac (Z.F (energy p k)) A.faces (faceCap p k) := by
  intro f hf
  constructor
  · intro x y he
    have hΓ : Z.Γ f x = Z.Γ f y := by
      unfold Γ
      rw [Z.face_kg_dep f x y he]
      exact congrArg (· * kg Z.K f y) (prod_congr rfl fun i hi => congrArg (Z.ν i).w (he _ hi))
    rw [F,F,hΓ,Opt.within_dep Z.Q f x y he]
  · intro x
    have hΓ : 0 ≤ Z.Γ f x :=
      mul_nonneg (prod_nonneg fun i _ => (Z.ν i).nn _) (Z.kg_nonneg f x)
    rw [F, ite_eq_left hf]
    exact ⟨le_min (div_nonneg (Z.Q.mass_nonneg _) hΓ) (Real.exp_pos _).le,min_le_right _ _⟩

theorem mean_K (e : Finset I) (he : e ∈ A.edges) :
    (Prob.pi Z.ν).avg (Z.K e) = 1 := by
  simpa only [mul_one,Prob.avg_one] using Z.K_avg e he (fun _ => 1) (fun _ _ _ => rfl)

theorem mean_K_row (e : Finset I) (he : e ∈ A.edges) (i : I) (a : V)
    (ha : 0 < (Z.ν i).w a) :
    (Prob.pi Z.ν).avg (fun y => Z.K e (Function.update y i a)) = 1 := by
  by_cases hi : i ∈ e
  · have hc := (mem_powersetCard.mp (mem_filter.mp he).1).2
    have hp : ∃ j, i ≠ j ∧ e = {i,j} := by
      obtain ⟨j,l,hjl,rfl⟩ := card_eq_two.mp hc
      rcases (show i = j ∨ i = l by simpa using hi) with rfl | rfl
      · exact ⟨l,hjl,rfl⟩
      · exact ⟨j,hjl.symm,Finset.pair_comm _ _⟩
    obtain ⟨j,hij,rfl⟩ := hp
    let g := fun b => Z.K {i,j} (Function.update (fun _ => a) j b)
    have hg (y : I → V) : Z.K {i,j} (Function.update y i a) = g (y j) := by
      apply Z.K_dep
      intro l hl
      simp only [mem_insert, mem_singleton] at hl
      rcases hl with rfl | rfl <;> simp [hij,hij.symm]
    simp_rw [hg]
    rw [Prob.avg_pi_apply Z.ν j g]
    exact Z.K_degree i j hij he (fun _ => a) ha
  · apply Eq.trans _ (Z.mean_K e he)
    apply Opt.avg_eq
    exact fun y _ => Z.K_dep _ _ _ (fun j hj => Function.update_of_ne
      (show j ≠ i by intro h; exact hi (h ▸ hj)) _ _)

theorem mean_K_update (e : Finset I) (he : e ∈ A.edges) (i : I)
    {L : ℝ} {ξ : Prob V} (hξ : ξ.dom L (Z.ν i)) :
    (Prob.pi (Function.update Z.ν i ξ)).avg (Z.K e) = 1 := by
  rw [RowScreen.update_avg]
  apply Eq.trans _ ξ.avg_one
  apply Opt.avg_eq
  intro a ha
  have hv : 0 < (Z.ν i).w a := by
    by_contra! H
    have h := ha.trans_le (hξ a)
    exact h.not_ge (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le H)
  exact Z.mean_K_row e he i a hv

theorem check_shift (h : OptScaled p k Z) (b : OptBudget p k Z)
    (i : I) (L : ℝ) (hL : 0 ≤ L) (hl : A.α i * L ≤ 1 / vbase p ^ 2)
    (ξ : Prob V) (hξ : ξ.dom L (Z.ν i))
    (hu : OptFaceUpper p k Z (Function.update Z.ν i ξ))
    (hd : OptFaceLower p k Z (Function.update Z.ν i ξ) (delta p)) :
    OptTests p k Z (Function.update Z.ν i ξ) := by
  have hp : optPrec p A ≤ delta p := by
    unfold optPrec delta
    split
    · exact inv_anti₀ (sc_pos _ _) (sc_mono b.hP (by decide))
    · exact inv_anti₀ (sc_pos _ _) (sc_mono b.hP (by decide))
  have hr : (sc p 50)⁻¹ ≤ delta p :=
    inv_anti₀ (sc_pos _ _) (sc_mono b.hP (by decide : 40 ≤ 50))
  refine ⟨?_,?_,fun e he => Z.mean_K_update e he i hξ,hd⟩
  · intro e he f hf
    apply (Z.full_shift h b e he i L hL hl ξ hξ f hf).trans
    exact add_le_add (mul_le_mul_of_nonneg_right (add_le_add_right (b.tol_prec.trans hp) _)
      (prod_nonneg fun j hj => Prob.avg_nonneg _ (fun x => (hf j hj x).1)))
      (Real.exp_le_exp.mpr (neg_le_neg (sc_mono b.hP (by decide : 710 ≤ 780))))
  · intro f hf u w h₁ h₂
    apply (hu f hf u w h₁ h₂).trans
    apply add_le_add_left
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_right (add_le_add_right hr _)
    apply Prob.avg_nonneg
    intro x
    exact mul_nonneg (mul_nonneg (Z.kg_nonneg f x)
      (prod_nonneg fun j hj => (h₁ j hj _).1))
      (prod_nonneg fun e he => ((h₂ e he).2 x).1)

end OptResult

private lemma intersect_screen {V : Type} [Fintype V] (μ : Prob V)
    {S T : V → Prop} {d : ℝ}
    (hS : 1 - d/2 ≤ μ.mass S) (hT : 1 - d/2 ≤ μ.mass T) :
    1-d ≤ μ.mass (fun x => S x ∧ T x) := by
  have h : μ.mass S + μ.mass T ≤ μ.mass (fun x => S x ∧ T x) + 1 := by
    rw [Prob.mass,Prob.mass,Prob.mass,← μ.avg_add]
    apply le_trans _ (add_le_add_right μ.avg_one.le _)
    rw [← μ.avg_add]
    apply μ.avg_mono
    intro x
    by_cases a : S x <;> by_cases b : T x <;> simp [a,b]
  linarith

theorem opt_tests_at : ∀ᶠ p : ℕ in atTop, OptTestsAt p := by
  filter_upwards [opt_screen_at] with p hscreen hfu hlow I V _ _ _ _ k hk hkp A Z h b hU
  obtain ⟨hf,hs⟩ := hfu I V k hk hkp A Z h b hU
  have hl := hlow I V k hk hkp A Z h b hU Z.d_moment
  have hw := hscreen I V k hk hkp A Z h b hf hl
  refine ⟨Z.bounded_faces p k,?_,?_⟩
  · have hr : (sc p 50)⁻¹ ≤ delta p :=
      inv_anti₀ (sc_pos _ _) (sc_mono b.hP (by decide : 40 ≤ 50))
    have hm : OptFaceLower p k Z Z.ν (delta p) :=
      fun f hmem => (sub_le_sub_left hr _).trans (hl f hmem)
    obtain ⟨i,_⟩ := Finset.card_pos.mp ((by decide : 0 < 2).trans_le Z.good.futures)
    have hξ : (Z.ν i).dom 0 (Z.ν i) := by intro x; simp
    have hh := Z.check_shift h b i 0 le_rfl
      (by rw [mul_zero]; exact div_nonneg zero_le_one (sq_nonneg _)) (Z.ν i) hξ
    simpa only [Function.update_eq_self] using
      hh (by rw [Function.update_eq_self]; exact hf) (by rw [Function.update_eq_self]; exact hm)
  · intro i L hL hi
    obtain ⟨S,hS,h₁⟩ := hs i L hL hi
    obtain ⟨T,hT,h₂⟩ := hw i
    refine ⟨fun x => S x ∧ T x,intersect_screen _ hS hT,?_⟩
    intro ξ hξ hx
    exact Z.check_shift h b i L hL hi ξ hξ
      (h₁ ξ hξ fun x h => (hx x h).1) (h₂ ξ fun x h => (hx x h).2)

end R3

end

/-! Margins for a single change of law before the upper test for triples. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.FaceTest
open Opt Params

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : OptProblem I V} {p k : ℕ} {Z : OptResult A}

def tol (p : ℕ) : ℝ := (sc p 54)⁻¹
def err (p : ℕ) : ℝ := Real.exp (-sc p 715)

lemma tol_pos (p : ℕ) : 0 < tol p := inv_pos.mpr (sc_pos _ _)
lemma err_pos (p : ℕ) : 0 < err p := Real.exp_pos _

structure Margins (p : ℕ) : Prop where
  hp : 1 ≤ p
  half : tol p ≤ 1/10
  cube : (1+tol p)^3 ≤ 1+(sc p 50)⁻¹
  price : 20 * beta p * middle p ≤ tol p / 2
  edges : (sc p 3)^2 * (sc p 90)⁻¹ ≤ tol p / 2
  loss : (sc p 3)^2 + (sc p 3)^2 * cap p + sc p 715 ≤ sc p 780
  discard : Real.exp (-sc p 720) ≤ err p * (delta p / 2)
  sharpCost : 10*err p ≤ Real.exp (-sharp p)

theorem margins : ∀ᶠ p : ℕ in atTop, Margins p := by
  filter_upwards [eventually_ge_atTop 1, sc_large (by decide : 1 ≤ 54) 10,
    sc_absorb_one (by decide : 50 < 54) 4, sc_absorb (by decide : 60 < 80) 40 2,
    sc_absorb (by decide : 54 < 90) 2 3, sc_absorb (by decide : 715 < 780) 3 3,
    sc_absorb_one (by decide : 715 < 720) 3, sc_absorb_one (by decide : 710 < 715) 11]
    with p hp ht hc hm he hl hd hs
  have h₀ := tol_pos p
  have h₁ : tol p ≤ 1/10 := by
    rw [tol, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) ht
  have h₂ := sc_pos p 54
  have h₃ := sc_pos p 715
  have h₄ := sc_pos p 50
  refine ⟨hp,h₁,?_,?_,?_,?_,?_,?_⟩
  · have hc' : 4*tol p ≤ (sc p 50)⁻¹ := by
      unfold tol
      field_simp
      linarith
    have h₅ := mul_le_mul_of_nonneg_right h₁ h₀.le
    have h₆ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg (tol p))
    nlinarith only [hc',h₅,h₆,h₀]
  · have h₅ := sc_pos p 80
    unfold beta middle tol
    field_simp
    nlinarith only [hm,mul_le_mul_of_nonneg_right (sc_mono hp (by decide : 54 ≤ 60))
      (sc_pos p 60).le]
  · have h₅ := sc_pos p 90
    unfold tol
    field_simp
    have h₆ := pow_le_pow_left₀ (sc_pos p 3).le (sc_mono hp (by decide : 3 ≤ 54)) 2
    nlinarith only [he,mul_le_mul_of_nonneg_right h₆ h₂.le]
  · have h₅ := pow_le_pow_left₀ (sc_pos p 3).le (sc_mono hp (by decide : 3 ≤ 715)) 2
    have h₆ : cap p ≤ sc p 715 := sc_mono hp (by decide)
    have h₇ := pow_le_pow_right₀ (sc_one p 715) (by decide : 2 ≤ 3)
    have h₈ := pow_le_pow_right₀ (sc_one p 715) (by decide : 1 ≤ 3)
    rw [pow_one] at h₈
    nlinarith only [h₈,h₇,h₅,hl,mul_le_mul h₅ h₆ (sc_pos p 400).le (sq_nonneg _)]
  · have h₅ := sc_pos p 40
    unfold err delta
    rw [← div_le_iff₀' (Real.exp_pos _),← Real.exp_sub,show -sc p 720 - -sc p 715 =
      -(sc p 720 - sc p 715) by ring,Real.exp_neg]
    have ha : 2*sc p 40 ≤ Real.exp (sc p 720 - sc p 715) := by
      linarith only [hd,sc_mono hp (by decide : 40 ≤ 715),Real.add_one_le_exp (sc p 720-sc p 715)]
    field_simp
    linarith
  · unfold err sharp
    rw [← le_div_iff₀ (Real.exp_pos _),← Real.exp_sub]
    linarith only [hs,sc_one p 710,Real.add_one_le_exp (-sc p 710 - -sc p 715)]

lemma Margins.small (m : Margins p) {x : ℝ} (h : x ≤ tol p / 2) :
    Real.exp x ≤ 1+tol p := by
  have hp := tol_pos p
  have hh := (Real.exp_le_exp.mpr h).trans
    (Real.exp_bound_div_one_sub_of_interval (by positivity) (by linarith [m.half]))
  exact hh.trans ((div_le_iff₀ (by linarith [m.half])).mpr
    (by nlinarith [m.half]))

lemma prec (hp : 1 ≤ p) (A : OptProblem I V) : optPrec p A ≤ (sc p 90)⁻¹ := by
  unfold optPrec
  split
  · exact (inv_le_inv₀ (sc_pos _ _) (sc_pos _ _)).mpr (sc_mono hp (by decide))
  exact le_rfl

lemma Margins.coeff (m : Margins p) (A : OptProblem I V) : optPrec p A ≤ tol p :=
  (prec m.hp A).trans ((inv_le_inv₀ (sc_pos _ _) (sc_pos _ _)).mpr
    (sc_mono m.hp (by decide)))

lemma Margins.fee (m : Margins p) (h : OptScaled p k Z) (b : OptBudget p k Z)
    (E : Finset (Finset I)) (he : E ⊆ A.edges) :
    (1+optTol p A)^E.card ≤ 1+tol p ∧
    (E.card:ℝ)*Real.exp ((A.edges.card:ℝ)*cap p - sc p 780) ≤ err p := by
  have ht : (A.edges.card:ℝ) ≤ sc p 3 ^ 2 := by
    have hh := edge_card A Z.good
    rwa [h.sz,t_cast] at hh
  have hc : (E.card:ℝ) ≤ sc p 3 ^ 2 :=
    (show (E.card:ℝ) ≤ A.edges.card by exact_mod_cast card_le_card he).trans ht
  constructor
  · have h₀ := b.tol_small.1
    apply (pow_le_pow_left₀ (by positivity : 0 ≤ 1+optTol p A)
      ((add_comm ..).le.trans (Real.add_one_le_exp _)) E.card).trans
    rw [← Real.exp_nat_mul]
    exact m.small ((mul_le_mul hc (b.tol_prec.trans (prec m.hp A)) h₀.le (sq_nonneg _)).trans m.edges)
  · apply (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp (E.card:ℝ))) (Real.exp_pos _).le).trans
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_right ht (show 0 ≤ cap p from (sc_pos p 400).le)
    linarith only [hc, m.loss, hh]

def slack (A : OptProblem I V) : ℝ := 1 - (1-A.β)*(1-A.η)

structure Costs (p : ℕ) (A : OptProblem I V) : Prop where
  positive : 0 ≤ slack A
  small : slack A ≤ 2*A.β
  singleton : ∀ j, A.β-A.α j ≤ slack A
  loss : ∀ j, (slack A - (A.β-A.α j))*sc p 715 ≤ A.β
  shift : ∀ i L, 0 ≤ L → A.α i * L ≤ 1 / vbase p ^ 2 →
    (slack A - (A.β-A.α i))*L ≤ 2*A.β
  perturb : A.u₀ ≤ A.β
  refresh : A.γ ≤ A.β

lemma costs (h : OptScaled p k Z) (b : OptBudget p k Z) (i : I) : Costs p A := by
  have hb := Z.good.beta
  have ha := Z.good.eta.1
  have hη := (b.eta_small i).trans (Z.good.small i).2.le
  have hl : A.β ≤ slack A := by unfold slack; nlinarith
  have hu : slack A ≤ A.β + A.η := by unfold slack; nlinarith
  have hp : (sc p 90)⁻¹ ≤ A.β := by
    rw [h.be]
    exact (inv_le_inv₀ (sc_pos _ _) (sc_pos _ _)).mpr (sc_mono b.hP (by decide))
  have hq := (prec b.hP A).trans hp
  have hy : 2*(alphaPacket p + A.η)*(10*sc p 780+1) ≤ A.β ∧ A.u₀ ≤ A.β := by
    have hm : 0 ≤ alphaPacket p + A.η := by linarith [h.hi i, (Z.good.small i).1]
    have hn := mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) hm
    have ht := sc_pos p 780
    have hz := mul_nonneg hn (show 0 ≤ 10*sc p 780+1 by positivity)
    constructor <;> linarith only [b.raw,hz,Z.u₀_nn,ha,
      mul_le_mul_of_nonneg_left b.tol_small.2 hb.1.le,hb.1,
      div_nonneg (by norm_num : (0:ℝ) ≤ 2) (sc_pos p 710).le]
  refine ⟨hb.1.le.trans hl,by linarith,fun j => by linarith [(Z.good.small j).1],?_,?_,hy.2,?_⟩
  · intro j
    apply le_trans _ hy.1
    refine mul_le_mul ?_ ?_ (sc_pos p 715).le ?_
    · linarith [h.hi j,(Z.good.small j).1]
    · linarith only [sc_mono b.hP (by decide : 715 ≤ 780), sc_pos p 780]
    linarith [h.hi j,(Z.good.small j).1]
  · intro j L hL hL'
    have ht : 1/sc p 710 ≤ A.β := by
      rw [one_div,h.be]
      exact (inv_le_inv₀ (sc_pos _ _) (sc_pos _ _)).mpr (sc_mono b.hP (by decide))
    have hr := (hL'.trans b.shift).trans ht
    linarith only [hr,mul_le_mul_of_nonneg_right
      (by linarith [b.eta_small j] : slack A - (A.β-A.α j) ≤ 2*A.α j) hL]
  · have hc : 1 ≤ 100*((t p:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) (t p)]
    have hz := add_nonneg b.slack_small.1.le Z.good.refresh_rate.1.le
    exact (le_add_of_nonneg_left b.slack_small.1.le).trans
      ((le_mul_of_one_le_left hz hc).trans (b.credit.trans hq))

end R3.FaceTest

end

/-! Rooted graph lower estimates, using elimination of nonroot vertices.
See §§2–3 of the manuscript submitted by Ryan Alweiss, Hexagon 2612.02598v2. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Fitting
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {Q : Prob (I → V)} {O S : Finset I} {E A : Finset (Finset I)}
  {m M : ℝ} {f : (I → V) → ℝ}

private lemma eliminate_step {x y z a d e k : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hd : 0 ≤ d) (hk : d+1 ≤ k)
    (he : 0 ≤ e) (hz : 0 ≤ z) (h1 : (1-a)*y-e ≤ x) (h2 : (1-d*a)*z-d*e ≤ y) :
    (1-k*a)*z-k*e ≤ x := by
  have h0 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr ha')
  have h3 := mul_nonneg (mul_nonneg hd (sq_nonneg a)) hz
  have h4 := mul_nonneg (mul_nonneg hd ha) he
  have h5 := mul_le_mul_of_nonneg_right hk (mul_nonneg ha hz)
  have h6 := mul_le_mul_of_nonneg_right hk he
  linarith only [h0,h1,h3,h4,h5,h6]

lemma Setup.rooted_steps (s : Setup Q O E m M) (hf : Depends S f) (hm : Mask f)
    (ha : A ⊆ E ∪ pairs O) (hr : ∀ e ∈ A, ¬e ⊆ S) :
    (1-A.card*(m^130)⁻¹)*(independent Q).avg f - A.card*Real.exp (-(M^19)) ≤
      (independent Q).avg (fun x => mulF (kernel Q) A x * f x) := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl|⟨e,he⟩
    · simp [mulF]
    have hi := hr e he
    rw [Finset.subset_iff] at hi
    push Not at hi
    obtain ⟨i,hi,his⟩ := hi
    have hsub : without A i ⊂ A := ⟨filter_subset _ _,fun h =>
      (mem_filter.mp (h he)).2 hi⟩
    have hc : ((without A i).card:ℝ)+1 ≤ A.card := by
      exact_mod_cast (show (without A i).card+1 ≤ A.card from card_lt_card hsub)
    have hp := s.toScale.mp
    have h1 := s.drop_star ha hf his hm
    have h2 := ih _ hsub (hsub.1.trans ha) (fun e he => hr e (hsub.1 he))
    exact eliminate_step (by positivity) ((s.toScale.inv_small (by decide)).trans (by norm_num))
      (Nat.cast_nonneg _) hc (by positivity) ((independent Q).avg_nonneg fun x => (hm x).1) h1 h2

lemma Setup.rooted (s : Setup Q O E m M) (hf : Depends S f) (hm : Mask f)
    (ha : A ⊆ E ∪ pairs O) (hr : ∀ e ∈ A, ¬e ⊆ S) :
    (1-(m^120)⁻¹)*(independent Q).avg f - Real.exp (-(M^18)) ≤
      (independent Q).avg (fun x => mulF (kernel Q) A x * f x) := by
  have hcard := s.num_le ha
  have hp := s.toScale.mp
  have h1 : (A.card:ℝ)*(m^130)⁻¹ ≤ (m^120)⁻¹ := by
    calc
      _ ≤ m^2 * (m^130)⁻¹ := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (m^128)⁻¹ := by field_simp
      _ ≤ _ := s.toScale.inv_le (by decide)
  have h2 := s.toScale.exp_shrink (by decide : 1 ≤ 18) (by decide : 18 < 19)
    (hcard.trans (s.toScale.pw (by decide)))
  exact (sub_le_sub (mul_le_mul_of_nonneg_right (sub_le_sub_left h1 1)
    ((independent Q).avg_nonneg fun x => (hm x).1)) h2).trans (s.rooted_steps hf hm ha hr)

lemma Setup.rooted_cap (s : Setup Q O E m M) (hf : Cap M S f)
    (ha : A ⊆ E ∪ pairs O) (hr : ∀ e ∈ A, ¬e ⊆ S) :
    (1-(m^120)⁻¹)*(independent Q).avg f - Real.exp (-(M^17)) ≤
      (independent Q).avg (fun x => mulF (kernel Q) A x * f x) := by
  have hmask : Mask (fun x => f x / Real.exp M) := fun x =>
    ⟨div_nonneg (hf.2 x).1 (Real.exp_pos _).le,(div_le_one (Real.exp_pos _)).mpr (hf.2 x).2⟩
  have h := s.rooted (dep_fun hf.1 (· / Real.exp M)) hmask ha hr
  have hu : Real.exp M*Real.exp (-(M^18)) ≤ Real.exp (-(M^17)) := by
    simpa using s.toScale.ExpCost (by decide : 1 ≤ 17) (by decide : 1 ≤ 17)
      (by decide : 17 < 18)
  have he : (Real.exp M)⁻¹ * Real.exp M = 1 := inv_mul_cancel₀ (Real.exp_pos _).ne'
  simp only [div_eq_mul_inv,← mul_assoc,Prob.avg_mul] at h
  have hh := mul_le_mul_of_nonneg_right h (Real.exp_pos M).le
  rw [sub_mul,mul_assoc _ _ (Real.exp M),he,mul_one,mul_assoc _ _ (Real.exp M),he,mul_one] at hh
  linarith only [hu,hh]

lemma Scale.relax (s : Scale m M) {a b : ℝ} (hb : 0 ≤ b)
    (h : (1-(m^120)⁻¹)*b - Real.exp (-(M^17)) ≤ a) :
    (1-(m^40)⁻¹)*b - Real.exp (-(M^10)) ≤ a := by
  refine le_trans (sub_le_sub (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (s.inv_le (by decide)) 1) hb) ?_) h
  exact Real.exp_le_exp.mpr (neg_le_neg (pow_le_pow_right₀ s.Mo (by decide)))

lemma Setup.inside (s : Setup Q O E m M) (h : S ⊆ O)
    (hf : Depends S f) (hm : Mask f) :
    (1-(m^40)⁻¹)*Q.avg f - Real.exp (-(M^10)) ≤ W (graph Q O E) f := by
  have hd := dep_mono hf h
  have hh : Cap M O (fun x => kernel Q O x * f x) := by
    refine ⟨dep_mul (Opt.kernel_dep _ _) hd,fun x => ?_⟩
    have hc := (s.kc _ (mem_insert_self ..)).2 x
    exact ⟨mul_nonneg hc.1 (hm x).1,(mul_le_of_le_one_right hc.1 (hm x).2).trans hc.2⟩
  have hu := s.rooted_cap hh (Subset.trans (Subset.refl E) subset_union_left) s.free
  rw [ker_test Q hd] at hu
  rw [W_graph]
  refine (s.toScale.relax (Q.avg_nonneg fun x => (hm x).1) hu).trans_eq ?_
  apply avg_congr
  intro x _
  ring

lemma remove_local (Q : Prob (I → V)) (E : Finset (Finset I)) (S : Finset I)
    (x : I → V) :
    mulF (kernel Q) E x = localK Q E S x * mulF (kernel Q) (E.erase S) x := by
  by_cases h : S ∈ E
  · exact (mul_prod_erase E (fun e => kernel Q e x) h).symm.trans
      (by rw [localK,ite_eq_left h];rfl)
  simp [localK,h]

lemma Setup.no_old_bound (s : Setup Q ∅ E m M) (hS : S ∈ roots ∅ E)
    (hf : Depends S f) (hm : Mask f) :
    (1-(m^40)⁻¹)*Q.avg f - Real.exp (-(M^10)) ≤ W (graph Q ∅ E) f := by
  have hs (e : Finset I) (he : e ∈ E.erase S) : ¬e ⊆ S := by
    obtain ⟨hne,he⟩ := mem_erase.mp he
    exact fun h => hne (s.edge_eq he hS h)
  have hsub : E.erase S ⊆ E ∪ pairs ∅ :=
    (erase_subset S E).trans subset_union_left
  have hloc := s.rooted_cap (s.local_cap hm hf) hsub hs
  have he : (independent Q).avg (fun x => localK Q E S x * f x) = Q.avg f := by
    refine Eq.trans ?_ (ker_test Q hf)
    apply avg_congr
    intro x hx
    have heq := s.toFrame.recover_root hS hx
    simp [kernel,within_empty] at heq
    exact congrArg (· * f x) heq
  rw [he] at hloc
  refine (s.toScale.relax (Q.avg_nonneg fun x => (hm x).1) hloc).trans_eq ?_
  rw [W_graph]
  apply avg_congr
  intro x _
  rw [remove_local Q E S,kernel,within_empty,prod_empty,div_one]
  ring

end R3.Fitting

end

/-! The soft-mask comparison pays for the change of one marginal with
the local deficit times its log-density cap. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.FaceTest
open Opt Params

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : OptProblem I V} {p k : ℕ} {Z : OptResult A}
variable {i : I} {ξ : Prob V} {L : ℝ} {r : V → ℝ}
variable {f : Finset I} {u : I → V → ℝ} {v : Fac I V}

def paid (i : I) (L : ℝ) (r : V → ℝ) (u : I → V → ℝ) (j : I) (y : V) : ℝ :=
  if j = i then r y * u j y / Real.exp L else u j y

lemma Shift.valid (s : Shift p Z i ξ L r) (h : Valid f u v) :
    Valid f (paid i L r u) v := by
  refine ⟨?_,h.binary⟩
  intro j hj y
  have hy := h.unary j hj y
  unfold paid
  split
  · exact ⟨div_nonneg (mul_nonneg (s.nn y) hy.1) (Real.exp_pos _).le,
      div_le_one_of_le₀ ((mul_le_of_le_one_right (s.nn y) hy.2).trans (s.ub y)) (Real.exp_pos _).le⟩
  exact hy

omit [Fintype I] [Fintype V] in
lemma paid_eq (hi : i ∈ f) (x : I → V) :
    Real.exp L * test f (paid i L r u) v x = r (x i) * test f u v x := by
  unfold test maskOne
  rw [← mul_prod_erase _ _ hi,← mul_prod_erase _ (fun j => u j (x j)) hi]
  have he : ∏ j ∈ f.erase i, paid i L r u j (x j) = ∏ j ∈ f.erase i, u j (x j) :=
    prod_congr rfl fun j hj => ite_eq_right (mem_erase.mp hj).1
  rw [he,paid,ite_eq_left rfl]
  field_simp

lemma Shift.marg (s : Shift p Z i ξ L r) (h : Valid f u v) (j : I) (hj : j ∈ f) :
    (1-A.γ) * (Z.Q.marg j).avg (paid i L r u j) * Real.exp (if j = i then L else 0) ≤
      (Function.update Z.ν i ξ j).avg (u j) := by
  have hv := s.valid h
  have hh : (1-A.γ) * (Z.Q.marg j).avg (paid i L r u j) ≤
      (Z.ν j).avg (paid i L r u j) := by
    unfold Prob.avg
    rw [mul_sum]
    apply sum_le_sum
    intro y _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (Z.q_lower _ _) (hv.unary _ hj _).1
  apply (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans_eq
  by_cases hji : j = i
  · subst j
    rw [ite_eq_left rfl, Function.update_self,← Prob.avg_mul]
    apply sum_congr rfl
    intro y _
    change (Z.ν i).w y * (paid i L r u i y * Real.exp L) = ξ.w y * u i y
    rw [paid,ite_eq_left rfl,div_mul_cancel₀ _ (Real.exp_pos _).ne',← mul_assoc,s.eq]
  simp [hji, show paid i L r u j = u j from funext fun _ => ite_eq_right hji]

lemma Shift.log_marg (s : Shift p Z i ξ L r) (c : Costs p A) (h : Valid f u v)
    (j : I) (hj : j ∈ f) (hp : 0 < (Z.Q.marg j).avg (paid i L r u j)) :
    (A.β-A.α j) * Real.log ((Z.Q.marg j).avg (paid i L r u j)) ≤
      slack A * Real.log (max ((Function.update Z.ν i ξ j).avg (u j)) (err p)) -
      (if j = i then (A.β-A.α j)*L else 0) + 3*A.β := by
  let a := max ((Function.update Z.ν i ξ j).avg (u j)) (err p)
  have hap : Real.exp (-sc p 715) ≤ a := le_max_right _ _
  have hal := Real.log_le_log (Real.exp_pos _) hap
  rw [Real.log_exp] at hal
  have hg := Z.good.refresh_rate
  have ht := Real.log_le_log (mul_pos (mul_pos (by linarith : 0 < 1-A.γ) hp)
    (Real.exp_pos _)) ((s.marg h j hj).trans (show _ ≤ a from le_max_left ..))
  rw [Real.log_mul (mul_pos (by linarith : 0 < 1-A.γ) hp).ne' (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul (by linarith) hp.ne'] at ht
  have hb : 0 ≤ A.β-A.α j := by linarith [Z.good.beta.1,(Z.good.small j).2]
  have hγ : (A.β-A.α j) * (-Real.log (1-A.γ)) ≤ 2*A.β := by
    apply (mul_le_mul_of_nonneg_left (log_near hg.1.le hg.2) hb).trans
    exact (mul_le_of_le_one_left (by linarith) (by linarith [Z.good.beta.2,(Z.good.small j).1])).trans
      (by linarith [c.refresh])
  have ha := mul_le_mul_of_nonneg_left hal (sub_nonneg.mpr (c.singleton j))
  have ht' := mul_le_mul_of_nonneg_left ht hb
  rw [mul_add, mul_ite, mul_zero] at ht'
  unfold a at *
  linarith only [ht',hγ,ha,c.loss j]

omit [Fintype I] [Fintype V] in
lemma floor_price {a : I → ℝ} (f : Finset I) (ha : ∀ j ∈ f, 0 ≤ a j ∧ a j ≤ 1)
    {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) :
    (∏ j ∈ f, max (a j) b) ≤ (∏ j ∈ f, a j) + (f.card:ℝ)*b := by
  induction f using Finset.induction_on with
  | empty => simp
  | @insert j f hj ih =>
    have hj' := ha j (mem_insert_self ..)
    have hf : ∀ k ∈ f, 0 ≤ a k ∧ a k ≤ 1 := fun k hk => ha _ (mem_insert_of_mem hk)
    have hp : 0 ≤ ∏ k ∈ f, max (a k) b := prod_nonneg fun _ _ => hb.trans (le_max_right ..)
    have hl : (∏ k ∈ f, max (a k) b) ≤ 1 :=
      prod_le_one₀ (fun _ _ => hb.trans (le_max_right ..)) (fun k hk => max_le (hf _ hk).2 hb')
    rw [prod_insert hj,prod_insert hj,card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one]
    apply (mul_le_mul_of_nonneg_right (max_le (le_add_of_nonneg_right hb)
      (le_add_of_nonneg_left hj'.1)) hp).trans
    have hc := mul_le_mul_of_nonneg_left (ih hf) hj'.1
    linarith only [hc,mul_le_of_le_one_right hb hl,
      mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg (α:=ℝ) f.card) hb) hj'.2]

lemma price_core (m : Margins p) (c : Costs p A) (h : OptScaled p k Z)
    (hL : 0 ≤ L) (hl : A.α i * L ≤ 1 / vbase p ^ 2) {q w a : ℝ}
    (hw : 0 < w) (ha : 0 < a)
    (hq : Real.log q ≤ (1-A.β)*(1-A.η)*Real.log w +
      (slack A * Real.log a - (A.β-A.α i)*L + 9*A.β) + A.u₀)
    (hqp : 0 < q) :
    Real.exp L * q ≤ (1+tol p) * (Real.exp L * w + Real.exp (-2*middle p)*a) := by
  let x := Real.exp L * w + Real.exp (-2*middle p)*a
  have hx : 0 < x := by unfold x; positivity
  have hw' := Real.log_le_log (mul_pos (Real.exp_pos _) hw) (show _ ≤ x from
    le_add_of_nonneg_right (mul_pos (Real.exp_pos _) ha).le)
  have ha' := Real.log_le_log (mul_pos (Real.exp_pos _) ha) (show _ ≤ x from
    le_add_of_nonneg_left (mul_pos (Real.exp_pos _) hw).le)
  rw [Real.log_mul (Real.exp_pos _).ne' hw.ne', Real.log_exp] at hw'
  rw [Real.log_mul (Real.exp_pos _).ne' ha.ne', Real.log_exp] at ha'
  apply le_trans _ (mul_le_mul_of_nonneg_right (m.small (x:=tol p/2) le_rfl) hx.le)
  rw [← Real.log_le_log_iff (mul_pos (Real.exp_pos _) hqp) (mul_pos (Real.exp_pos _) hx),
    Real.log_mul (Real.exp_pos _).ne' hqp.ne', Real.log_mul (Real.exp_pos _).ne' hx.ne',
    Real.log_exp, Real.log_exp]
  have hm : 0 ≤ 1-slack A := by linarith [c.small,Z.good.beta.2]
  have hb : 1 ≤ middle p := sc_one p 60
  have hp : 20*A.β*middle p ≤ tol p/2 := h.be.symm ▸ m.price
  rw [show (1-A.β)*(1-A.η) = 1-slack A by unfold slack;ring] at hq
  linarith only [hq,mul_le_mul_of_nonneg_left hw' hm,
    mul_le_mul_of_nonneg_left ha' c.positive, c.shift i L hL hl,
    c.perturb,hp,Z.good.beta.1,mul_le_mul_of_nonneg_right c.small (zero_le_one.trans hb),
    le_mul_of_one_le_right Z.good.beta.1.le hb]

lemma Shift.price (s : Shift p Z i ξ L r) (m : Margins p)
    (h : OptScaled p k Z) (b : OptBudget p k Z)
    (hL : 0 ≤ L) (hl : A.α i * L ≤ 1 / vbase p ^ 2)
    (hi : i ∈ f) (hf : f ∈ A.faces) (tst : Valid f u v) :
    Real.exp L * Z.Q.avg (test f (paid i L r u) v) ≤
      (1+tol p) * (Real.exp L * Z.W.avg (test f (paid i L r u) v) +
        Real.exp (-2*middle p) *
        ((∏ j ∈ f, (Function.update Z.ν i ξ j).avg (u j)) + 3*err p)) := by
  let a (j : I) := (Function.update Z.ν i ξ j).avg (u j)
  have ha (j : I) (hj : j ∈ f) : 0 ≤ a j ∧ a j ≤ 1 :=
    ⟨Prob.avg_nonneg _ (fun y => (tst.unary _ hj y).1),
      Prob.avg_le _ (fun y => (tst.unary _ hj y).2)⟩
  have hc : f.card = 3 := (mem_powersetCard.mp (mem_filter.mp hf).1).2
  have hn := err_pos p
  have ht := tol_pos p
  have hv := s.valid tst
  have hw := Z.W.avg_nonneg fun x => (hv.mask x).1
  rcases (Z.Q.avg_nonneg fun x => (hv.mask x).1).eq_or_lt with hz|hq
  · rw [← hz, mul_zero]
    have hp : 0 ≤ ∏ j ∈ f, (Function.update Z.ν i ξ j).avg (u j) :=
      prod_nonneg fun j hj => (ha j hj).1
    positivity
  obtain ⟨hw',hm,hq'⟩ := soft_log Z hf hv hq
  have c := costs h b i
  have hs := sum_le_sum (s:=f) fun j hj => s.log_marg c tst j hj (hm j hj)
  have ha' (j : I) (_ : j ∈ f) : 0 < max (a j) (err p) := hn.trans_le (le_max_right ..)
  rw [sum_add_distrib, sum_sub_distrib, sum_const, hc, nsmul_eq_mul, Nat.cast_ofNat,
    sum_ite_eq', ite_eq_left hi, ← mul_sum, ← Real.log_prod (fun j hj => (ha' j hj).ne')] at hs
  have ht' : 3 * (3*A.β) = 9*A.β := by ring
  rw [ht'] at hs
  have hb := price_core m c h hL hl hw' (prod_pos ha')
    (hq'.trans (add_le_add_left (add_le_add_right hs _) _)) hq
  have he := floor_price f ha hn.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sc_pos p 715).le))
  rw [hc,Nat.cast_ofNat] at he
  exact hb.trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le) _) (by positivity))

end R3.FaceTest

end

noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Fitting
open R3.Params
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
theorem fit :
    ∀ᶠ p : ℕ in atTop, ∀ (I V : Type) [Fintype I] [DecidableEq I]
      [Nonempty I] [Fintype V] [Nonempty V],
    Fintype.card I ≤ scN p 3 →
    ∀ i : ℕ, i = 95 ∨ i = 175 →
    ∀ (Q : Prob (I → V)) (E : Finset (Finset I)), E ⊆ pairs univ →
    BoundedFac (kernel Q) E (sc p 400) →
    (∀ e ∈ E, KU Q.marg (kernel Q) e (1 + (sc p (i+5))⁻¹) (sc p 780)) →
    ∃ A : Prob (I → V), Fitted Q A ∅ E (sc p i)⁻¹ ((Real.exp (-sc p 740))^3) := by
  filter_upwards [eventually_ge_atTop 500,sc_large (by decide : 1 ≤ 3) 100]
    with p hp hm I V _ _ _ _ _ hn i hi Q E he hc hku
  have h1 : 1 ≤ p := by omega
  have hs : Scale (sc p i) (sc p 740) :=
    ⟨hm.trans (sc_mono h1 (by omega)), sc_pow_le h1 (by omega) hp⟩
  have hsize : (Fintype.card I:ℝ) ≤ sc p i :=
    (show (Fintype.card I:ℝ) ≤ sc p 3 by unfold sc; exact_mod_cast hn).trans (sc_mono h1 (by omega))
  have hsetup : Setup Q ∅ E (sc p i) (sc p 740) := by
    refine ⟨hs,empty_frame he,hsize,Or.inl rfl,?_,?_⟩
    · intro S hS
      have hmem : S = ∅ ∨ S ∈ E := by simp [pairs] at hS; grind
      refine ⟨Opt.kernel_dep _ _,fun x => ⟨Opt.kernel_nn _ _ _,?_⟩⟩
      rcases hmem with rfl|h
      · simp [kernel,within_empty,Real.one_le_exp_iff,(sc_pos p 740).le]
      exact ((hc S h).2 x).2.trans (Real.exp_le_exp.mpr (sc_mono h1 (by decide)))
    · intro S hS
      have he' : S ∈ E := by simp [pairs] at hS; grind
      apply ku_lower (hku S he') _ (sc_pow_le h1 (by decide) (by omega))
      have le : (sc p i)^200 ≤ sc p (i+5) := sc_pow_le h1 (by omega) (by omega)
      exact add_le_add_right (inv_anti₀ (pow_pos hs.mp _) le) _
  have hl : Low Q ∅ E (sc p i) (sc p 740) :=
    fun _ hS _ hf hm => hsetup.no_old_bound hS hf hm
  obtain ⟨A,hA⟩ := hsetup.output (hsetup.ready hl)
  obtain ⟨hT,hV⟩ := hA.to_fitted
  refine ⟨A,fun S hS => (hT S hS).trans ?_,hV⟩
  rw [← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (by norm_num;linarith [sc_pos p 740])

theorem thin4 [Nonempty I] [Nonempty V] (E : Finset (Finset I))
    (hE : E ⊆ pairs univ)
    (Q Qr A W : Prob (I → V)) (π : I → Prob V) (H : Fac I V) (Z t ε η : ℝ)
    (ht : 1 ≤ t) (hc : (Fintype.card I : ℝ) ≤ t)
    (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hη : 0 < η) (hη' : 5*(t+1)^2*η ≤ 1)
    (ha : Fitted Qr A ∅ E ε (η^3))
    (hπ : Q.ac (Prob.pi π)) (hπr : ∀ i, (Qr.marg i).ac (π i))
    (hq : ∀ S ∈ scopes ∅ E, (∀ x, Q.within S x ≤ 2 * Qr.within S x) ∧ tv Q Qr S ≤ 4*η^3)
    (hh : ∀ S ∈ scopes ∅ E, Depends S (H S) ∧ Mask (H S) ∧
      ∀ x, 0 < Q.w x → 0 < H S x)
    (hz : 0 < Z) (hz' : Z = (Prob.pi π).avg (mulF H (scopes ∅ E)))
    (hw : ∀ x, W.w x = (Prob.pi π).w x * mulF H (scopes ∅ E) x / Z) :
    let G := Q.avg (fun x => ∑ S ∈ scopes ∅ E, Real.log (H S x)) - (1-η)*Real.log Z
    let D := Q.avg (fun x => Real.log (A.w x / (Prob.pi π).w x)) - G + 5*(t+1)^2*η
    Q.ac A ∧ A.ac (Prob.pi π) ∧ 0 ≤ D ∧
    (∑ x, |A.w x - W.w x|)^2 ≤ 8*η^4 + 8*D := by
  exact thin4_aux E hE Q Qr A W π H Z t ε η ht hc he he' hη hη' ha hπ hπr hq hh hz hz' hw

end R3.Fitting

end

/-! Upper tests for the capped triple density in Hexagon 2612.02598v2.
Screen the error of the full graph first, then apply graph deletion in
the changed product law. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3
open Opt Params
namespace FaceTest

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : OptProblem I V} {p k : ℕ} {Z : OptResult A}
variable {i : I} {ξ : Prob V} {L : ℝ} {r : V → ℝ}
variable {f : Finset I} {u : I → V → ℝ} {v : Fac I V}

lemma Shift.face (s : Shift p Z i ξ L r)
    (hi : i ∈ f) (hf : f ∈ A.faces) (tst : Valid f u v) (D : ℝ) :
    (Prob.pi (Function.update Z.ν i ξ)).avg
      (fun x => kg Z.K f x * Z.F D f x * test f u v x) ≤
    Real.exp L * Z.Q.avg (test f (paid i L r u) v) := by
  have hv := s.valid tst
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (Z.face_dom D f hf _ hv.dep (fun x => (hv.mask x).1)) (Real.exp_pos _).le)
  rw [s.avg, ← Prob.avg_const_mul]
  apply Prob.avg_mono
  intro x
  rw [mul_left_comm (Real.exp L), paid_eq hi]
  exact (mul_left_comm ..).le

lemma Shift.bill [Nonempty V] (s : Shift p Z i ξ L r) (m : Margins p)
    (h : OptScaled p k Z) (b : OptBudget p k Z)
    (hL : 0 ≤ L) (hl : A.α i * L ≤ 1 / vbase p ^ 2)
    (hi : i ∈ f) (hf : f ∈ A.faces) (tst : Valid f u v) :
    Real.exp L * Z.W.avg (test f (paid i L r u) v) ≤
      (1+tol p)*((1+tol p)*((Prob.pi (Function.update Z.ν i ξ)).avg
        (fun x => kg Z.K f x * test f u v x) + err p)) + err p := by
  let ν := Function.update Z.ν i ξ
  let D := A.edges \ pairs f
  have hc (e : Finset I) (he : e ∈ A.edges) : e.card = 2 :=
    (mem_powersetCard.mp (mem_filter.mp he).1).2
  have hdrop := graph_delete ν Z.K A.edges (pairs f) (1+optTol p A)
    (cap p) (sc p 780) (J := Unit) (fun _ => f) (fun _ => test f u v)
    (pairs_inside hf) hc (Z.bounded h b) (le_add_of_nonneg_right b.tol_small.1.le)
    (sc_pos p 400).le (fun e he =>
      Z.full_shift h b e (mem_sdiff.mp he).1 i L hL hl ξ s.dom)
    (fun _ => ⟨tst.dep,tst.mask⟩)
    (fun _ e he hs => (mem_sdiff.mp he).2
      (mem_powersetCard.mpr ⟨hs,hc e (mem_sdiff.mp he).1⟩))
  simp only [Fintype.prod_unique] at hdrop
  have hmain : 0 ≤ (Prob.pi ν).avg (fun x => kg Z.K f x * test f u v x) :=
    Prob.avg_nonneg _ fun x => mul_nonneg (Z.kg_nonneg _ _) (tst.mask _).1
  obtain ⟨hx,hy⟩ := m.fee h b D sdiff_subset
  have ht := tol_pos p
  have hpr := b.prec_small.1
  have htol := b.tol_small.1
  have he := err_pos p
  rw [← Prob.avg_const_mul]
  simp only [paid_eq hi]
  apply (s.upper _ tst.mask).trans
  apply add_le_add_left
  apply (mul_le_mul_of_nonneg_left hdrop (by positivity : 0 ≤ 1+optPrec p A)).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add_right hy _) (by positivity : 0 ≤ (1+optTol p A)^D.card)) (by positivity)).trans
  exact mul_le_mul (add_le_add_right (m.coeff A) _)
    (mul_le_mul_of_nonneg_right hx (add_nonneg hmain he.le))
    (mul_nonneg (by have := b.tol_small.1; positivity) (add_nonneg hmain he.le))
    (by positivity)

lemma collect (m : Margins p) {G a : ℝ} (hG : 0 ≤ G) (ha : 0 ≤ a) :
    (1+tol p) * ((1+tol p)*((1+tol p)*(G+err p)) + err p +
        Real.exp (-2*middle p) * (a+3*err p)) ≤
      (1+(sc p 50)⁻¹)*G + Real.exp (-middle p)*a + Real.exp (-sharp p) := by
  have hm := tol_pos p
  have he := err_pos p
  have hb : 1 ≤ middle p := sc_one p 60
  have h₀ : 1+tol p ≤ 2 := by linarith [m.half]
  have h₁ : (1+tol p)^3 ≤ 2 := by
    apply m.cube.trans
    have hl := (inv_le_one_of_one_le₀ (sc_one p 50))
    linarith
  have h₂ : (1+tol p)*Real.exp (-2*middle p) ≤ Real.exp (-middle p) := by
    apply (mul_le_mul_of_nonneg_right (h₀.trans
      (by linarith only [hb, Real.add_one_le_exp (middle p)] : 2 ≤ Real.exp (middle p)))
      (Real.exp_pos _).le).trans_eq
    rw [← Real.exp_add]
    congr 1
    ring
  have h₃ := h₂.trans (Real.exp_le_one_iff.mpr (by linarith))
  linarith only [mul_le_mul_of_nonneg_right m.cube hG,
    mul_le_mul_of_nonneg_right h₂ ha,mul_le_mul_of_nonneg_right h₀ he.le,
    mul_le_mul_of_nonneg_right h₁ he.le,mul_le_mul_of_nonneg_right h₃ he.le,he,m.sharpCost]

lemma Shift.apply [Nonempty V] (s : Shift p Z i ξ L r) (m : Margins p)
    (h : OptScaled p k Z) (b : OptBudget p k Z)
    (hL : 0 ≤ L) (hl : A.α i * L ≤ 1 / vbase p ^ 2)
    (hi : i ∈ f) (hf : f ∈ A.faces) :
    FU (Function.update Z.ν i ξ) Z.K (Z.F (energy p k)) f
      (1+(sc p 50)⁻¹) (middle p) (sharp p) := by
  intro u v hu hv
  have tst : Valid f u v := ⟨hu,hv⟩
  have hmain := (s.face hi hf tst (energy p k)).trans (s.price m h b hL hl hi hf tst)
  have hfull := hmain.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (s.bill m h b hL hl hi hf tst) _) (by have := tol_pos p; positivity))
  have hp : 0 ≤ ∏ j ∈ f, (Function.update Z.ν i ξ j).avg (u j) :=
    prod_nonneg fun j hj => Prob.avg_nonneg _ fun x => (hu _ hj x).1
  have ht := hfull.trans (collect m (Prob.avg_nonneg _ fun x =>
    mul_nonneg (Z.kg_nonneg _ _) (tst.mask _).1) hp)
  simpa only [test,mul_assoc] using ht

lemma Shift.off (s : Shift p Z i ξ L r) (hi : i ∉ f)
    {g : (I → V) → ℝ} (hg : Depends f g) :
    (Prob.pi (Function.update Z.ν i ξ)).avg g = (Prob.pi Z.ν).avg g := by
  have ha : (Prob.pi (Function.update Z.ν i ξ)).ac (Prob.pi Z.ν) := by
    intro x hx
    rw [s.pi,hx,zero_mul]
  rw [← disintegrate ha f hg]
  apply avg_eq
  intro x hx
  have he : (Prob.pi (Function.update Z.ν i ξ)).within f x = (Prob.pi Z.ν).within f x := by
    rw [Prob.within_pi,Prob.within_pi]
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (show j ≠ i by
      intro he; exact hi (he ▸ hj))]
  rw [he,div_self ((Prob.pi Z.ν).within_pos f hx).ne',one_mul]

lemma Shift.outside (s : Shift p Z i ξ L r) (hi : i ∉ f)
    (hfu : FU Z.ν Z.K (Z.F (energy p k)) f (1+(sc p 50)⁻¹) (middle p) (sharp p)) :
    FU (Function.update Z.ν i ξ) Z.K (Z.F (energy p k)) f
      (1+(sc p 50)⁻¹) (middle p) (sharp p) := by
  intro u v hu hv
  have tst : Valid f u v := ⟨hu,hv⟩
  have h₁ := s.off hi (g := fun x => kg Z.K f x * Z.F (energy p k) f x * test f u v x)
    (fun x y he => congrArg₂ (·*·) (Z.face_density_dep _ _ x y he) (tst.dep x y he))
  have h₂ := s.off hi (g := fun x => kg Z.K f x * test f u v x)
    (fun x y he => congrArg₂ (·*·) (Z.face_kg_dep _ x y he) (tst.dep x y he))
  have h₃ : ∏ j ∈ f, (Function.update Z.ν i ξ j).avg (u j) = ∏ j ∈ f, (Z.ν j).avg (u j) :=
    prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (show j ≠ i by intro he; exact hi (he ▸ hj))]
  simp only [test,mul_assoc] at h₁ h₂
  simp only [mul_assoc,h₁,h₂,h₃]
  simpa only [mul_assoc] using hfu u v hu hv

end FaceTest
open FaceTest

theorem opt_fu_at : ∀ᶠ p : ℕ in atTop, OptFuAt p := by
  filter_upwards [margins] with p m
  intro I V _ _ _ _ k _ _ A Z h b hw
  have base : OptFaceUpper p k Z Z.ν := by
    intro f hf
    have hc : f.card = 3 := (mem_powersetCard.mp (mem_filter.mp hf).1).2
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < f.card by omega)
    have h₀ : 0 ≤ 1 / vbase p ^ 2 := div_nonneg zero_le_one (sq_nonneg _)
    have ht := (no_shift hw m.hp i).apply m h b le_rfl (by rw [mul_zero]; exact h₀) hi hf
    rwa [Function.update_eq_self] at ht
  refine ⟨base,?_⟩
  intro i L hL hl
  refine ⟨screen p Z i,screen_mass hw i m.discard,?_⟩
  intro ξ hξ hs f hf
  have s := screen_shift hξ hs
  by_cases hi : i ∈ f
  · exact s.apply m h b hL hl hi hf
  exact s.outside hi (base f hf)

end R3

end

/-! The free-coordinate fit at a minimizing block. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3
open Params Opt
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : OptProblem I V} {p k : ℕ}

def OptFitAt (p : ℕ) : Prop :=
  ∀ (I V : Type) [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
    (k : ℕ) (A : OptProblem I V) (Z : OptResult A),
    OptScaled p k Z → OptBudget p k Z →
    ∃ Y : Prob (I → V), Fitting.Fitted Z.Qtilde Y ∅ A.edges
      (sc p (optFitIndex A))⁻¹ (A.η^3)

theorem OptProblem.edge_sub (A : OptProblem I V) : A.edges ⊆ pairs univ := filter_subset _ _

theorem OptProblem.scope_eq (A : OptProblem I V) :
    Fitting.scopes ∅ A.edges = A.scopes := by
  simp [Fitting.scopes,OptProblem.scopes]

theorem OptProblem.scope_size (A : OptProblem I V) (S : Finset I) (hs : S ∈ A.scopes) :
    S.card ≤ 2 := by
  rcases mem_union.mp hs with h | h
  · exact (mem_powersetCard.mp (A.edge_sub h)).2.le
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    simp

theorem OptProblem.Good.ne {A : OptProblem I V} (h : A.Good) : Nonempty I := by
  obtain ⟨i,_⟩ := card_pos.mp (show 0 < A.future.card from lt_of_lt_of_le (by decide) h.futures)
  exact ⟨i⟩

theorem opt_fit_at : ∀ᶠ p : ℕ in atTop, OptFitAt p := by
  filter_upwards [Fitting.fit] with p hp
  intro I V _ _ _ _ k A Z h b
  let := Z.good.ne
  have hs : Fintype.card I ≤ scN p 3 :=
    (Nat.le_of_lt Z.good.size).trans_eq h.sz
  have hi : optFitIndex A = 95 ∨ optFitIndex A = 175 := by
    unfold optFitIndex
    split <;> simp
  have hb (e) (he : e ∈ A.edges) : Z.K e = kernel Z.Qtilde e :=
    funext fun _ => ite_eq_left he
  rw [h.eta]
  refine hp I V hs (optFitIndex A) hi Z.Qtilde A.edges A.edge_sub ?_ ?_
  · intro e he
    rw [← hb e he]
    exact Z.bounded h b e he
  · intro e he
    have ht := (Z.rect_bounds h b e he (Z.raw_rect e he)).2.2.1
    rw [KU,← hb e he,funext Z.Qtilde_marg]
    exact ht

namespace OptResult
variable (Z : OptResult A)

theorem gamma_full (x : I → V) :
    Z.Γ univ x = (Prob.pi Z.ν).w x * mulF Z.K A.edges x := by
  rw [Γ,kg,mulF,mulF]
  refine congrArg (_ * ·) (prod_subset A.edge_sub ?_).symm
  exact fun i _ hi => ite_eq_right hi

theorem graph_eq (x : I → V) : Fitting.graph Z.Qtilde ∅ A.edges x = Z.Γ univ x := by
  rw [Z.gamma_full,Fitting.graph,Fitting.base]
  have hu : Z.Qtilde.within ∅ x = 1 := by simp [Prob.within,Prob.mass,Prob.avg_one]
  rw [hu,sdiff_empty,one_mul,funext Z.Qtilde_marg]
  exact congrArg (_ * ·) (prod_congr rfl fun i hi => (ite_eq_left hi).symm)

theorem thin_fit [Nonempty V] (h : OptScaled p k Z) (b : OptBudget p k Z)
    {Y : Prob (I → V)} (hy : Fitting.Fitted Z.Qtilde Y ∅ A.edges
      (sc p (optFitIndex A))⁻¹ (A.η^3)) :
    let G := Z.Q.avg (fun x => Real.log (Y.w x / A.prior.w x))
    let D := G - Z.G₀ + 5*(A.t+1:ℝ)^2*A.η
    Z.Q.ac Y ∧ Y.ac A.prior ∧ 0 ≤ D ∧
      (∑ x, |Y.w x - Z.W.w x|)^2 ≤ 8*A.η^4 + 8*D := by
  let := Z.good.ne
  have hq : A.γ = A.η^3 := by rw [h.eta,h.ref];rfl
  have hc := b.tend
  rw [← h.sz] at hc
  have ht := Fitting.thin4 A.edges A.edge_sub Z.Q Z.Qtilde Y Z.W A.π Z.H
    (A.norm Z.H) A.t (sc p (optFitIndex A))⁻¹
    A.η (by exact_mod_cast Z.good.t_pos) (by exact_mod_cast Nat.le_of_lt Z.good.size)
    (inv_nonneg.mpr (sc_pos _ _).le) (inv_le_one_of_one_le₀ (sc_one _ _))
    Z.good.eta.1 hc hy Z.ac
    (fun i => by rw [Z.Qtilde_marg]; exact Z.nu_ac i)
    (fun S hS => by
      rw [A.scope_eq] at hS
      have hn := A.scope_size _ hS
      rw [← hq]
      refine ⟨fun x => ?_,Z.smooth_tv _ hn⟩
      have hγ := Z.good.refresh_rate
      have hh : 1 ≤ 2*(1-A.γ)^2 := by nlinarith [hγ.1,hγ.2]
      have h₀ : 0 ≤ Z.Q.within S x := Z.Q.mass_nonneg _
      linarith only [mul_le_mul_of_nonneg_right hh h₀,Z.smooth_dom S hn x])
    (fun S hS => by
      rw [A.scope_eq] at hS
      exact ⟨(Z.adm.1 S hS).1,(Z.adm.1 S hS).2,fun x hx => Z.adm.2.2 x hx S hS⟩)
    Z.adm.2.1 (by rw [A.scope_eq];rfl) (fun x => by rw [A.scope_eq];rfl)
  simp only [A.scope_eq] at ht
  simp only [G₀,Z.best]
  exact ht

end OptResult
end R3

end

/-! A bounded representative of the fitted exponential field. -/
noncomputable section
open scoped Classical
open Finset
namespace R3
open Opt Params
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : OptProblem I V} {p k : ℕ}

namespace Opt

def shiftBase (p k : ℕ) := cap p + sc p 700 / alphaTwo p k

theorem alpha_pos (p k : ℕ) : 0 < alphaTwo p k := by
  unfold alphaTwo vbase
  have := sc_pos p 800
  have := r_pos p k
  positivity

theorem shift_pos (p k : ℕ) : 0 ≤ shiftBase p k := add_nonneg (sc_pos _ _).le (div_nonneg (sc_pos _ _).le (alpha_pos p k).le)

theorem shift_cost (A : OptProblem I V) (ha : A.Good) (hs : A.t = t p) (k : ℕ) :
    A.scopes.card * (shiftBase p k + 1) ≤ optShiftCost p k := by
  have hm : (A.scopes.card:ℝ) ≤ (A.edges.card:ℝ) + Fintype.card I := by
    have hc := (card_union_le A.edges (univ.image fun i : I => ({i} : Finset I))).trans
      (Nat.add_le_add_left card_image_le _)
    rw [card_univ] at hc
    exact_mod_cast hc
  have ht : (Fintype.card I:ℝ) ≤ A.t := by exact_mod_cast Nat.le_of_lt ha.size
  have hb : (A.scopes.card:ℝ) ≤ 10*((t p:ℝ)+1)^2 := by
    rw [← hs]
    nlinarith only [hm,ht,edge_card A ha, Nat.cast_nonneg (α:=ℝ) A.t, sq_nonneg (A.t:ℝ)]
  exact mul_le_mul hb (show shiftBase p k + 1 ≤ shiftBase p k + 10 by linarith)
    (add_nonneg (shift_pos p k) zero_le_one) (by positivity)

end Opt

namespace OptResult
variable (Z : OptResult A)

def ratio (S : Finset I) (x : I → V) : ℝ :=
  if S ∈ A.edges then Z.K S x else ∏ i ∈ S, (Z.ν i).w (x i)/(A.π i).w (x i)

theorem ratio_dep (S : Finset I) : Depends S (Z.ratio S) := by
  intro x y h
  by_cases he : S ∈ A.edges
  · simp only [ratio,ite_eq_left he,K,kernel_dep _ _ x y h]
  simp only [ratio,ite_eq_right he]
  exact prod_congr rfl fun i hi => by rw [h i hi]

theorem ratio_bounds (h : OptScaled p k Z) (b : OptBudget p k Z)
    (S : Finset I) (hs : S ∈ A.scopes) (x : I → V) :
    0 ≤ Z.ratio S x ∧ Z.ratio S x ≤ Real.exp (shiftBase p k) := by
  unfold ratio
  split
  next he =>
    obtain ⟨hn,hu⟩ := (Z.bounded h b S he).2 x
    exact ⟨hn,hu.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right
      (div_nonneg (sc_pos _ _).le (alpha_pos _ _).le)))⟩
  next he =>
    obtain ⟨i,_,rfl⟩ := mem_image.mp ((mem_union.mp hs).resolve_left he)
    rw [prod_singleton]
    refine ⟨div_nonneg ((Z.ν i).nn _) ((A.π i).nn _),?_⟩
    rcases ((A.π i).nn (x i)).eq_or_lt with h₀|h₀
    · rw [← h₀,div_zero]
      exact (Real.exp_pos _).le
    apply (div_le_iff₀ h₀).mpr
    refine (Z.nu_dom h b i _).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) h₀.le)
    exact (div_le_div_of_nonneg_left (sc_pos _ _).le (alpha_pos _ _) (h.lo i)).trans
      (le_add_of_nonneg_left (sc_pos _ _).le)

theorem ratio_product (x : I → V) :
    mulF Z.ratio A.scopes x = Z.Γ univ x / A.prior.w x := by
  have hn (i : I) : ({i} : Finset I) ∉ A.edges := by
    intro h
    have hc := (mem_powersetCard.mp (A.edge_sub h)).2
    simp at hc
  have hd : Disjoint A.edges (univ.image fun i : I => ({i} : Finset I)) := by
    refine disjoint_left.mpr ?_
    intro e he he'
    obtain ⟨i,_,rfl⟩ := mem_image.mp he'
    exact hn i he
  have hi : Set.InjOn (fun i : I => ({i} : Finset I)) (univ : Finset I) := by
    intro i _ j _ hij
    simpa using hij
  rw [Z.gamma_full,mulF,OptProblem.scopes,prod_union hd,prod_image hi]
  have h₁ : (∏ e ∈ A.edges, Z.ratio e x) = mulF Z.K A.edges x :=
    prod_congr rfl fun e he => ite_eq_left he
  have h₂ : (∏ i, Z.ratio {i} x) = (Prob.pi Z.ν).w x / A.prior.w x := by
    simp only [ratio,ite_eq_right (hn _),prod_singleton,prod_div_distrib]
    rfl
  rw [h₁,h₂]
  ring

theorem shifted_field (h : OptScaled p k Z) (b : OptBudget p k Z)
    {Y : Prob (I → V)} (hy : Fitting.Fitted Z.Qtilde Y ∅ A.edges
      (sc p (optFitIndex A))⁻¹ (A.η^3)) :
    ∃ H, A.field H ∧ ∀ x, mulF H A.scopes x =
      Y.w x / A.prior.w x * Real.exp (-(A.scopes.card * (shiftBase p k + 1))) := by
  obtain ⟨v,m,hv,hm,he⟩ := hy.2
  rw [A.scope_eq] at hv hm
  simp only [A.scope_eq,Z.graph_eq] at he
  let B := shiftBase p k + 1
  let H : Fac I V := fun S x => Z.ratio S x * Real.exp (v S x - B)
  refine ⟨H,?_,?_⟩
  · intro S hs
    obtain ⟨hd,_,hu⟩ := hv S hs
    constructor
    · intro x y hh
      simp only [H,Z.ratio_dep S x y hh,hd x y hh]
    · intro x
      obtain ⟨hn,ht⟩ := Z.ratio_bounds h b S hs x
      have h₁ : v S x ≤ 1 :=
        (le_abs_self _).trans ((hu x).trans ((single_le_sum
          (fun i hi => (hv i hi).2.1) hs).trans (hm.trans (inv_le_one_of_one_le₀ (sc_one _ _)))))
      refine ⟨mul_nonneg hn (Real.exp_pos _).le,
        (mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le).trans ?_⟩
      rw [← Real.exp_add,Real.exp_le_one_iff]
      unfold B
      linarith only [h₁]
  · intro x
    simp only [mulF,H,prod_mul_distrib,← Real.exp_sum,sum_sub_distrib,sum_const,nsmul_eq_mul]
    rw [show ∏ S ∈ A.scopes, Z.ratio S x = _ from Z.ratio_product x,he,
      sub_eq_add_neg,Real.exp_add]
    unfold B
    ring

theorem fit_cost (h : OptScaled p k Z)
    {Y : Prob (I → V)} (hY : Z.Q.ac Y) (ha : Y.ac A.prior)
    {H : Fac I V} (hh : A.field H)
    (he : ∀ x, mulF H A.scopes x =
      Y.w x / A.prior.w x * Real.exp (-(A.scopes.card * (shiftBase p k + 1)))) :
    Z.Q.avg (fun x => Real.log (Y.w x / A.prior.w x)) - Z.G₀ ≤ A.η * optShiftCost p k := by
  let L : ℝ := A.scopes.card * (shiftBase p k + 1)
  have hn : A.norm H = Real.exp (-L) := by
    rw [OptProblem.norm,funext he,avg_ratio ha,Prob.avg_const]
  have hadm : A.admissible Z.Q H := by
    refine ⟨hh,hn.symm ▸ Real.exp_pos _,?_⟩
    intro x hx S hS
    have hp : 0 < mulF H A.scopes x :=
      (he x).symm ▸ mul_pos (div_pos (Prob.ac_pos hY hx) (Prob.ac_pos Z.ac hx)) (Real.exp_pos _)
    exact ((hh S hS).2 x).1.lt_of_ne (fun hz => hp.ne' (prod_eq_zero hS hz.symm))
  have hl : Z.Q.avg (A.logH H) = Z.Q.avg (fun x => Real.log (Y.w x / A.prior.w x)) - L := by
    conv => rhs; rhs; rw [← Z.Q.avg_const L]
    rw [← Prob.avg_sub]
    refine avg_eq fun x hx => ?_
    rw [OptProblem.logH, ← Real.log_prod (fun S hS => (hadm.2.2 x hx S hS).ne'),
      show (∏ S ∈ A.scopes, H S x) = _ from he x,
      Real.log_mul (div_pos (Prob.ac_pos hY hx) (Prob.ac_pos Z.ac hx)).ne' (Real.exp_pos _).ne',
      Real.log_exp,sub_eq_add_neg]
  have hu : A.score Z.Q H ≤ Z.G₀ := OptProblem.score_le_G₀ Z.good Z.ac hadm
  rw [OptProblem.score,hl,hn,Real.log_exp] at hu
  have hc : L ≤ optShiftCost p k := shift_cost A Z.good h.sz k
  linarith only [hu,mul_le_mul_of_nonneg_left hc Z.good.eta.1.le]

end OptResult
end R3

end

/-! Comparing the calibrated probability with the graph product. -/
noncomputable section
open scoped Classical
open Finset
namespace R3
open Opt Params

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : OptProblem I V} {p k : ℕ}

private theorem cal_exp {a u : ℝ} (ha : 0 < a) (hs : a ≤ 1/100) (hu : u ≤ a/20) :
    Real.exp u ≤ 1+a := by
  have hp : 0 < 1+a := by linarith
  rw [← Real.le_log_iff_exp_le hp]
  have hn := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hn
  have ht : (1+a)⁻¹ ≤ 1-u := by
    rw [inv_eq_one_div,div_le_iff₀ hp]
    nlinarith only [mul_le_mul_of_nonneg_right hu hp.le,ha,mul_le_mul_of_nonneg_left hs ha.le]
  linarith only [hn,ht]

private theorem close_avg {α : Type} [Fintype α] (P Q : Prob α) (f : α → ℝ) (hf : Mask f) :
    |P.avg f - Q.avg f| ≤ ∑ x, |P.w x - Q.w x| := by
  rw [Prob.avg,Prob.avg,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [← sub_mul,abs_mul,abs_of_nonneg (hf x).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf x).2

private theorem shiftCost_nn (p k : ℕ) : 0 ≤ optShiftCost p k :=
  mul_nonneg (by positivity) (add_nonneg (shift_pos p k) (by norm_num))

namespace OptResult
variable (Z : OptResult A)

theorem slack_le_prec (b : OptBudget p k Z) :
    optSlack p A ≤ optPrec p A := by
  have ht : 1 ≤ 100*((t p:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) (t p)]
  have ha := le_mul_of_one_le_left b.slack_small.1.le ht
  exact ha.trans ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right Z.good.refresh_rate.1.le)
    (by positivity)).trans b.credit)

theorem cal_numeric [Nonempty V] (h : OptScaled p k Z) (b : OptBudget p k Z)
    {Y : Prob (I → V)} (hy : Fitting.Fitted Z.Qtilde Y ∅ A.edges
      (sc p (optFitIndex A))⁻¹ (A.η^3)) :
    |Z.Q.avg (fun x => Real.log (Y.w x / A.prior.w x)) - Z.G₀| ≤ optSlack p A / 4 ∧
      (∑ x, |Y.w x - Z.W.w x|) ≤ Real.exp (-sc p 720) / 2 := by
  let G := Z.Q.avg (fun x => Real.log (Y.w x / A.prior.w x))
  let D := G - Z.G₀ + 5*(A.t+1:ℝ)^2*A.η
  let r := Real.exp (-sc p 720)
  obtain ⟨hY,ha,hD,htv⟩ := Z.thin_fit h b hy
  obtain ⟨H,hh,he⟩ := Z.shifted_field h b hy
  have hg : G-Z.G₀ ≤ A.η * optShiftCost p k := Z.fit_cost h hY ha hh he
  have hc : A.η * (optShiftCost p k + 10*((A.t:ℝ)+1)^2) ≤ r^4 := by
    unfold r
    rw [h.sz,← Real.exp_nat_mul]
    norm_num only [Nat.cast_ofNat,mul_neg]
    exact b.cal
  have hr : 0 < r := Real.exp_pos _
  have hr₁ : r ≤ 1/20 := by
    unfold r
    linarith only [b.cal_small,b.slack_small.2]
  have hη := Z.good.eta
  have h₂ : 0 ≤ A.η * optShiftCost p k := mul_nonneg hη.1.le (shiftCost_nn _ _)
  have hp : 1 ≤ ((A.t:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) A.t]
  have hx := le_mul_of_one_le_left hη.1.le hp
  have hd : D ≤ r^4 := by
    unfold D
    linarith only [hg,hc,hx,hη.1]
  have h₄ : A.η^4 ≤ r^4 :=
    (pow_le_of_le_one hη.1.le (show A.η ≤ 1 by linarith [hη.2]) (by decide : 4 ≠ 0)).trans
      (by linarith only [hc,h₂,hx,hη.1])
  constructor
  · have hh₁ : r^4 ≤ r := pow_le_of_le_one hr.le (by linarith) (by decide)
    have hh₂ : 20*r ≤ optSlack p A := b.cal_small
    apply abs_le.mpr
    change -(optSlack p A / 4) ≤ G-Z.G₀ ∧ G-Z.G₀ ≤ _
    change 0 ≤ G-Z.G₀ + _ at hD
    constructor <;> linarith only [hD,hg,h₂,hc,hx,hη.1,hh₁,hh₂,hr]
  · apply le_of_sq_le_sq _ (by positivity)
    have hu : 8*A.η^4 + 8*D ≤ 16*r^4 := by linarith only [hd,h₄]
    refine htv.trans (hu.trans ?_)
    have hj : r^2 ≤ (1/20:ℝ)^2 := by gcongr
    change 16*r^4 ≤ (r/2)^2
    linarith only [mul_le_mul_of_nonneg_right hj (sq_nonneg r),sq_nonneg r]

theorem cal_identity {Y : Prob (I → V)} (hy : Fitting.Fitted Z.Qtilde Y ∅ A.edges
      (sc p (optFitIndex A))⁻¹ (A.η^3)) :
    ∃ v : (I → V) → ℝ, (∀ x, |v x| ≤ (sc p (optFitIndex A))⁻¹) ∧
      ∀ x, Y.w x = Z.Γ univ x * Real.exp (v x) := by
  obtain ⟨v,m,hv,hm,he⟩ := hy.2
  simp only [Z.graph_eq] at he
  exact ⟨_,fun x => (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (fun i hi => (hv i hi).2.2 x)).trans hm),he⟩

theorem cal_score [Nonempty V] (h : OptScaled p k Z) (b : OptBudget p k Z)
    {Y : Prob (I → V)} (hy : Fitting.Fitted Z.Qtilde Y ∅ A.edges
      (sc p (optFitIndex A))⁻¹ (A.η^3)) :
    |Z.G₀ - Z.Q.avg (fun x => Real.log (Z.Γ univ x / A.prior.w x))| ≤ optSlack p A := by
  obtain ⟨v,hv,he⟩ := Z.cal_identity hy
  have hY := (Z.thin_fit h b hy).1
  have hf : Z.Q.avg (fun x => Real.log (Y.w x / A.prior.w x)) =
      Z.Q.avg (fun x => Real.log (Z.Γ univ x / A.prior.w x)) + Z.Q.avg v := by
    rw [← Prob.avg_add]
    refine avg_eq fun x hx => ?_
    have hp := Prob.ac_pos hY hx
    rw [he] at hp
    have hg := pos_of_mul_pos_left hp (Real.exp_pos _).le
    rw [he, mul_div_right_comm, Real.log_mul
      (div_pos hg (Prob.ac_pos Z.ac hx)).ne' (Real.exp_pos _).ne',Real.log_exp]
  have h₁ := (Z.cal_numeric h b hy).1
  rw [hf,abs_le] at h₁
  have h₂ := Z.Q.avg_le (f:=v) fun x => (abs_le.mp (hv x)).2
  have h₃ := Z.Q.le_avg (f:=v) fun x => (abs_le.mp (hv x)).1
  apply abs_le.mpr
  constructor <;> linarith only [h₁.1,h₁.2,h₂,h₃,b.fit_small,b.slack_small.1]

theorem cal_masks [Nonempty V] (h : OptScaled p k Z) (b : OptBudget p k Z)
    {Y : Prob (I → V)} (hy : Fitting.Fitted Z.Qtilde Y ∅ A.edges
      (sc p (optFitIndex A))⁻¹ (A.η^3)) (f : (I → V) → ℝ) (hf : Mask f) :
    Z.W.avg f ≤ (1 + optPrec p A) * (Prob.pi Z.ν).avg
      (fun x => mulF Z.K A.edges x * f x) + Real.exp (-sc p 720) ∧
    (Prob.pi Z.ν).avg (fun x => mulF Z.K A.edges x * f x) ≤
      (1 + optPrec p A) * Z.W.avg f + Real.exp (-sc p 720) := by
  obtain ⟨v,hv,he⟩ := Z.cal_identity hy
  have ht := abs_le.mp ((close_avg Y Z.W f hf).trans (Z.cal_numeric h b hy).2)
  let a := 1 + optPrec p A
  have ha : 0 ≤ a := by unfold a; linarith [b.prec_small.1]
  have hn (x) : 0 ≤ Z.Γ univ x := by
    rw [Z.gamma_full]
    exact mul_nonneg ((Prob.pi _).nn _) (prod_nonneg fun i hi => ((Z.bounded h b i hi).2 x).1)
  have h₁ (x) : Real.exp (v x) ≤ a ∧ Real.exp (-v x) ≤ a := by
    have hv' := abs_le.mp (hv x)
    have hu : 1 + optSlack p A ≤ a := add_le_add_right (Z.slack_le_prec b) _
    constructor <;> refine le_trans (cal_exp b.slack_small.1 b.slack_small.2 ?_) hu <;>
      linarith only [hv'.1,hv'.2,b.fit_small]
  have eq : (Prob.pi Z.ν).avg (fun x => mulF Z.K A.edges x * f x) =
      ∑ x, Z.Γ univ x * f x := by
    simp only [Prob.avg,Z.gamma_full,mul_assoc]
  rw [eq]
  constructor
  · have hu : Y.avg f ≤ a * ∑ x, Z.Γ univ x * f x := by
      rw [Prob.avg,mul_sum]
      refine sum_le_sum fun x _ => ?_
      rw [he,mul_comm (Z.Γ _ _),mul_assoc]
      exact mul_le_mul_of_nonneg_right (h₁ x).1 (mul_nonneg (hn _) (hf x).1)
    unfold a at hu
    linarith only [hu,ht.1,Real.exp_pos (-sc p 720)]
  · have hu : (∑ x, Z.Γ univ x * f x) ≤ a * Y.avg f := by
      rw [Prob.avg,mul_sum]
      refine sum_le_sum fun x _ => ?_
      have hh := mul_le_mul_of_nonneg_right (h₁ x).2 (mul_nonneg (Y.nn x) (hf x).1)
      rw [he,← mul_assoc,← mul_rotate',← mul_assoc (Real.exp (v x)),← Real.exp_add,add_neg_cancel,Real.exp_zero] at hh
      simpa [he] using hh
    have hr : a * (Real.exp (-sc p 720) / 2) ≤ Real.exp (-sc p 720) := by
      have ha₂ : a ≤ 2 := by unfold a; linarith [b.prec_small.2]
      nlinarith only [mul_le_mul_of_nonneg_right ha₂ (Real.exp_pos (-sc p 720)).le]
    change _ ≤ a * _ + _
    linarith only [hu,mul_le_mul_of_nonneg_left ht.2 ha,hr]

end OptResult
end R3

end

/-! Rewriting the energy in terms of the shifted pair scores. -/
noncomputable section
open scoped Classical
open Finset
namespace R3
open Opt Params

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] {A : OptProblem I V}
variable {p k : ℕ}

theorem Opt.incident_aggregate (A : OptProblem I V) (h : A.Good)
    {f : I → ℝ} (hf : ∀ i, 0 ≤ f i) :
    (∑ e ∈ A.edges, ∑ i ∈ e, A.b i * f i) ≤ ∑ i, A.α i * f i := by
  have he (e : Finset I) : (∑ i ∈ e, A.b i * f i) =
      ∑ i, (if i ∈ e then A.b i else 0) * f i := by
    simp only [ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]
  simp_rw [he]
  rw [sum_comm]
  exact sum_le_sum fun i _ => by
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_incident A h i) (hf i)

namespace OptResult
variable (Z : OptResult A)

def localRate (i : I) (x : I → V) := Real.log ((Z.ν i).w (x i) / (A.π i).w (x i))
def linkRate (e : Finset I) (x : I → V) := Real.log (Z.K e x)

theorem local_upper (i : I) :
    Z.Q.avg (Z.localRate i) ≤ KL (Z.Q.marg i) (A.π i) := by
  have hn := KL_nonneg (ac_marg Z.ac_nu i)
  have h : Z.Q.avg (Z.localRate i) =
      KL (Z.Q.marg i) (A.π i) - KL (Z.Q.marg i) (Z.ν i) := by
    rw [KL,KL,log_push_single,log_push_single,← Prob.avg_sub]
    refine avg_eq fun x hx => ?_
    have hp := pi_pos (Prob.ac_pos Z.ac hx) i
    have hν := pi_pos (Prob.ac_pos Z.ac_nu hx) i
    have hq := hx.trans_le (Z.Q.marg_ge i x)
    rw [localRate,Real.log_div hν.ne' hp.ne',Real.log_div hq.ne' hp.ne',
      Real.log_div hq.ne' hν.ne']
    ring
  rw [h]
  exact sub_le_self _ hn

theorem local_lower (i : I) :
    KL (Z.Q.marg i) (A.π i) ≤ Z.Q.avg (Z.localRate i) + 2*A.γ := by
  rw [KL,log_push_single,← Z.Q.avg_const (2*A.γ),← Prob.avg_add]
  apply Z.Q.avg_mono_w
  intro x hx
  have hp := pi_pos (Prob.ac_pos Z.ac hx) i
  have hν := pi_pos (Prob.ac_pos Z.ac_nu hx) i
  have hq := hx.trans_le (Z.Q.marg_ge i x)
  have hγ := Z.good.refresh_rate
  have hh : 0 < 1-A.γ := by linarith [hγ.2]
  have h₁ := Real.log_le_log (mul_pos hh hq) (Z.q_lower _ _)
  rw [Real.log_mul hh.ne' hq.ne'] at h₁
  rw [localRate, Real.log_div hq.ne' hp.ne',Real.log_div hν.ne' hp.ne']
  linarith only [h₁,log_near hγ.1.le hγ.2]

theorem graph_rate :
    Z.Q.avg (fun x => Real.log (Z.Γ univ x / A.prior.w x)) =
      (∑ i, Z.Q.avg (Z.localRate i)) + ∑ e ∈ A.edges, Z.Q.avg (Z.linkRate e) := by
  rw [← Prob.avg_sum,← Prob.avg_sum,← Prob.avg_add]
  refine avg_eq fun x hx => ?_
  have hp := Prob.ac_pos Z.ac hx
  have hν := Prob.ac_pos Z.ac_nu hx
  have hm : 0 < mulF Z.K A.edges x := prod_pos fun i hi => Z.K_pos hx hi
  rw [Z.gamma_full,mul_div_right_comm,Real.log_mul (div_pos hν hp).ne' hm.ne',
    Real.log_div hν.ne' hp.ne']
  change Real.log (∏ i, (Z.ν i).w (x i)) - Real.log (∏ i, (A.π i).w (x i)) +
    Real.log (∏ e ∈ A.edges, Z.K e x) = _
  rw [Real.log_prod (fun i _ => (pi_pos hν i).ne'),Real.log_prod (fun i _ => (pi_pos hp i).ne'),
    Real.log_prod (fun _ he => (Z.K_pos hx he).ne'),← sum_sub_distrib]
  exact congrArg (· + _) (sum_congr rfl fun i _ =>
    (Real.log_div (pi_pos hν i).ne' (pi_pos hp i).ne').symm)

theorem edge_rate {e} (he : e ∈ A.edges) :
    Z.Q.avg (Z.d e) + Z.Q.avg (fun x => A.c e * Real.log (Z.M e x)) ≤
      A.β * Z.Q.avg (Z.linkRate e) + ∑ i ∈ e, A.b i * KL (Z.Q.marg i) (A.π i) := by
  have hc := sum_le_sum (s:=e) (fun i _ =>
    mul_le_mul_of_nonneg_left (Z.local_upper i) (Z.good.b_pos i).le)
  apply le_trans _ (add_le_add (le_refl _) hc)
  rw [← Prob.avg_add,← Prob.avg_const_mul]
  simp_rw [← Prob.avg_const_mul]
  rw [← Z.Q.avg_sum e (fun i x => A.b i * Z.localRate i x),← Prob.avg_add]
  apply le_of_eq
  refine avg_eq fun x hx => ?_
  rw [d,Z.mdagger_log hx he]
  unfold linkRate localRate
  ring

theorem discount_base :
    Z.Q.avg (A.charge Z.M) + (∑ e ∈ A.edges, Z.Q.avg (Z.d e)) +
      ∑ i, (A.β-A.α i) * KL (Z.Q.marg i) (A.π i) ≤
      A.β * Z.Q.avg (fun x => Real.log (Z.Γ univ x / A.prior.w x)) + 2*(A.t:ℝ)*A.γ := by
  have he := sum_le_sum (s:=A.edges) (fun _ he => Z.edge_rate he)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,
    ← Z.Q.avg_sum A.edges (fun e x => A.c e * Real.log (Z.M e x))] at he
  have hi := incident_aggregate A Z.good (fun i => KL_nonneg (ac_marg Z.ac i))
  have hl := sum_le_sum (s:=univ) (fun i _ => Z.local_lower i)
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at hl
  have ht : (Fintype.card I:ℝ) ≤ A.t := by exact_mod_cast Nat.le_of_lt Z.good.size
  have hd : A.β * (Fintype.card I:ℝ) ≤ A.t :=
    (mul_le_of_le_one_left (by positivity) (by linarith [Z.good.beta.2])).trans ht
  rw [Z.graph_rate]
  unfold OptProblem.charge
  simp only [sub_mul,sum_sub_distrib,← mul_sum]
  linarith only [he,hi,mul_le_mul_of_nonneg_left hl Z.good.beta.1.le,
    mul_le_mul_of_nonneg_right hd Z.good.refresh_rate.1.le]

theorem lowerprice_aux (h : OptScaled p k Z) (b : OptBudget p k Z)
    (hg : |Z.G₀ - Z.Q.avg (fun x => Real.log (Z.Γ univ x / A.prior.w x))| ≤ optSlack p A) :
    Z.R + (∑ e ∈ A.edges, Z.Q.avg (Z.d e)) ≤ Z.E + optPrec p A ∧
      Z.R + A.g * (∑ e ∈ pairs A.old, Z.Q.avg (fun x => max 0 (Real.log (Z.K e x)))) ≤
        Z.E + 2 * (A.t:ℝ)^2 * A.g + optPrec p A := by
  have h₁ : Z.R + (∑ e ∈ A.edges, Z.Q.avg (Z.d e)) ≤
      Z.E + optSlack p A + 2*(A.t:ℝ)*A.γ := by
    unfold R E OptProblem.residual OptProblem.energy OptProblem.valueAt
    have hm := mul_le_mul_of_nonneg_left (abs_le.mp hg).1 Z.good.beta.1.le
    unfold G₀ at hm
    have ht := mul_le_mul_of_nonneg_right Z.good.beta.2.le b.slack_small.1.le
    linarith only [Z.discount_base,hm,ht,b.slack_small.1]
  have ht : 0 ≤ (A.t:ℝ) := Nat.cast_nonneg _
  have hγ := Z.good.refresh_rate.1.le
  have hs := b.slack_small.1.le
  have hc := b.credit
  rw [← h.sz] at hc
  have h₂ : optSlack p A + 2*(A.t:ℝ)*A.γ + 4*(A.t:ℝ)^2*A.γ ≤ optPrec p A := by
    refine le_trans ?_ hc
    linarith only [hγ,hs,mul_nonneg ht hs,mul_nonneg ht hγ,
      mul_nonneg (sq_nonneg (A.t:ℝ)) hs,mul_nonneg (sq_nonneg (A.t:ℝ)) hγ]
  constructor
  · linarith only [h₁,h₂,mul_nonneg (sq_nonneg (A.t:ℝ)) hγ]
  · linarith only [h₁,h₂,Z.score_tail_sum]

theorem lower_of_old (h : OptScaled p k Z) (b : OptBudget p k Z)
    (ho : Z.R + A.g * (∑ e ∈ pairs A.old,
        Z.Q.avg (fun x => max 0 (Real.log (Z.K e x)))) ≤
      Z.E + 2 * (A.t:ℝ)^2 * A.g + optPrec p A) : -1 ≤ Z.E := by
  have ht := b.old_floor
  rw [← h.sz] at ht
  have hn : 0 ≤ A.g * (∑ e ∈ pairs A.old,
      Z.Q.avg (fun x => max 0 (Real.log (Z.K e x)))) :=
    mul_nonneg Z.good.gap.1.le (sum_nonneg fun _ _ => Z.Q.avg_nonneg fun _ => le_max_left _ _)
  linarith only [Z.R_nonneg,hn,ho,ht,Z.good.gap.1,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) A.t) Z.good.gap.1.le]

end OptResult
end R3

end

/-! All bounds for the optimizing block, given its triple upper comparison. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3
open Opt Params

theorem opt_finalize_at : ∀ᶠ p : ℕ in atTop, OptFuAt p → OptAt p := by
  filter_upwards [opt_budget_at,opt_tests_at,opt_fit_at,opt_face_lower_at] with
    p hbud htests hfit hfl hfu I V _ _ _ _ k hk hkp A Z h
  have b := hbud I V k hk hkp A Z h
  obtain ⟨Y,hY⟩ := hfit I V k A Z h b
  have hg := Z.cal_score h b hY
  have hm := Z.cal_masks h b hY
  have hu : OptUpper p Z := fun f hf => (hm f hf).1
  obtain ⟨hb,hν,hξ⟩ := htests hfu hfl I V k hk hkp A Z h b hu
  obtain ⟨hprice,hold⟩ := Z.lowerprice_aux h b hg
  have hr := fun e he => Z.rect_bounds h b e he (Z.raw_rect e he)
  exact ⟨Z.lower_of_old h b hold,Z.nu_dom h b,Z.q_dom h b,Z.bounded h b,hb,
    fun e he => (hr e he).1,fun e he => (hr e he).2.1,hν,hξ,
    fun i L hL hl ξ hξ e he => (hr e he).2.2.2 i L hL hl ξ hξ,
    hg.trans (Z.slack_le_prec b),hprice,hold,hu,fun f hf => (hm f hf).2,
    Z.inputcaps h b hprice hold Z.d_neg (Z.mdagger_cap b)⟩

end R3

end

/-! Optimal finite blocks on the asymptotic regime for triples. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3

theorem opt_at : ∀ᶠ p : ℕ in atTop, OptAt p := by
  filter_upwards [opt_finalize_at,opt_fu_at] with p h hf
  exact h hf

end R3

end
