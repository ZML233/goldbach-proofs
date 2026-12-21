import Conjectures.Cuts.Refute7e056058e0767656293a7779.P011
import Conjectures.Cuts.Refute7e056058e0767656293a7779.P016
import Conjectures.Cuts.Refute7e056058e0767656293a7779.P017

/-! Weights on new pairs after insertion, with one-sided tests on every
retained pair. See Hexagon 2612.02598v2, sections 8 and 12. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Pressure
open Params

namespace Insertion

variable {p k : ℕ}

private lemma tau_pos (p : ℕ) : 0 < weightTol p := by
  have ht : 0 < (t p:ℝ) := sc_pos p 3
  unfold weightTol
  positivity

private lemma tau_small (p : ℕ) : weightTol p ≤ 1/10 := by
  have ht : 1 ≤ (t p:ℝ) := sc_one p 3
  exact one_div_le_one_div_of_le (by norm_num)
    ((show (10:ℝ) ≤ 100 * t p by linarith).trans (le_self_pow₀ (by linarith) (by decide)))

private lemma tol_inv (hp : 10000 ≤ p) : 1 / vbase p ≤ weightTol p := by
  have h : sc p 90 ≤ vbase p := sc_mono (by omega) (by decide)
  rw [one_div]
  exact (inv_le_inv₀ (sc_pos p 800) (sc_pos p 90)).mpr h |>.trans
    (by linarith [Certification.tol_large hp, inv_pos.mpr (sc_pos p 90)])

private lemma deficit_nn (p : ℕ) : 0 ≤ weightLoss p := by
  unfold weightLoss alphaZero beta vbase
  have h := sc_pos p 80
  have h' := sc_pos p 800
  positivity

private lemma deficit_fine (hp : 10000 ≤ p) :
    weightLoss p * (24000 * vbase p) ≤ 1 / vbase p := by
  have hv : 0 < vbase p := sc_pos _ _
  have hs : sc p 80 ≤ vbase p := sc_mono (by omega) (by decide)
  have hlarge : 1000 ≤ vbase p := (by norm_num : (1000:ℝ) ≤ 10000).trans
    ((Promotion.large_t hp).trans (sc_mono (by omega : 1 ≤ p) (by decide : 3 ≤ 800)))
  have ha : (48000:ℝ) ≤ vbase p ^ 7 := by
    exact (show (48000:ℝ) ≤ vbase p ^ 2 by nlinarith).trans
      (pow_le_pow_right₀ (sc_one ..) (by decide))
  have hb : 48000 * sc p 80 ≤ vbase p ^ 8 :=
    (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 48000)).trans
      ((mul_le_mul_of_nonneg_right ha hv.le).trans_eq (pow_succ _ 7).symm)
  rw [weightLoss,alphaZero,beta,div_inv_eq_mul]
  field_simp
  linarith only [hb]

private lemma deficit_price (hp : 10000 ≤ p) : weightLoss p ≤ weightTol p / 1000 := by
  have hs : 1000 ≤ 24000 * vbase p := by linarith [show 1 ≤ vbase p from sc_one ..]
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<1000)]
  exact (mul_le_mul_of_nonneg_left hs (deficit_nn p)).trans ((deficit_fine hp).trans (tol_inv hp))

private lemma deficit_ku (hp : 10000 ≤ p) :
    (1+weightTol p) * Real.exp ((weightLoss p+weightLoss p)*(2*sharp p+10)) ≤
      1+4*weightTol p := by
  have hv : 1 ≤ vbase p := sc_one ..
  have hs : sharp p ≤ vbase p := sc_mono (by omega) (by decide)
  have h₁ : (weightLoss p+weightLoss p)*(2*sharp p+10) ≤ weightTol p := by
    refine le_trans ?_ ((deficit_fine hp).trans (tol_inv hp))
    rw [← two_mul,mul_right_comm _ (weightLoss p),mul_comm _ (weightLoss p)]
    exact mul_le_mul_of_nonneg_left (by linarith) (deficit_nn p)
  have ht := tau_pos p
  have hu := tau_small p
  have h₂ := (Real.exp_le_exp.mpr h₁).trans
    (Real.exp_bound_div_one_sub_of_interval ht.le (by linarith))
  refine (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 1 + weightTol p)).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ (by linarith)]
  nlinarith

private lemma old_shift (hp : 10000 ≤ p) (k : ℕ) :
    alphaOne p k * (rCost p k + 2) ≤ 1 / vbase p ^ 2 := by
  have hv : 0 < vbase p := sc_pos ..
  have hr := r_pos p k
  have h₁ : 2 ≤ vbase p := sc_two (by omega) _
  have hh : 4 ≤ vbase p ^ 28 :=
    (show (4:ℝ) ≤ vbase p ^ 2 by nlinarith).trans
      (pow_le_pow_right₀ (sc_one ..) (by decide))
  rw [alphaOne]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hh hr.le,r_one p k]

private lemma packet_bounds (p : ℕ) {c : ℝ} (hc : 0 < c)
    (hc' : c ≤ beta p) :
    2 * weightLoss p ≤ (alphaPacket p / (t p:ℝ)) / c := by
  have ht : (0:ℝ) < t p := sc_pos p 3
  have hv : 0 < vbase p := sc_pos ..
  have hb : 0 < beta p := inv_pos.mpr (sc_pos ..)
  refine le_trans ?_ (div_le_div_of_nonneg_left
    (by unfold alphaPacket; positivity) hc hc')
  rw [weightLoss,alphaZero,alphaPacket]
  field_simp
  norm_num

private lemma multiplier (p m : ℕ) (hm : (m:ℝ) ≤ (t p:ℝ)^2) :
    (1+4*weightTol p)^m ≤ 1+1/4 := by
  have ht : 1 ≤ (t p : ℝ) := sc_one p 3
  have ht₀ : (0:ℝ) < t p := sc_pos p 3
  let x := (100*(t p:ℝ))^5/4
  have hx : 0 < x := by unfold x; positivity
  have he : 4*weightTol p = x⁻¹ := by unfold x weightTol; field_simp
  rw [he]
  apply Promotion.weak_power m hx (by norm_num)
  unfold x
  rw [div_le_iff₀ (by positivity)]
  have hh := pow_le_pow_right₀ ht (by decide : 2 ≤ 5)
  rw [mul_pow]
  linarith

private lemma residual (hp : 10000 ≤ p) (m : ℕ) (hm : (m:ℝ) ≤ (t p:ℝ)^2) :
    (m:ℝ) * Real.exp (m * cap p - sharp p) ≤ 1/4 := by
  have hl : 1000 ≤ cap p :=
    (by norm_num : (1000:ℝ) ≤ 10000).trans ((Promotion.large_t hp).trans
      (sc_mono (by omega : 1 ≤ p) (by decide : 3 ≤ 400)))
  have ht : (t p:ℝ) ≤ cap p := sc_mono (by omega : 1 ≤ p) (by decide : 3 ≤ 400)
  have hm' := hm.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ht 2)
  have hs : (m:ℝ)*cap p+4*m ≤ sharp p := by
    have he : cap p ^ 4 ≤ sharp p := sc_pow_le (by omega) (by decide) (by omega)
    calc
      _ = (m:ℝ)*(cap p+4) := by ring
      _ ≤ cap p ^ 2 * cap p ^ 2 := mul_le_mul hm' (by nlinarith) (by linarith) (sq_nonneg _)
      _ = cap p ^ 4 := by ring
      _ ≤ _ := he
  rw [show (m:ℝ)*cap p - sharp p = -(sharp p - m*cap p) by ring,Real.exp_neg,
    ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith [Real.add_one_le_exp (sharp p - m*cap p)]

section Analytic
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
    {B : OptProblem I V} {s t' : I}

private lemma ratio_top (h : B.Good) (i : I) (e : Finset I) : B.b i / B.c e < 1 := by
  rw [div_lt_one (h.c_pos _)]
  refine (div_le_self (h.small i).1.le
    (by exact_mod_cast h.t_pos : (1:ℝ) ≤ B.t)).trans_lt ?_
  unfold OptProblem.c
  split <;> linarith [(h.small i).2,h.gap.2,h.beta.1]

private theorem weight_price (hp : 10000 ≤ p) (h : B.Good) (ht : B.t = t p)
    (hβ : B.β = beta p) (hst : s ≠ t') (hs : B.α s = alphaPacket p)
    (ht' : B.α t' = alphaPacket p)
    {w : V → V → ℝ} (hw : Weight p (dCost p k) (B.π s) (B.π t') w) :
    Price B.π {s,t'} (B.c {s,t'}) B.b
      (fun x => w (x s) (x t') / (1+2*weightTol p)) := by
  let e : Finset I := {s,t'}
  let den := 1+2*weightTol p
  have hd : 0 < den := by unfold den; linarith [tau_pos p]
  refine price_of_pair_norm hst (h.c_pos _) (fun x y => w x y / den)
    (fun x y => div_nonneg (hw.nn x y) hd.le) ?_
  intro f g hf hg hf' hg'
  have hs₁ : 2*weightLoss p ≤ B.b s / B.c e := by
    rw [OptProblem.b, hs, ht]
    exact packet_bounds p (h.c_pos _) ((h.c_le _).trans_eq hβ)
  have hs₂ : 2*weightLoss p ≤ B.b t' / B.c e := by
    rw [OptProblem.b, ht', ht]
    exact packet_bounds p (h.c_pos _) ((h.c_le _).trans_eq hβ)
  have hu := rect_price_norm _ _ w hw.nn (tau_pos p) (tau_small p)
    (deficit_nn p) (deficit_nn p) (deficit_price hp) (deficit_price hp)
    hs₁ hs₂ (ratio_top h _ _) (ratio_top h _ _) hw.rect f g hf hg hf' hg'
  let H (z : V × V) := w z.1 z.2 * (f z.1)^(1-B.b s/B.c e) * (g z.2)^(1-B.b t'/B.c e)
  have ht₁ : ((B.π s).prod (B.π t')).avg H / den ≤ 1 :=
    (div_le_iff₀ hd).mpr (by rw [one_mul]; exact hu)
  rw [div_eq_mul_inv, ← Prob.avg_mul] at ht₁
  refine le_of_eq_of_le ?_ ht₁
  congr 1
  funext z
  unfold H e
  ring

private lemma weight_ku (hp : 10000 ≤ p) {π : I → Prob V}
    (hst : s ≠ t') {w : V → V → ℝ} (hw : Weight p (dCost p k) (π s) (π t') w)
    {G : Fac I V} (hg : ∀ x, G {s,t'} x = w (x s) (x t')) :
    KU π G {s,t'} (1+4*weightTol p) (sharp p) := by
  have hd := tau_pos p
  have hrect (U W : V → Prop) :
      (Prob.pi π).avg (fun x => if U (x s) ∧ W (x t') then G {s,t'} x else 0) ≤
        (1+4*weightTol p) * (π s).mass U * (π t').mass W + Real.exp (-sharp p) := by
    simp_rw [hg]
    rw [Opt.pair_avg π hst (fun x y => if U x ∧ W y then w x y else 0)]
    exact (hw.rect U W).trans (Exposure.rect_relax (by positivity)
      (by linarith [tau_small p]) ((π s).mass_nonneg _) ((π s).mass_le_one _)
      ((π t').mass_nonneg _) ((π t').mass_le_one _)
      ⟨deficit_nn _,Certification.loss_small hp⟩ ⟨deficit_nn _,Certification.loss_small hp⟩
      (sc_one ..) (deficit_ku hp))
  intro u hu
  have hm := Exposure.masks_lift (Prob.pi π) (π s) (π t') (fun x => x s)
    (fun x => x t') (G {s,t'}) (c:=1+4*weightTol p) (d:=1) (e:=1) (r:=Real.exp (-sharp p))
    (by positivity) zero_le_one le_rfl zero_le_one le_rfl
    (fun U W => by simpa only [Real.rpow_one] using hrect U W)
    (u s) (u t') (hu s (by simp)) (hu t' (by simp))
  simpa only [maskOne,prod_pair hst,Real.rpow_one,mul_assoc] using hm

end Analytic

section Cells
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
    {B : OptProblem I V} {s t' : I}

private def reduced (p : ℕ) (G : Fac I V) : Fac I V :=
  fun e x => G e x / (1+2*weightTol p)

private structure Pay (p k : ℕ) (B : OptProblem I V) (G : Fac I V) (e : Finset I) : Prop where
  raw : Depends e (G e) ∧ ∀ x, 0 ≤ G e x ∧ G e x ≤ Real.exp (cap p)
  upper : KU B.π G e (1+4*weightTol p) (sharp p)
  net : Depends e (reduced p G e) ∧
    (∀ x, 0 ≤ reduced p G e x ∧ reduced p G e x ≤ Real.exp (B.L e)) ∧
    Price B.π e (B.c e) B.b (reduced p G e)
  paid : ∀ x, 0 < G e x → 0 < reduced p G e x ∧
    B.β * Real.log (G e x) - B.c e * Real.log (reduced p G e x) ≤ dCost p k + 1

private lemma make_pay {G : Fac I V} {e : Finset I}
    (hg : B.Good)
    (hdep : Depends e (G e))
    (hcap : ∀ x, 0 ≤ G e x ∧ G e x ≤ Real.exp (cap p) ∧ G e x ≤ Real.exp (B.L e))
    (hp : Price B.π e (B.c e) B.b (reduced p G e))
    (hu : KU B.π G e (1+4*weightTol p) (sharp p))
    (hc : ∀ x, 0 < G e x → (B.β-B.c e)*Real.log (G e x) ≤ dCost p k) :
    Pay p k B G e := by
  let z := 1+2*weightTol p
  have hz : 1 ≤ z := by unfold z; linarith [tau_pos p]
  have hz₀ : 0 < z := zero_lt_one.trans_le hz
  refine ⟨⟨hdep,fun x => ⟨(hcap x).1,(hcap x).2.1⟩⟩,hu,
    ⟨fun x y hxy => congrArg (· / z) (hdep x y hxy), ?_,hp⟩,?_⟩
  · intro x
    exact ⟨div_nonneg (hcap x).1 hz₀.le,
      (div_le_self (hcap x).1 hz).trans (hcap x).2.2⟩
  · intro x hx
    refine ⟨div_pos hx hz₀,?_⟩
    change B.β * Real.log (G e x) - B.c e * Real.log (G e x/z) ≤ _
    rw [Real.log_div hx.ne' hz₀.ne']
    have hl : Real.log z ≤ 1 := by
      have h := tau_small p
      have ht := Real.log_le_sub_one_of_pos hz₀
      unfold z at *
      linarith
    have hm := mul_le_mul_of_nonneg_left hl (hg.c_pos e).le
    linarith only [hc x hx,hm,hg.c_le e,hg.beta.2]

private theorem unit_pay {G : Fac I V} {e : Finset I} (hg : B.Good) (he : e ∈ B.edges)
    (hu : ∀ x, G e x = 1) : Pay p k B G e := by
  have ht := tau_pos p
  refine make_pay hg (fun x y _ => (hu x).trans (hu y).symm) ?_ ?_ ?_ ?_
  · intro x
    rw [hu]
    exact ⟨zero_le_one,Real.one_le_exp_iff.mpr (sc_pos ..).le,Real.one_le_exp_iff.mpr (hg.caps e he)⟩
  · apply Price.lower (price_one B.π e (hg.c_pos e).le (fun j _ => (hg.b_pos j).le))
      (hg.c_pos e).le
    intro x
    rw [reduced,hu]
    exact div_le_self zero_le_one (by linarith)
  · intro u hm
    simp_rw [hu,one_mul]
    change (Prob.pi B.π).avg (fun x => ∏ j ∈ e, u j (x j)) ≤ _
    rw [Prob.avg_pi_prod]
    have hn : 0 ≤ ∏ j ∈ e, (B.π j).avg (u j) :=
      prod_nonneg fun j hj => (B.π j).avg_nonneg fun v => (hm j hj v).1
    exact (le_mul_of_one_le_left hn (by linarith)).trans
      (le_add_of_nonneg_right (Real.exp_pos _).le)
  · intro x _
    rw [hu,Real.log_one,mul_zero]
    exact (d_pos ..).le

private theorem edge_pay {G : Fac I V}
    (hp : 10000 ≤ p) (hg : B.Good) (ht : B.t = t p)
    (hβ : B.β = beta p) (hgap : B.g = gap p)
    (hst : s ≠ t') (hs : B.α s = alphaPacket p)
    (ht' : B.α t' = alphaPacket p)
    (hL : B.L {s,t'} = oldCap p) (hold : {s,t'} ⊆ B.old)
    {w : V → V → ℝ} (hw : Weight p (dCost p k) (B.π s) (B.π t') w)
    (he : ∀ x, G {s,t'} x = w (x s) (x t')) :
    Pay p k B G {s,t'} := by
  refine make_pay hg ?_ ?_ ?_ (weight_ku hp hst hw he) ?_
  · intro x y hxy
    rw [he,he,hxy s (by simp),hxy t' (by simp)]
  · intro x
    rw [he,hL]
    exact ⟨hw.nn _ _,(hw.cap _ _).trans (Real.exp_le_exp.mpr
      (sc_mono (p:=p) (by omega) (by decide : 280 ≤ 400))),hw.cap _ _⟩
  · have hz : reduced p G {s,t'} =
        fun x => w (x s) (x t') / (1+2*weightTol p) :=
      funext fun x => by rw [reduced,he]
    rw [hz]
    exact weight_price hp hg ht hβ hst hs ht' hw
  · intro x hx
    rw [he] at hx
    rw [he,OptProblem.c,ite_eq_left hold,sub_sub_cancel,hgap]
    exact hw.cost _ _ hx

end Cells

section Retained

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]

private lemma ku_weaken {ν : I → Prob V} {K G : Fac I V} {e : Finset I} {c d H : ℝ}
    (hk : KU ν K e c H) (hc : c ≤ d) (he : G e = K e) : KU ν G e d H := by
  intro u hu
  rw [he]
  exact (hk u hu).trans (add_le_add_left (mul_le_mul_of_nonneg_right hc
    (prod_nonneg fun i hi => (ν i).avg_nonneg fun x => (hu i hi x).1)) _)

private lemma dom_self (η : Prob V) (p k : ℕ) : η.dom (rCost p k+2) η := by
  intro x
  apply le_mul_of_one_le_left (η.nn _)
  exact Real.one_le_exp_iff.mpr (by linarith [r_pos p k])

variable {q n a : ℕ} {A B : OptProblem (Pos q n a) V} {Z : OptResult A}
    {L C : Finset (Role q n)} {r : Role q n} {i₀ : Fin a} {ξ : Fin a → Prob V}
    {e : Finset (Pos q n a)}

private lemma match_shift (hl : r ∈ L)
    (hd : ∀ j, (ξ j).dom (rCost p k + 2) (Z.ν (slot r i₀)))
    (hm : Set.InjOn (insertMap L r i₀) e) :
    ∃ η : Prob V, η.dom (rCost p k + 2) (Z.ν (slot r i₀)) ∧
      ∀ j ∈ e, (Function.update Z.ν (slot r i₀) η ∘ insertMap L r i₀) j =
        insertPrior Z L r i₀ ξ j := by
  let m := insertMap L r i₀
  let x := slot r i₀
  let ρ := insertPrior Z L r i₀ ξ
  have hpos (j : Pos q n a) (hj : m j = x) : (ρ j).dom (rCost p k+2) (Z.ν x) := by
    rw [← hj]
    rcases j with ⟨s,l⟩|j
    · by_cases h : s = r
      · subst s
        change (if r = r then ξ l else Z.ν (m (slot r l))).dom _ (Z.ν (m (slot r l)))
        rw [ite_eq_left rfl,show m (slot r l) = slot r i₀ from on_slot hl l]
        exact hd l
      · simp only [ρ,insertPrior,ite_eq_right h]
        exact dom_self _ _ _
    · exact dom_self _ _ _
  have hneg (j : Pos q n a) (hj : m j ≠ x) : Z.ν (m j) = ρ j := by
    rcases j with ⟨s,l⟩|j
    · have hne : s ≠ r := by rintro rfl; exact hj (on_slot hl l)
      simp only [ρ,insertPrior,ite_eq_right hne,m]
    · rfl
  by_cases h : ∃ j ∈ e, m j = x
  · obtain ⟨j,hj,hjx⟩ := h
    refine ⟨ρ j,hpos j hjx,?_⟩
    intro t ht
    change Function.update Z.ν x _ (m t) = ρ t
    by_cases hh : m t = x
    · have h' := hm ht hj (hh.trans hjx.symm)
      rw [hh, Function.update_self, h']
    · rw [Function.update_of_ne hh,hneg t hh]
  · refine ⟨Z.ν x,dom_self _ _ _,?_⟩
    intro t ht
    have htx : m t ≠ x := fun hx => h ⟨t,ht,hx⟩
    change Function.update Z.ν x _ (m t) = ρ t
    rw [Function.update_of_ne htx,hneg t htx]

variable [Nonempty V]

private lemma old_test (hp : 10000 ≤ p) (hz : Post p k Z) (ht : OptEstimates p k Z)
    (hl : r ∈ L) (ha : A.α (slot r i₀) = alphaOne p k)
    (hd : ∀ j, (ξ j).dom (rCost p k + 2) (Z.ν (slot r i₀)))
    (he : e ∈ Copies.retained (insertMap L r i₀) A.edges) :
    KU (insertPrior Z L r i₀ ξ) (relabelFac (insertMap L r i₀) Z.K) e
      (1+4*weightTol p) (sharp p) := by
  obtain ⟨he',hi⟩ := Copies.retained_iff.mp he
  obtain ⟨η,hη,hmatch⟩ := match_shift hl hd hi
  have hm := ht.shiftKU (slot r i₀) _ (by linarith [r_pos p k])
    (by rw [ha]; exact old_shift hp k) η hη _ he'
  have hr := hm.relabel hi (ht.bounded _ he').1
  have hle : 1+optPrec p A ≤ 1+4*weightTol p := by
    have hn : A.ω ≠ 0 := by rw [hz.penalty,omegaPrice]; exact (inv_pos.mpr (sc_pos ..)).ne'
    rw [optPrec, ite_eq_right hn]
    linarith [Certification.tol_large hp,tau_pos p]
  exact ku_weaken (PacketAttach.ku_same hmatch (relabel_depends _ _ _) hr) hle rfl

end Retained

section Assembly
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]

private lemma total_bound (hp : 10000 ≤ p) {B : OptProblem I V} {G : Fac I V}
    (hg : B.Good) (ht : B.t = t p) (hb : BoundedFac G B.edges (cap p))
    (hu : ∀ e ∈ B.edges, KU B.π G e (1+4*weightTol p) (sharp p)) :
    B.prior.avg (mulF G B.edges) ≤ 2 := by
  have hc (e : Finset I) (he : e ∈ B.edges) : e.card = 2 :=
    (mem_powersetCard.mp (mem_filter.mp he).1).2
  have ht' : Fintype.card I ≤ t p := (Nat.le_succ _).trans (hg.size.trans_eq ht)
  have hm : (B.edges.card:ℝ) ≤ (t p:ℝ)^2 := by
    have h₀ : B.edges.card ≤ (pairs (univ : Finset I)).card := card_le_card (filter_subset _ _)
    rw [pairs,card_powersetCard,card_univ] at h₀
    exact_mod_cast h₀.trans ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left ht' 2))
  have hv := graph_delete B.π G B.edges ∅ (1+4*weightTol p) (cap p) (sharp p)
    (fun _ : Empty => ∅) (fun _ => fun _ => 1) (empty_subset _) hc hb
    (by linarith [tau_pos p]) (sc_pos ..).le (by simpa using hu) (by simp) (by simp)
  simp only [sdiff_empty,prod_of_isEmpty,mul_one] at hv
  have hnil : (Prob.pi B.π).avg (fun x => mulF G ∅ x) = 1 := by simp [mulF,Prob.avg_one]
  rw [hnil] at hv
  refine hv.trans ?_
  exact (mul_le_mul (multiplier p _ hm)
    (add_le_add_right (residual hp _ hm) 1) (by positivity) (by norm_num)).trans (by norm_num)

variable {q n a : ℕ} {A : OptProblem (Pos q n a) V} {Z : OptResult A}
    {L C : Finset (Role q n)} {r : Role q n} {i₀ : Fin a} {ξ : Fin a → Prob V}
    {c : Finset V → Bool} {E : Fin q → V → V → Prop} {gate : Gate q n a V}
    {W : Fin a → Fin a → V → V → ℝ} {F : (Fin a → V) → Prop}

omit [Nonempty V] in
private lemma all_new (hp : 10000 ≤ p) (hz : Post p k Z)
    (hl : r ∈ L) (hf : A.future = future a L)
    (hw : Packet p k Z c E r i₀ ξ F W)
    (hg : (install p Z c E L C gate r i₀ ξ).Good)
    (e : Finset (Pos q n a)) (he : e ∈ (install p Z c E L C gate r i₀ ξ).edges) :
    Pay p k (install p Z c E L C gate r i₀ ξ) (insertPairs r W) e := by
  let B := install p Z c E L C gate r i₀ ξ
  by_cases h : ∃ s ∈ ordered a, cell r s = e
  · obtain ⟨s,hs,rfl⟩ := h
    have hlt : s.1 < s.2 := (mem_filter.mp hs).2
    have hne : slot r s.1 ≠ slot r s.2 := by simp [slot,hlt.ne]
    have ho (j : Fin a) : slot r j ∈ A.old := by
      rw [OptProblem.old,hf]
      simp [slot,hl]
    have ht : cell r s ⊆ A.old := by
      rw [cell]
      exact Finset.insert_subset (ho _) (Finset.singleton_subset_iff.mpr (ho _))
    have ht' : B.L (cell r s) = oldCap p := by
      change copyCap p A (insertMap L r i₀) (cell r s) = _
      rw [copyCap, ite_eq_left ht]
    have hal (j : Fin a) : B.α (slot r j) = alphaPacket p := by
      simp [B,install,target,insertRate,slot]
    have hpw : Weight p (dCost p k) (B.π (slot r s.1)) (B.π (slot r s.2)) (W s.1 s.2) := by
      simpa [B,install,target,insertPrior,slot] using hw.2.1 s.1 s.2 hlt
    exact edge_pay hp hg hz.sz hz.be hz.gap hne (hal _) (hal _) ht' ht hpw
      (ordered_pair hs W r)
  · exact unit_pay hg he (fun _ => by rw [insertPairs,dite_eq_right h])

end Assembly

end Insertion

open Insertion

def InsertChargeAt (p : ℕ) : Prop :=
  ∀ {q n a k : ℕ} {V : Type} [Fintype V] [Nonempty V]
    {A : OptProblem (Pos q n a) V} (Z : OptResult A),
    1 ≤ k → k ≤ p → 2 ≤ a → Post p k Z → OptEstimates p k Z →
    ∀ (c : Finset V → Bool) (E : Fin q → V → V → Prop)
      (L C : Finset (Role q n)) (gate : Gate q n a V) (r : Role q n) (i₀ : Fin a),
    r ∈ L → A.future = future a L → A.α (slot r i₀) = alphaOne p k →
    ∀ ξ : Fin a → Prob V,
      (∀ i, (ξ i).dom (rCost p k + 2) (Z.ν (slot r i₀))) →
      ∀ F W, Packet p k Z c E r i₀ ξ F W →
        let B := install p Z c E L C gate r i₀ ξ
        let m := insertMap L r i₀
        let K := insertPairs r W
        B.Good →
        (∃ M : Fac (Pos q n a) V, Extra A B m K M (fun _ => dCost p k + 1)) ∧
        BoundedFac (graph Z m K) B.edges (cap p) ∧
        B.prior.avg (mulF (graph Z m K) B.edges) ≤ 2

theorem insert_charge : ∀ᶠ p : ℕ in atTop, InsertChargeAt p := by
  filter_upwards [eventually_ge_atTop 10000] with p hp
  intro q n a k V _ _ A Z _ _ _ hz htest c E L C gate r i₀ hl hf ha ξ hd F W hw B m K hg
  have pay (e) (he : e ∈ B.edges) : Pay p k B K e := all_new hp hz hl hf hw hg _ he
  have hbound : BoundedFac (graph Z m K) B.edges (cap p) := by
    intro e he
    unfold graph
    split
    next h =>
      have hh := htest.bounded _ (Copies.retained_iff.mp h).1
      exact ⟨relabel_depends _ _ _,fun x => hh.2 (fillFrom m e x)⟩
    next => exact (pay _ he).raw
  refine ⟨⟨reduced p K, fun _ he => (pay _ (mem_sdiff.mp he).1).net,
    fun _ he => (pay _ (mem_sdiff.mp he).1).paid⟩,hbound,?_⟩
  refine total_bound hp hg hz.sz hbound ?_
  intro e he
  by_cases h : e ∈ Copies.retained m A.edges
  · exact ku_weaken (old_test hp hz htest hl ha hd h) le_rfl
      (show graph Z m K e = _ by rw [graph,ite_eq_left h])
  · exact ku_weaken (pay e he).upper le_rfl
      (show graph Z m K e = _ by rw [graph,ite_eq_right h])

end R3.Pressure

end

noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Pressure
open Params
def MovesAt (p : ℕ) : Prop :=
  ∀ {q n a k : ℕ} {V : Type} [Fintype V] [Nonempty V]
    {A : OptProblem (Pos q n a) V} (Z : OptResult A),
    1 ≤ k → k ≤ p → 2 ≤ a → Post p k Z → OptEstimates p k Z →
    ∀ (c : Finset V → Bool) (E : Fin q → V → V → Prop)
      (L C : Finset (Role q n)) (gate : Gate q n a V),
    C ⊆ L → A.future = future a L → A.hard = hard c E L C gate →
    (∀ (S : Finset (Role q n)) (rep : Role q n → Fin a) (sel : Option (Pos q n a)),
      S ⊆ L → (∀ y ∈ sel, y ∈ A.future) →
      Move Z (adjust p Z c E L C S gate rep sel) (relabel L S rep sel)) ∧
    (∀ (r : Role q n) (i₀ : Fin a), r ∈ L → r ∉ C → A.α (slot r i₀) = alphaOne p k →
      ∀ ξ : Fin a → Prob V,
      (∀ i, (ξ i).dom (rCost p k + 2) (Z.ν (slot r i₀))) →
      Move Z (install p Z c E L C gate r i₀ ξ) (insertMap L r i₀))

namespace Movement

variable {q n a p k : ℕ} {V : Type} [Fintype V] [Nonempty V]
    {A : OptProblem (Pos q n a) V} {Z : OptResult A}
    {L C : Finset (Role q n)} {c : Finset V → Bool} {E : Fin q → V → V → Prop}
    {gate : Gate q n a V}

section Free
omit [Nonempty V]

private lemma maps_old {m : Pos q n a → Pos q n a}
    (hf : ∀ j, m j ∈ A.future ↔ j ∈ A.future) (e : Finset (Pos q n a)) :
    e.image m ⊆ A.old ↔ e ⊆ A.old := by
  have hold (i : Pos q n a) : i ∈ A.old ↔ i ∉ A.future :=
    ⟨fun hi => (mem_sdiff.mp hi).2, fun hi => mem_sdiff.mpr ⟨mem_univ _,hi⟩⟩
  rw [image_subset_iff]
  exact ⟨fun h j hj => (hold j).mpr (mt (hf j).mpr ((hold _).mp (h j hj))),
    fun h j hj => (hold _).mpr (mt (hf j).mp ((hold _).mp (h hj)))⟩

private lemma maps_mixed {m : Pos q n a → Pos q n a}
    (hf : ∀ j, m j ∈ A.future ↔ j ∈ A.future) {e : Finset (Pos q n a)}
    (he : e ∈ A.edges) (ho : ¬ e ⊆ A.old) : e.image m ∈ A.edges := by
  obtain ⟨hp,ha⟩ := mem_filter.mp he
  have hc := (mem_powersetCard.mp hp).2
  have heq : e.image m ∩ A.future = (e ∩ A.future).image m := by
    ext i
    simp only [mem_image,mem_inter]
    constructor
    · rintro ⟨⟨j,hj,rfl⟩,hm⟩
      exact ⟨j,⟨hj,(hf j).mp hm⟩,rfl⟩
    · rintro ⟨j,⟨hj,hm⟩,rfl⟩
      exact ⟨⟨j,hj,rfl⟩,(hf j).mpr hm⟩
  apply mem_filter.mpr
  refine ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,?_⟩
  · obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp hc
    have hn : m i ≠ m j := by
      intro h
      have ht : i ∈ A.future ↔ j ∈ A.future := by rw [← hf i,h,hf j]
      by_cases hi : i ∈ A.future
      · have hsub : ({i,j} : Finset (Pos q n a)) ⊆ A.future := Finset.insert_subset hi (singleton_subset_iff.mpr (ht.mp hi))
        rw [OptProblem.allowed,inter_eq_left.mpr hsub,card_pair hij] at ha
        omega
      · exact ho (Finset.insert_subset (mem_sdiff.mpr ⟨mem_univ _,hi⟩)
          (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _,mt ht.mpr hi⟩)))
    simp [hn]
  · unfold OptProblem.allowed
    rw [heq]
    exact card_image_le.trans ha

private lemma copy_cap_ok (hz : Post p k Z)
    {m : Pos q n a → Pos q n a} (hf : ∀ j, m j ∈ A.future ↔ j ∈ A.future)
    {e : Finset (Pos q n a)} (he : e ∈ Copies.retained m A.edges) :
    copyCap p A m e = A.L (e.image m) := by
  unfold copyCap
  split
  · rename_i ho
    have h₁ := (mem_filter.mp (Copies.retained_iff.mp he).1).1
    exact (hz.old _ (mem_powersetCard.mpr
      ⟨(maps_old hf _).mpr ho,(mem_powersetCard.mp h₁).2⟩)).symm
  · rfl

private lemma move_case (hz : Post p k Z) (hb : OptBudget p k Z)
    (hc : C ⊆ L) (hA : A.future = future a L) (m : Pos q n a → Pos q n a)
    (hf : ∀ j, m j ∈ A.future ↔ j ∈ A.future)
    (π : Pos q n a → Prob V) (α : Pos q n a → ℝ)
    (ha : ∀ j, 0 < α j ∧ α j < A.β/2) (hg : ∀ j, A.α (m j) ≤ α j)
    (hd : ∀ j, ∃ r : ℝ, 0 ≤ r ∧ (π j).dom r (Z.ν (m j)) ∧ A.α (m j)*r ≤ 1) :
    Move Z (target A A.future (hard c E L C gate) π α (copyCap p A m)) m := by
  let B := target A A.future (hard c E L C gate) π α (copyCap p A m)
  have hco (e) : B.c e = A.c (e.image m) := by
    unfold OptProblem.c
    change (if e ⊆ A.old then A.β-A.g else A.β) = _
    simp only [maps_old hf]
  refine ⟨?_,rfl,retained_edges m (fun j hj => (hf j).mpr hj),
    fun e _ => (hco e).le, ?_,fun _ he => (copy_cap_ok hz hf he).ge,?_,hd,?_⟩
  · intro hx
    refine ⟨Z.good.size,Z.good.futures,Z.good.beta,Z.good.gap,ha,Z.good.eta,
      Z.good.refresh_rate,le_rfl,?_,empty_subset _,hx,?_⟩
    · intro e he
      change 0 ≤ copyCap p A m e
      unfold copyCap
      split
      · exact (sc_pos ..).le
      · rename_i hn
        exact Z.good.caps _ (maps_mixed hf he hn)
    · intro x hy
      have ho : A.old = old a L := by
        rw [OptProblem.old,hA,future]
        simp
      apply hard_splice hc
      intro j hj
      obtain ⟨y,hy,he⟩ := hy j (hA.symm ▸ hj)
      refine ⟨y,hy,?_⟩
      change ∀ i ∈ insert j A.old, y i = x i at he
      rwa [ho] at he
  · intro e _
    change (A.c (e.image m)-B.c e) * _ ≤ _
    rw [hco,sub_self,zero_mul]
    exact zero_le_one
  · intro j
    exact div_le_div_of_nonneg_right (hg j) (Nat.cast_nonneg A.t)
  · intro j
    simpa only [one_div,Real.log_inv] using hb.ref_small j

end Free
end Movement

open Movement

theorem moves_at : ∀ᶠ p : ℕ in atTop, MovesAt p := by
  filter_upwards [eventually_ge_atTop 10000, opt_budget_at] with p hp hopt
  intro q n a k V _ _ A Z hk hk' _ hz _ c E L C gate hc hf _
  have hb := hopt _ _ k hk hk' _ Z (Certification.scaled hp hz)
  have hv : 100 ≤ vbase p :=
    le_trans (by norm_num : (100:ℝ) ≤ 1000) ((by norm_num : (1000:ℝ) ≤ 10000).trans ((Promotion.large_t hp).trans
      (sc_mono (by omega : 1 ≤ p) (by decide : 3 ≤ 800))))
  have hα := (alpha_order (by omega : 1 ≤ p) hv k).2.2.2.2
  have hz₀ (j : Pos q n a) : (Z.ν j).dom 0 (Z.ν j) := by
    intro x
    simp
  constructor
  · intro S rep sel _ hsel
    unfold adjust
    apply move_case hz hb (sdiff_subset.trans hc) hf
    · intro j
      rw [hf]
      exact retained_future S rep (by rwa [← hf]) j
    · exact fun j => Z.good.small _
    · exact fun _ => le_rfl
    · exact fun j => ⟨0,le_rfl,hz₀ _,by simp⟩
  · intro r i₀ hr hr' hrα ξ hd
    have hm (j : Pos q n a) : insertMap L r i₀ j ∈ A.future ↔ j ∈ A.future := by
      rw [hf]
      exact retained_future _ _ (by simp) j
    have he (j : Pos q n a) : insertRate p A r j = A.α j ∨ insertRate p A r j = alphaPacket p := by
      rcases j with ⟨s,l⟩|j
      · by_cases hsr : s = r <;> simp [insertRate,hsr]
      · exact Or.inl rfl
    have hy (j : Pos q n a) (hn : ∀ t : Fin a, j ≠ slot r t) :
        A.α (insertMap L r i₀ j) = A.α j := by
      by_cases hj : j ∈ A.future
      · exact hz.equal _ ((hm j).mpr hj) _ hj
      · rcases j with ⟨s,l⟩|j
        · have hl : s ∈ L := by
            rw [hf] at hj
            simpa using hj
          have hne : s ≠ r := by intro h; exact hn l (by subst s; rfl)
          rw [insertMap,old_relabel hl]
          simp [hne]
        · exact (hj (hf.symm ▸ mem_future_inr a L j)).elim
    unfold install
    apply move_case hz hb (Finset.insert_subset hr hc) hf _ hm
    · intro j
      rcases he j with hj|hj
      · rw [hj]
        exact Z.good.small j
      · rw [hj,hz.be]
        exact ⟨(Z.good.small j).1.trans_le ((hz.rates j).2.trans hα.1), hα.2⟩
    · intro j
      by_cases hi : ∃ t, j = slot r t
      · obtain ⟨l,rfl⟩ := hi
        simp only [slot,insertRate,ite_true]
        exact (hz.rates _).2.trans hα.1
      · push Not at hi
        rw [hy j hi]
        rcases he j with hj|hj
        · exact hj.ge
        · rw [hj]
          exact (hz.rates _).2.trans hα.1
    · intro j
      rcases j with ⟨s,l⟩|j
      · by_cases hsr : s = r
        · subst s
          have hn := r_one p k
          refine ⟨rCost p k+2,by linarith,?_,?_⟩
          · change (insertPrior Z L r i₀ ξ (slot r l)).dom _ (Z.ν (insertMap L r i₀ (slot r l)))
            rw [on_slot hr l]
            simpa [insertPrior,slot] using hd l
          · rw [show (Sum.inl (r,l) : Pos q n a) = slot r l from rfl,on_slot hr l,hrα]
            have hv' : 0 < vbase p := sc_pos ..
            have hr₁ := r_pos p k
            rw [alphaOne]
            field_simp
            nlinarith only [mul_le_mul_of_nonneg_left
              (show 3 ≤ vbase p ^ 30 from (by linarith : (3:ℝ) ≤ vbase p).trans
                (le_self_pow₀ (sc_one ..) (by decide))) hr₁.le,hn]
        · refine ⟨0,le_rfl,?_,by simp⟩
          simp only [insertPrior,ite_eq_right hsr]
          exact hz₀ _
      · exact ⟨0,le_rfl,hz₀ _,by simp⟩


end R3.Pressure

end

/-! A sparse low score can be repeated without paying for the total
number of roles. The lower test is restricted to the surviving types. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Pressure
open Params Promotion

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
  {A : OptProblem I V} {p k : ℕ}

def copyCost (p : ℕ) : ℝ := (t p:ℝ)^3 * Real.log (16 * sc p 10)

omit [Nonempty V] in
theorem low_depends (p k : ℕ) (Z : OptResult A) (A₀ : ℝ) (χ : I → I) (U : Finset I) :
    Depends (univ.image (collapse χ U)) (BadLow p k Z A₀ χ U) := by
  intro x y h
  let m := collapse χ U
  have hh : certified Z (energy p k) (floorCost p) m x =
      certified Z (energy p k) (floorCost p) m y := by
    apply propext
    constructor
    · intro hx S h1 h2 h3
      rw [← localOK_depends Z _ _ S x y (fun i hi => h i (h3 hi))]
      exact hx S h1 h2 h3
    · intro hy S h1 h2 h3
      rw [localOK_depends Z _ _ S x y (fun i hi => h i (h3 hi))]
      exact hy S h1 h2 h3
  dsimp only [BadLow]
  unfold m at hh
  rw [hh,reps_depends Z _ _ x y h]

private theorem low_transfer {a b c d : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1/2)
    (hd : 0 < d) (h : 2*c ≤ d) (ha : d < a) (hb : a ≤ (1+c)*b+c) :
    d/4 ≤ b := by
  by_contra! hlt
  linarith only [mul_le_mul_of_nonneg_right hc' hd.le,
    mul_lt_mul_of_pos_left hlt (by linarith : 0 < 1+c),ha,hb,hd,h]

theorem low_initial (Z : OptResult A) (hp : 1000 ≤ p) (hk : k ≤ p)
    (H : Post p k Z) (he : OptEstimates p k Z) (scale : ScoreScale p k)
    (A₀ : ℝ) (χ : I → I) (U : Finset I) (hu : Set.InjOn χ U)
    (hbad : (sc p 10)⁻¹ <
      (Prob.pi Z.ν).avg (fun x => if BadLow p k Z A₀ χ U x then product Z (energy p k) x else 0)) :
    (sc p 10)⁻¹ / 4 ≤ chargedMass Z.ν (collapse χ U)
      (univ.image (collapse χ U)) A.edges A.faces Z.K (Z.F (energy p k))
      (BadLow p k Z A₀ χ U) := by
  let S := univ.image (collapse χ U)
  let M := fun x => if BadLow p k Z A₀ χ U x then (1:ℝ) else 0
  have hm : Mask M := by intro x; unfold M;split <;> norm_num
  have hd : Depends S M := by
    intro x y h
    simp only [M,low_depends p k Z A₀ χ U x y h]
  have h := of_tests he he.tests hp hk
  have hz := h.drop (proj_drop hp scale) id univ S (local_size hp H univ) (subset_univ _) M hm hd
  rw [initial_mass Z.ν _ (low_depends p k Z A₀ χ U) h.capK h.capF (collapse_idem hu)]
  apply low_transfer (inv_nonneg.mpr (sc_pos ..).le) (small_loss hp)
    (inv_pos.mpr (sc_pos ..)) (gap_loss hp) hbad
  rw [full_view] at hz
  simpa only [M,S,loss,Function.comp_id,mul_ite,mul_one,mul_zero] using hz

omit [Fintype V] [Nonempty V] in
private theorem sites_all (χ : I → I) (U : Finset I) :
    sites (collapse χ U) U = univ := by
  apply eq_univ_of_forall
  intro i
  rcases collapse_mem_or χ U i with ⟨ha,_⟩|ha
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,ha⟩)
  · exact mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,ha⟩)

omit [Fintype V] [Nonempty V] [Fintype I] [DecidableEq I] in
private theorem mass_pow {n : ℕ} (hn : n ≤ 3) (p : ℕ) :
    Real.exp (-copyCost p) ≤ 2*(((sc p 10)⁻¹/4)/2)^(t p^n : ℕ) := by
  have hp := sc_pos p 10
  have h1 := sc_one p 10
  have hq : 0 < t p := scN_pos p 3
  have hpow := Nat.pow_le_pow_right hq hn
  rw [copyCost, ← Nat.cast_pow, Real.exp_neg, Real.exp_nat_mul,Real.exp_log (by positivity),
    ← inv_pow]
  have h2 : (16*sc p 10)⁻¹ ≤ ((sc p 10)⁻¹/4)/2 := by
    rw [mul_inv]
    linarith only [inv_pos.mpr hp]
  have h3 : ((sc p 10)⁻¹/4)/2 ≤ 1 := by linarith [inv_le_one_of_one_le₀ h1]
  refine (pow_le_pow_left₀ (by positivity) h2 _).trans ?_
  exact (pow_le_pow_of_le_one (by positivity) h3 hpow).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num))

theorem copy_bad (Z : OptResult A) (hp : 1000 ≤ p) (hk : k ≤ p)
    (H : Post p k Z) (he : OptEstimates p k Z) (scale : ScoreScale p k)
    (A₀ : ℝ) (χ : I → I) (U : Finset I) (hu : Set.InjOn χ U) (hc : U.card ≤ 3)
    (hbad : (sc p 10)⁻¹ <
      (Prob.pi Z.ν).avg (fun x => if BadLow p k Z A₀ χ U x then product Z (energy p k) x else 0)) :
    Real.exp (-copyCost p) ≤ chargedMass Z.ν (collapse χ U) univ
      A.edges A.faces Z.K (Z.F (energy p k)) (BadLow p k Z A₀ χ U) := by
  have hin := of_tests he he.tests hp hk
  have hv := low_initial Z hp hk H he scale A₀ χ U hu hbad
  have hU : U ⊆ univ.image (collapse χ U) :=
    fun i hi => mem_image.mpr ⟨i,mem_univ _,collapse_fixed hu hi⟩
  have ht : Fintype.card I ≤ t p := by
    rw [← H.sz]
    exact Nat.le_of_succ_le Z.good.size
  have h0 : 0 ≤ (sc p 10)⁻¹ / 4 := div_nonneg (inv_nonneg.mpr (sc_pos ..).le) (by norm_num)
  have h1 : (sc p 10)⁻¹ / 4 ≤ 2 := by linarith [inv_le_one_of_one_le₀ (sc_one p 10)]
  have hm := repeat_labels Z.ν _ (low_depends p k Z A₀ χ U) hin.capK hin.capF
    (collapse_idem hu) (dual_bound Z hp hk H he _) h0 h1 hv U hU _ ht
  rw [sites_all] at hm
  exact (mass_pow hc p).trans hm

end R3.Pressure

end
