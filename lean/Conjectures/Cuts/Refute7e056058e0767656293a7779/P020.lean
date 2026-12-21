import Conjectures.Cuts.Refute7e056058e0767656293a7779.P010
import Conjectures.Cuts.Refute7e056058e0767656293a7779.P012

/-! Aggregating the two conditional likelihood comparisons on one set
of paths, as in §7 of Hexagon 2612.02598v2. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Transfer

variable {B Ω : Type} [Fintype B] [Fintype Ω]

lemma ledger_row (L : Ledger B Ω) {t D g χ ζ C : ℝ} (hg : 0 ≤ g)
    (hc : 0 < χ) (hz : 0 ≤ ζ) (h : L.valid t D g χ ζ C) (i : B) :
    ∑ w, L.wt w * (L.r₀ i w + (L.mul i - 1 : ℝ)*L.r₁ i w + g*L.old i w) ≤
      L.orig g i + t * (6*Real.sqrt χ + 4*χ + 3*ζ) := by
  obtain ⟨_,hm,_,_,_,h₀,h₁,ho,_⟩ := h
  have hmp : 0 ≤ (L.mul i : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast L.mul_pos i)
  have e : 0 ≤ 6*Real.sqrt χ + 4*χ + 3*ζ := by positivity
  simp only [mul_add, sum_add_distrib, mul_left_comm (L.wt _)
    ((L.mul i : ℝ)-1), mul_left_comm (L.wt _) g, ← mul_sum]
  unfold Ledger.orig
  linarith only [h₀ i, mul_le_mul_of_nonneg_left (h₁ i) hmp,
    mul_le_mul_of_nonneg_left (ho i) hg, mul_le_mul_of_nonneg_right (hm i) e]

lemma ledger_sum (L : Ledger B Ω) {t D g χ ζ C : ℝ}
    (ht : 2 ≤ t) (hg : 0 ≤ g ∧ 0 ≤ C) (hc : 0 < χ) (hc' : χ < 1/100)
    (hz : 0 ≤ ζ) (h : L.valid t D g χ ζ C) :
    (∑ w, L.wt w * ∑ i, L.cost i w) ≤
      (∑ i, L.orig g i) + 10*t^2*Real.sqrt χ + 10*t^3*ζ + g*C := by
  have ht0 : 0 ≤ t := by linarith
  have hsum := ledger_row L hg.1 hc hz h
  obtain ⟨hb,_,_,hw,_,_,_,_,hv⟩ := h
  let u := 6*Real.sqrt χ + 4*χ + 3*ζ
  let r := g*C+4*t^3*ζ
  let f := fun i w => L.r₀ i w + (L.mul i-1 : ℝ)*L.r₁ i w + g*L.old i w
  have hu : 0 ≤ u := by unfold u; positivity
  have hr : 0 ≤ r := by
    have hg0 := hg.1
    have hC := hg.2
    unfold r
    positivity
  have hχ : χ ≤ Real.sqrt χ := by
    nlinarith [Real.sq_sqrt hc.le, Real.sqrt_nonneg χ]
  calc
    _ ≤ ∑ w, L.wt w * ((∑ i, f i w) + r) :=
        sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (by simpa only [f, r, add_assoc] using hv w) (L.wt_pos w).le
    _ = (∑ i, ∑ w, L.wt w * f i w) + (∑ w, L.wt w)*r := by
      simp only [mul_add, sum_add_distrib, mul_sum, sum_mul]
      rw [sum_comm]
    _ ≤ (∑ i, (L.orig g i + t*u)) + 1*r :=
      by exact add_le_add (sum_le_sum fun i _ => hsum i) (mul_le_mul_of_nonneg_right hw hr)
    _ ≤ (∑ i, L.orig g i) + t * (t*u) + r := by
      rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, one_mul]
      exact add_le_add_left (add_le_add_right
        (mul_le_mul_of_nonneg_right hb (mul_nonneg ht0 hu)) _) _
    _ ≤ _ := by
      unfold u r
      linarith only [mul_le_mul_of_nonneg_left hχ (sq_nonneg t),
        mul_le_mul_of_nonneg_right (show t^2 ≤ t^3 by
          nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ t-1 by linarith)]) hz,
        mul_nonneg (sq_nonneg t) hz]

theorem weighted_trial (L : Ledger B Ω) {t D g χ ζ C ε : ℝ}
    (ht : 2 ≤ t) (hd : 2 ≤ D) (hg : 0 ≤ g ∧ 0 ≤ C) (hc : 0 < χ) (hc' : χ < 1/100)
    (hz : 0 ≤ ζ) (hε : 0 < ε)
    (hsmall : 10*t^2*Real.sqrt χ + 10*t^3*ζ + g*C + 4*χ*t*(D+1) ≤ (1-4*χ)*ε)
    (h : L.valid t D g χ ζ C) :
    ∃ z, (∑ i, L.cost i z) ≤ (∑ i, L.orig g i) + ε := by
  have hs := ledger_sum L ht hg hc hc' hz h
  obtain ⟨hb,_,hw,hw',hprice,_⟩ := h
  let q := ∑ w, L.wt w
  have hq : 1-4*χ ≤ q := hw
  have hq' : q ≤ 1 := hw'
  let s := ∑ i, L.orig g i
  have hs' : s ≤ t * (D+1) := by
    calc
      _ ≤ ∑ _i : B, (D+1) := sum_le_sum fun i _ => hprice i
      _ ≤ _ := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hb (by linarith)
  have hu : (1-q)*s ≤ 4*χ*t*(D+1) := by
    calc
      _ ≤ (1-q)*(t*(D+1)) := mul_le_mul_of_nonneg_left hs' (by linarith)
      _ ≤ 4*χ*(t*(D+1)) := mul_le_mul_of_nonneg_right (by linarith)
        (mul_nonneg (by linarith) (by linarith))
      _ = _ := by ring
  have hall : (∑ w, L.wt w * ∑ i, L.cost i w) ≤ q * (s+ε) := by
    change (∑ w, L.wt w * ∑ i, L.cost i w) ≤ s + _ + _ + _ at hs
    linarith only [hs,hu,hsmall,mul_le_mul_of_nonneg_right hq hε.le]
  have hne : (univ : Finset Ω).Nonempty := by
    by_contra he
    have hzero : q = 0 := by unfold q; rw [not_nonempty_iff_eq_empty.mp he, sum_empty]
    linarith
  by_contra! he
  apply (not_lt_of_ge hall)
  unfold q
  rw [sum_mul]
  exact sum_lt_sum_of_nonempty hne fun w _ =>
    mul_lt_mul_of_pos_left (he w) (L.wt_pos w)

end R3.Transfer

end

/-!
Independent reoptimization at the new priors. We use the linear distance
charge of the common optimizer rather than differentiating a quadratic
penalty. Compare the proximity corollary in Hexagon 2612.02598v2, §7.
-/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Transfer

section Comparison
variable {α β : Type} [Fintype α] [Fintype β]

lemma map_comp' (P : Prob α) {γ : Type} [Fintype γ] (f : α → β) (g : β → γ) :
    (P.map f).map g = P.map (g ∘ f) := by
  have he : ((P.map f).map g).w = (P.map (g ∘ f)).w := by
    funext z
    rw [Prob.map_w, Prob.map_w, Prob.mass, Prob.mass, Prob.avg_map]
    rfl
  cases h : (P.map f).map g
  cases h' : P.map (g ∘ f)
  rw [h,h'] at he
  congr

lemma distance_push (P Q : Prob α) (f : α → β) :
    discrepancy (P.map f) (Q.map f) ≤ discrepancy P Q := by
  unfold discrepancy Prob.map
  dsimp only
  calc
    _ ≤ ∑ y, ∑ x, if f x = y then |P.w x - Q.w x| else 0 := by
      apply sum_le_sum
      intro y _
      rw [← sum_sub_distrib]
      apply (abs_sum_le_sum_abs _ _).trans
      exact sum_le_sum fun x _ => by split <;> simp
    _ = _ := by rw [sum_comm]; simp

lemma distance_triangle (P Q R : Prob α) :
    discrepancy P Q ≤ discrepancy P R + discrepancy Q R := by
  unfold discrepancy
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have u := abs_sub_le (P.w i) (R.w i) (Q.w i)
  rwa [abs_sub_comm (R.w i)] at u

end Comparison

variable {I V J : Type} [Fintype I] [DecidableEq I] [Fintype V] [Fintype J]
variable {p k : ℕ}

lemma distance_sep (P Q : Prob (I → V)) (i j : I) :
    discrepancy (sep P i j) (sep Q i j) ≤ tv P Q {i,j} := by
  let s : Finset I := {i,j}
  let f : (s → V) → V × V := fun z => (z ⟨i, by simp [s]⟩,z ⟨j, by simp [s]⟩)
  have h := distance_push (P.res s) (Q.res s) f
  rw [Prob.res, Prob.res, map_comp', map_comp'] at h
  exact h

lemma penalty_nn (A : OptProblem I V) (h : 0 ≤ A.ω) (P : Prob (I → V)) :
    0 ≤ A.penalty P :=
  mul_nonneg h (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)

lemma distance_penalty (A : OptProblem I V) (h : 0 ≤ A.ω)
    (P : Prob (I → V)) (i j : I) (he : {i,j} ∈ A.targets) :
    A.ω * discrepancy (sep P i j) (sep (A.T {i,j}) i j) ≤ A.penalty P := by
  refine mul_le_mul_of_nonneg_left ((distance_sep P (A.T {i,j}) i j).trans ?_) h
  exact single_le_sum (f := fun e => tv P (A.T e) e)
    (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) he

lemma compare_energies {B : Type} [Fintype B] (E U C : B → ℝ) (t δ : ℝ)
    (ht : (Fintype.card B : ℝ) ≤ t) (hd : 0 ≤ δ)
    (hc : ∀ i, 0 ≤ C i) (h : (∑ i, (U i + C i)) ≤ (∑ i, E i) + δ) :
    (∃ i, U i < E i - δ) ∨
      ((∀ i, U i ≤ E i + (δ+t*δ)) ∧ (∑ i, C i) ≤ δ+t*δ) := by
  by_cases ha : ∃ i, U i < E i - δ
  · exact .inl ha
  push Not at ha
  right
  have hn : ∀ i, 0 ≤ U i - E i + δ := fun i => by linarith [ha i]
  have he : (∑ i, (U i - E i + δ)) + (∑ i, C i) ≤ δ+t*δ := by
    rw [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    rw [sum_add_distrib] at h
    linarith [mul_le_mul_of_nonneg_right ht hd]
  constructor
  · intro i
    linarith [single_le_sum (f := fun i => U i - E i + δ)
      (fun j _ => hn j) (mem_univ i), sum_nonneg (s := univ) (fun j _ => hc j)]
  · linarith [sum_nonneg (s := univ) (fun j _ => hn j)]

namespace Meeting
variable (M : Meeting p k I V J)

def prepared : Prop :=
  ∃ (π : Option J → I → Prob V) (T : Option J → Prob (I → V)),
    M.compatible π ∧ M.exactTrial T ∧
    (∀ j, (M.after j (π j) (T j)).Good) ∧
    ∃ U : ∀ j, OptTrial (M.after j (π j) (T j)),
      (∀ j, (U j).Q = T j) ∧
      (∑ j, (M.after j (π j) (T j)).energy (U j).Q (U j).M) ≤
        (∑ j, (M.Z j).E) + Params.decrease p

lemma trial_zero (j : Option J) (π : I → Prob V) (T : Prob (I → V)) :
    (M.after j π T).penalty T = 0 := by
  simp [OptProblem.penalty, after, tv]

include M in
lemma card_bound : (Fintype.card (Option J) : ℝ) ≤ (Params.t p : ℝ) := by
  have hi : 1 ≤ Fintype.card I := Fintype.card_pos_iff.mpr ⟨M.first⟩
  exact_mod_cast (Nat.le_mul_of_pos_right (Fintype.card (Option J)) hi).trans M.size

lemma pair_close {π : Option J → I → Prob V} {T : Option J → Prob (I → V)}
    (hT : M.exactTrial T) (Q : Option J → Prob (I → V))
    (hcost : (∑ i, (M.after i (π i) (T i)).penalty (Q i)) ≤ loss p) :
    M.close Q := by
  have hw : 0 < Params.omegaPrice p := inv_pos.mpr (Params.sc_pos p 120)
  let c := fun i => (M.after i (π i) (T i)).penalty (Q i)
  have hn (i) : 0 ≤ c i := penalty_nn (M.after i (π i) (T i)) hw.le (Q i)
  intro j
  have ht : {M.first,M.Y j} ∈ (M.after none (π none) (T none)).targets := by
    change _ ∈ arms (univ.image M.Y) M.first
    exact mem_image.mpr ⟨M.Y j, mem_image_of_mem M.Y (mem_univ j), by rw [pair_comm]⟩
  have hu : {M.X j,M.first} ∈ (M.after (some j) (π (some j)) (T (some j))).targets :=
    mem_singleton_self _
  have hl : Params.omegaPrice p *
      discrepancy (sep (Q none) M.first (M.Y j)) (sep (T none) M.first (M.Y j)) ≤ c none :=
    distance_penalty (M.after none (π none) (T none)) hw.le (Q none) M.first (M.Y j) ht
  have hr : Params.omegaPrice p *
      discrepancy (sep (Q (some j)) (M.X j) M.first)
        (sep (T (some j)) (M.X j) M.first) ≤ c (some j) :=
    distance_penalty (M.after (some j) (π (some j)) (T (some j))) hw.le (Q (some j)) (M.X j) M.first hu
  have hci : c none + c (some j) ≤ loss p := by
    have h := sum_le_sum_of_subset_of_nonneg
      (subset_univ ({none,some j} : Finset (Option J))) (f := c) (fun i _ _ => hn i)
    rw [sum_pair (by simp)] at h
    exact h.trans hcost
  rw [le_div_iff₀ hw, mul_comm]
  refine (mul_le_mul_of_nonneg_left
    (distance_triangle _ _ (sep (T none) M.first (M.Y j))) hw.le).trans ?_
  rw [← hT j] at hr
  rw [mul_add]
  exact (add_le_add hl hr).trans hci

lemma successful (opt : ∀ A : OptProblem I V, A.Good → Nonempty (OptResult A))
    (h : M.prepared) : M.success := by
  obtain ⟨π,T,hπ,hT,hG,U,hU,hE⟩ := h
  let Z := fun j => Classical.choice (opt (M.after j (π j) (T j)) (hG j))
  refine ⟨π,T,hπ,hT,Z,?_⟩
  have hn (j) : 0 ≤ (M.after j (π j) (T j)).penalty (Z j).Q :=
    penalty_nn (M.after j (π j) (T j)) (hG j).omega (Z j).Q
  have hsum : (∑ j, ((Z j).E + (M.after j (π j) (T j)).penalty (Z j).Q)) ≤
      (∑ j, (M.Z j).E) + Params.decrease p := by
    refine (sum_le_sum ?_).trans hE
    intro j _
    have ho := (Z j).optimal (U j)
    rw [show (M.after j (π j) (T j)).penalty (U j).Q = 0 by
      rw [hU, trial_zero], add_zero] at ho
    exact ho
  have hδ : 0 ≤ Params.decrease p := (inv_pos.mpr (Params.sc_pos p 140)).le
  rcases compare_energies (fun i => (M.Z i).E) (fun i => (Z i).E) _
      _ _ (M.card_bound) hδ hn hsum with h|⟨h,h'⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, M.pair_close (π := π) hT _ h'⟩

end Meeting
end R3.Transfer

end

noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Transfer
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
    {p k : ℕ} {A : OptProblem I V}

lemma mean_choice (Z : OptResult A) {y : I} (hy : y ∈ A.future)
    (h : ∀ j ∈ A.future, Z.Q.avg (J Z y) ≤ Z.Q.avg (J Z j)) :
    Z.Q.avg (J Z y) ≤ A.D₀ Z.Q -
      Z.Q.avg (fun x => Real.log (Z.Γ univ x / A.prior.w x)) +
      A.g * Z.Q.avg (oldLogs Z) := by
  have hs : 0 < (A.future.card : ℝ) := by
    exact_mod_cast card_pos.mpr ⟨y,hy⟩
  apply le_of_mul_le_mul_left _ hs
  have hJ := sum_le_sum (s := A.future) h
  rw [sum_const, nsmul_eq_mul, ← Z.Q.avg_sum A.future (fun j x => J Z j x)] at hJ
  apply hJ.trans_eq
  rw [OptProblem.D₀, KL, ← Prob.avg_const_mul, ← Prob.avg_sub, ← Prob.avg_add,
    ← Prob.avg_const_mul]
  exact Opt.avg_eq (fun x hx => all_scores Z hx)

lemma choice_cost (hp : 30 ≤ p) (Z : OptResult A) (hA : Pre p k Z)
    (he : OptEstimates p k Z) {y : I} (hy : y ∈ A.future)
    (h : ∀ j ∈ A.future, Z.Q.avg (J Z y) ≤ Z.Q.avg (J Z j)) :
    Z.Q.avg (J Z y) ≤ Z.E + (sc p 166)⁻¹ := by
  have h₁ : 1 ≤ p := by omega
  have hm := mean_choice Z hy h
  have hlow := he.lowerold
  rw [← Prob.avg_sum Z.Q (pairs A.old) (fun e x => max 0 (Real.log (Z.K e x)))] at hlow
  have hcomp := (abs_le.mp he.gcomp).2
  have hh : optPrec p A = (sc p 170)⁻¹ := by simp [optPrec,hA.ord]
  rw [hh] at hcomp hlow
  rw [hA.sz,hA.gap,Params.t_cast] at hlow
  have hg : 2 * (sc p 3)^2 * Params.gap p + 2 * (sc p 170)⁻¹ ≤ (sc p 166)⁻¹ := by
    let a := sc p 166
    have h₃ : sc p 3 ≤ a := Params.sc_mono h₁ (by decide)
    have ha : 2 ≤ a := Params.sc_two h₁ _
    have hp0 : 0 < a := by linarith
    have hb : (sc p 170)⁻¹ ≤ (a^6)⁻¹ :=
      (inv_anti₀ (by positivity) (Params.sc_pow_le h₁ (by decide : 166 < 170)
        (by omega : 6 ≤ p)))
    have hg' : Params.gap p ≤ (a^6)⁻¹ :=
      inv_anti₀ (by positivity) (Params.sc_pow_le h₁ (by decide : 166 < 260)
        (by omega : 6 ≤ p))
    calc
      _ ≤ 2*a^2*(a^6)⁻¹ + 2*(a^6)⁻¹ := by
        have := Params.sc_pos p 3
        have hg0 : 0 ≤ Params.gap p := inv_nonneg.mpr (Params.sc_pos _ _).le
        gcongr
      _ ≤ a⁻¹ := by
        field_simp
        nlinarith [pow_le_pow_right₀ (by linarith : 1 ≤ a) (by decide : 3 ≤ 5),
          mul_nonneg (show 0 ≤ a-2 by linarith) (sq_nonneg a),
          mul_le_mul_of_nonneg_right (show (4:ℝ) ≤ a^2 by nlinarith) (sq_nonneg a)]
  unfold OptResult.R OptProblem.residual at hlow
  unfold OptResult.G₀ at hcomp
  unfold oldLogs at hm
  rw [← hA.gap] at hlow
  rw [← hA.gap] at hg
  linarith only [hm,hlow,hcomp,hg]

lemma K_dep (Z : OptResult A) (e : Finset I) : Depends e (Z.K e) := by
  unfold OptResult.K
  by_cases he : e ∈ A.edges
  · simp only [ite_eq_left he]
    exact Opt.kernel_dep _ _
  · simp only [ite_eq_right he]
    exact fun _ _ _ => rfl

lemma K_nn (Z : OptResult A) (e : Finset I) (x : I → V) : 0 ≤ Z.K e x := by
  unfold OptResult.K
  split
  · exact Opt.kernel_nn _ _ _
  · exact zero_le_one

lemma mul_dep (Z : OptResult A) {S : Finset I} {E : Finset (Finset I)}
    (hs : ∀ e ∈ E, e ⊆ S) : Depends S (mulF Z.K E) := by
  intro x y h
  exact prod_congr rfl fun e he => K_dep Z e x y fun i hi => h i (hs e he hi)

lemma kg_dep (Z : OptResult A) (S : Finset I) : Depends S (kg Z.K S) :=
  mul_dep Z fun _ he => (mem_powersetCard.mp he).1

lemma arm_dep (Z : OptResult A) (y : I) : Depends (insert y A.old) (mulF Z.K (arms A.old y)) := by
  apply mul_dep
  rintro e he
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  exact insert_subset_iff.mpr ⟨mem_insert_of_mem hi, singleton_subset_iff.mpr (mem_insert_self ..)⟩

lemma old_dep (Z : OptResult A) : Depends A.old (oldLogs Z) := by
  intro x y h
  apply sum_congr rfl
  intro e he
  exact congrArg (fun a => max 0 (Real.log a)) (K_dep Z e x y
    (fun i hi => h i ((mem_powersetCard.mp he).1 hi)))

lemma raw₀_dep (Z : OptResult A) (y : I) : Depends (insert y A.old) (raw₀ Z y) := by
  intro x z h
  rw [raw₀,raw₀,Opt.within_dep _ _ x z h,OptResult.Γ,OptResult.Γ,kg_dep Z _ x z h]
  rw [prod_congr (s₁ := insert y A.old) (s₂ := insert y A.old) rfl
    (f := fun i => (Z.ν i).w (x i)) (g := fun i => (Z.ν i).w (z i))
    (fun i hi => congrArg _ (h i hi))]

lemma raw₁_dep (Z : OptResult A) (y : I) : Depends (insert y A.old) (raw₁ Z y) := by
  intro x z h
  rw [raw₁,raw₁,Opt.within_dep _ _ x z h, Opt.within_dep _ A.old x z
    (fun i hi => h i (mem_insert_of_mem hi)),h y (mem_insert_self ..),arm_dep Z y x z h]

lemma J_dep (Z : OptResult A) (y : I) : Depends (insert y A.old) (J Z y) := by
  intro x z h
  rw [J,score,score,raw₀_dep Z y x z h,raw₁_dep Z y x z h,
    old_dep Z x z (fun i hi => h i (mem_insert_of_mem hi))]

end R3.Transfer

end

/-! One-sided comparisons suffice for the signed conditional scores. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Transfer

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
    {p k : ℕ} {A : OptProblem I V}
open Opt

def restrictMean {α : Type} [Fintype α] (P : Prob α) (U : α → Prop) (f : α → ℝ) : ℝ :=
  P.avg (fun x => if U x then f x else 0)

lemma log_cut (P R : Prob (I → V)) (S : Finset I) (U : (I → V) → Prop)
    (f : (I → V) → ℝ) (hac : P.ac R) (hu : Depends S U) (hf : Depends S f)
    (hn : ∀ x, 0 ≤ f x) (hp : ∀ x, 0 < P.w x → 0 < f x) :
    P.mass U - restrictMean R U f ≤
      restrictMean P U (fun x => Real.log (P.within S x / (R.within S x * f x))) := by
  let g := fun x => if U x then R.within S x * f x / P.within S x else 0
  have hg : Depends S g := by
    intro x y h
    simp only [g,hu x y h,hf x y h,within_dep P S x y h,within_dep R S x y h]
  have hbound : P.avg g ≤ restrictMean R U f := by
    rw [← disintegrate hac _ hg]
    apply Prob.avg_mono_w
    intro x hx
    have hr := R.within_pos S hx
    dsimp only [g]
    split
    · by_cases h : P.within S x = 0
      · simp [h, hn x]
      · apply le_of_eq
        field_simp
    · simp
  apply (sub_le_sub_left hbound _).trans
  rw [Prob.mass, ← Prob.avg_sub]
  apply Prob.avg_mono_w
  intro x hx
  have hs := P.within_pos S hx
  have hr := R.within_pos S (ac_iff.mp hac _ hx)
  have hf' := hp _ hx
  dsimp only [g]
  split
  · have hlog := Real.log_le_sub_one_of_pos
      (show 0 < R.within S x * f x / P.within S x by positivity)
    rw [Real.log_div (by positivity) hs.ne'] at hlog
    rw [Real.log_div hs.ne' (by positivity)]
    linarith
  · simp

def resampled (Q : Prob (I → V)) (y : I) (ν : Prob V) : Prob (I → V) :=
  (Q.prod ν).map (fun z => Function.update z.1 y z.2)

lemma resampled_avg (Q : Prob (I → V)) (y : I) (ν : Prob V) (f : (I → V) → ℝ) :
    (resampled Q y ν).avg f = Q.avg (fun z => ν.avg fun v => f (Function.update z y v)) := by
  rw [resampled,Prob.avg_map,Prob.avg_prod]

lemma resampled_within (Q : Prob (I → V)) (y : I) (ν : Prob V) (x : I → V)
    (O : Finset I) (hy : y ∉ O) :
    (resampled Q y ν).within (insert y O) x = Q.within O x * ν.w (x y) := by
  rw [Prob.within, Prob.mass, resampled_avg, Prob.within, Prob.mass, ← Prob.avg_mul]
  apply congrArg Q.avg
  funext z
  have h (v : V) :
      (∀ i ∈ insert y O, Function.update z y v i = x i) ↔ v = x y ∧ ∀ i ∈ O, z i = x i := by
    rw [forall_mem_insert,Function.update_self]
    refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi => ?_
    rw [Function.update_of_ne (show i ≠ y from fun h => hy (h ▸ hi))]
  simp_rw [h]
  by_cases hz : ∀ i ∈ O, z i = x i
  · rw [ite_eq_left hz, one_mul]
    simp_rw [and_iff_left hz]
    simp [Prob.avg]
  · simp [hz,ν.avg_zero]

lemma resampled_ac (Z : OptResult A) (y : I) :
    Z.Q.ac (resampled Z.Q y (Z.ν y)) := by
  rw [ac_iff]
  intro x hx
  let f := fun z : (I → V) × V => Function.update z.1 y z.2
  have hw : 0 < (Z.Q.prod (Z.ν y)).w (x,x y) := mul_pos hx (nu_pos Z hx y)
  have he : f (x,x y) = x := Function.update_eq_self ..
  apply hw.trans_le
  rw [resampled, Prob.map_w, Prob.mass_eq_sum]
  exact single_le_sum (f := (Z.Q.prod (Z.ν y)).w) (fun _ _ => Prob.nn _ _)
    (mem_filter.mpr ⟨mem_univ _,he⟩)

lemma cut_zero (Z : OptResult A) (y : I) {U : (I → V) → Prop}
    (hu : Depends (insert y A.old) U) :
    Z.Q.mass U - graphMass Z y U ≤ restrictMean Z.Q U (raw₀ Z y) := by
  have h := log_cut Z.Q (Prob.pi Z.ν) _ U (kg Z.K (insert y A.old))
    (ac_iff.mpr fun x hx => prod_pos fun i _ => nu_pos Z hx i)
    hu (kg_dep _ _) (fun _ => prod_nonneg fun e _ => K_nn Z e _)
    (fun _ hx => prod_pos fun e _ => K_pos Z hx e)
  simp only [Prob.within_pi] at h
  exact h

lemma cut_one (Z : OptResult A) {y : I} (hy : y ∈ A.future) {U : (I → V) → Prop}
    (hu : Depends (insert y A.old) U) :
    Z.Q.mass U - armMass Z y U ≤ restrictMean Z.Q U (raw₁ Z y) := by
  have h := log_cut Z.Q _ _ U (mulF Z.K (arms A.old y)) (resampled_ac Z y) hu
    (arm_dep _ _) (fun _ => prod_nonneg fun e _ => K_nn Z e _)
    (fun _ hx => arm_pos Z hx y)
  unfold restrictMean at h
  rw [resampled_avg] at h
  simp_rw [resampled_within Z.Q y (Z.ν y) _ A.old (Clone.not_old hy)] at h
  exact h

lemma old_nonnegative (Z : OptResult A) (x : I → V) : 0 ≤ oldLogs Z x :=
  sum_nonneg fun _ _ => le_max_left .. 

lemma lower_score (Z : OptResult A) {y : I} (hy : y ∈ A.future)
    (hs : Side p Z y) {i : I} (hi : i ∈ A.old) {U : (I → V) → Prop}
    (hu : Depends {i,y} U) :
    -(A.future.card:ℝ) * (sc p 168)⁻¹ ≤ restrictMean Z.Q U (J Z y) := by
  have hv : Depends (insert y A.old) U := fun x z h => hu x z
    (fun j hj => h j ((insert_subset_iff.mpr ⟨mem_insert_of_mem hi,
      singleton_subset_iff.mpr (mem_insert_self ..)⟩ : ({i,y} : Finset I) ⊆ _) hj))
  have hz := cut_zero Z y hv
  have ho := cut_one Z hy hv
  have hu₀ := hs.upper₀ i hi U hu
  have hu₁ := hs.upper₁ i hi U hu
  have hm : 0 ≤ (A.future.card:ℝ) - 1 := by
    have h : 1 ≤ (A.future.card:ℝ) := by exact_mod_cast (card_pos.mpr ⟨y,hy⟩)
    linarith
  have he : restrictMean Z.Q U (J Z y) = restrictMean Z.Q U (raw₀ Z y) +
      (A.future.card - 1:ℝ) * restrictMean Z.Q U (raw₁ Z y) +
      A.g * restrictMean Z.Q U (oldLogs Z) := by
    unfold restrictMean
    rw [← Prob.avg_const_mul,← Prob.avg_const_mul,← Prob.avg_add,← Prob.avg_add]
    apply congrArg Z.Q.avg
    funext x
    by_cases h : U x <;> simp [h,J,score]
  have hp : 0 ≤ restrictMean Z.Q U (oldLogs Z) :=
    Z.Q.avg_nonneg fun x => by split; exact old_nonnegative Z x; exact le_rfl
  rw [he]
  linarith only [hz,hu₀,mul_le_mul_of_nonneg_left
    (show -(sc p 168)⁻¹ ≤ restrictMean Z.Q U (raw₁ Z y) by linarith) hm,
    mul_nonneg Z.good.gap.1.le hp]

end R3.Transfer

end
