import Conjectures.Cuts.Refute7e056058e0767656293a7779.P024

/-! Two finite reference laws with one selected future. -/
noncomputable section
open scoped Classical
open Finset Filter Real
namespace R3.Transfer.Arm
open Opt Params Clone
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {O : Finset I} {y i : I} {A : OptProblem I V}

def joinAt (O : Finset I) (y : I) (v : V) (Q : Prob (I → V)) (ν : Prob V) : Prob (I → V) :=
  (Q.prod ν).map (fun z => pad O y v (Function.update z.1 y z.2))

lemma join_avg (O : Finset I) (y : I) (v : V) (Q : Prob (I → V)) (ν : Prob V)
    (f : (I → V) → ℝ) :
    (joinAt O y v Q ν).avg f = Q.avg (fun z =>
      ν.avg (fun a => f (pad O y v (Function.update z y a)))) := by
  unfold joinAt
  rw [Prob.avg_map,Prob.avg_prod]

omit [Fintype I] [Fintype V] in
lemma pad_y (O : Finset I) (y : I) (v : V) (x : I → V) (u : V) :
    pad O y v (Function.update x y u) y = u := by
  rw [pad_apply v _ (mem_insert_self ..),Function.update_self]

omit [Fintype I] [Fintype V] in
lemma pad_old (hy : y ∉ O) (v : V) (x : I → V) (u : V) (hi : i ∈ O) :
    pad O y v (Function.update x y u) i = x i := by
  rw [pad_apply v _ (mem_insert_of_mem hi),Function.update_of_ne (show i ≠ y from fun e => hy (e ▸ hi))]

lemma join_y (O : Finset I) (y : I) (v : V) (Q : Prob (I → V)) (ν : Prob V) :
    (joinAt O y v Q ν).marg y = ν := by
  apply prob_ext
  funext a
  rw [Prob.marg,Prob.map_w,Prob.mass,join_avg]
  simp only [pad_y,Prob.avg_const]
  simp [Prob.avg]

lemma join_old (hy : y ∉ O) (v : V) (Q : Prob (I → V)) (ν : Prob V) (hi : i ∈ O) :
    (joinAt O y v Q ν).marg i = Q.marg i := by
  apply prob_ext
  funext a
  rw [Prob.marg,Prob.marg,Prob.map_w,Prob.map_w,Prob.mass,Prob.mass,join_avg]
  simp only [pad_old hy v _ _ hi,Prob.avg_const]

lemma join_other (v : V) (Q : Prob (I → V)) (ν : Prob V) (hi : i ∉ insert y O) (a : V) :
    ((joinAt O y v Q ν).marg i).w a = if v = a then 1 else 0 := by
  rw [Prob.marg,Prob.map_w,Prob.mass,join_avg]
  simp only [pad_padded O y v _ i hi,Prob.avg_const]

omit [Fintype I] [Fintype V] in
lemma join_same (hy : y ∉ O) (v : V) (x z : I → V) (a : V) :
    pad O y v (Function.update z y a) = x ↔
      padded O y v x ∧ same O z x ∧ a = x y := by
  constructor
  · intro e
    subst x
    exact ⟨pad_padded O y v (Function.update z y a),fun j hj => (pad_old hy _ _ _ hj).symm,(pad_y ..).symm⟩
  · rintro ⟨hh,hs,rfl⟩
    funext i
    by_cases hi : i = y
    · subst i;exact pad_y ..
    by_cases ho : i ∈ O
    · exact (pad_old hy _ _ _ ho).trans (hs i ho)
    have hw : i ∉ insert y O := by simp [hi,ho]
    exact (pad_padded _ _ _ _ _ hw).trans (hh _ hw).symm

lemma join_w (hy : y ∉ O) (v : V) (Q : Prob (I → V)) (ν : Prob V) (x : I → V) :
    (joinAt O y v Q ν).w x = if padded O y v x then Q.within O x * ν.w (x y) else 0 := by
  rw [joinAt,Prob.map_w,Prob.mass,Prob.avg_prod]
  by_cases hp : padded O y v x
  · rw [ite_eq_left hp]
    have aux (z : I → V) :
        ν.avg (fun a => if pad O y v (Function.update z y a) = x then (1:ℝ) else 0) =
        (if same O z x then 1 else 0) * ν.w (x y) := by
      by_cases h : same O z x
      · simp [Prob.avg,join_same hy,hp,h]
      · simp [Prob.avg,join_same hy,h]
    rw [Prob.within,Prob.mass,← Prob.avg_mul]
    apply Q.avg_congr_w
    intro z _
    refine Eq.trans ?_ (aux z)
    apply ν.avg_congr_w
    intro a _
    dsimp only
    congr 1
  · simp [join_same hy,hp,Prob.avg_zero]

lemma join_erase (hy : y ∉ O) (v : V) (Q : Prob (I → V)) (ν : Prob V) (x : I → V) :
    (joinAt O y v Q ν).within (univ.erase y) x =
      if padded O y v x then Q.within O x else 0 := by
  rw [Prob.within,Prob.mass,join_avg]
  have he (z : I → V) (a : V) :
      (∀ i ∈ univ.erase y, pad O y v (Function.update z y a) i = x i) ↔
      padded O y v x ∧ same O z x := by
    constructor
    · intro h
      refine ⟨fun i hi => ?_,fun i hi => ?_⟩
      · have hn : i ≠ y := fun e => hi (e.symm ▸ mem_insert_self ..)
        rw [← h i (mem_erase.mpr ⟨hn,mem_univ _⟩)]
        exact pad_padded _ _ _ _ _ hi
      · have hn : i ≠ y := fun e => hy (e ▸ hi)
        exact (pad_old hy v z a hi).symm.trans (h i (mem_erase.mpr ⟨hn,mem_univ _⟩))
    · rintro ⟨hh,hs⟩ i hi
      have hn := (mem_erase.mp hi).1
      by_cases ho : i ∈ O
      · exact (pad_old hy _ _ _ ho).trans (hs i ho)
      have hw : i ∉ insert y O := by simp [hn,ho]
      exact (pad_padded _ _ _ _ _ hw).trans (hh _ hw).symm
  by_cases hp : padded O y v x
  · simp only [he,hp,true_and,ite_true,Prob.avg_const]
    rfl
  · simp only [he,hp,false_and,ite_false,Prob.avg_zero]

lemma join_base₁ (hy : y ∉ O) (v : V) (Q : Prob (I → V)) (ν : Prob V) (x : I → V) :
    let R := joinAt O y v Q ν
    R.w x = Fitting.base R (univ.erase y) x := by
  dsimp only
  rw [Fitting.base,join_erase hy,join_w hy,
    show univ \ (univ.erase y) = ({y}:Finset I) by ext;simp,prod_singleton,join_y]
  split <;> simp

lemma join_base₀ (hy : y ∉ O) (v : V) (σ : I → Prob V) (ν : Prob V) (x : I → V) :
    let R := joinAt O y v (Prob.pi σ) ν
    R.w x = Fitting.base R ∅ x := by
  let R := joinAt O y v (Prob.pi σ) ν
  have hz : R.within ∅ x = 1 := by simp [Prob.within,Prob.mass,Prob.avg_one]
  change R.w x = Fitting.base R ∅ x
  rw [Fitting.base,hz,one_mul,sdiff_empty]
  rw [show R.w x = _ from join_w hy v (Prob.pi σ) ν x,Prob.within_pi]
  by_cases hp : padded O y v x
  · rw [ite_eq_left hp,← prod_sdiff (subset_univ (insert y O)),prod_insert hy]
    have hother : (∏ i ∈ univ \ insert y O, (R.marg i).w (x i)) = 1 :=
      prod_eq_one fun i hi => by
        have hn := (mem_sdiff.mp hi).2
        unfold R
        rw [join_other _ _ _ hn, hp i hn,ite_eq_left rfl]
    rw [hother,one_mul,mul_comm _ (ν.w _)]
    unfold R
    rw [join_y]
    exact congrArg (ν.w (x y) * ·) (prod_congr rfl fun i hi => by rw [join_old hy _ _ _ hi,marg_pi])
  · rw [ite_eq_right hp]
    unfold padded at hp
    push Not at hp
    obtain ⟨i,hi,hh⟩ := hp
    exact (prod_eq_zero (mem_univ i) (by unfold R;rw [join_other _ _ _ hi,ite_eq_right hh.symm])).symm

def liftRatio (μ θ : Prob V) (a : V) := 1 + θ.w a / μ.w a

lemma ratio_one (μ θ : Prob V) (a : V) : 1 ≤ liftRatio μ θ a :=
  le_add_of_nonneg_right (div_nonneg (θ.nn a) (μ.nn a))

lemma lift_den (μ θ : Prob V) {a : V} (h : 0 < μ.w a) :
    θ.w a ≤ μ.w a * liftRatio μ θ a := by
  unfold liftRatio
  rw [mul_add,mul_one,mul_div_cancel₀ _ h.ne']
  exact le_add_of_nonneg_left h.le

lemma ratio_cost (P μ θ : Prob V) (h : ∀ v, P.w v ≤ 2 * μ.w v) :
    P.avg (liftRatio μ θ) ≤ 3 := by
  have h1 : P.avg (fun v => θ.w v / μ.w v) ≤ 2 * ∑ v, θ.w v := by
    rw [mul_sum]
    apply sum_le_sum
    intro x _
    apply (mul_le_mul_of_nonneg_right (h x) (div_nonneg (θ.nn _) (μ.nn _))).trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    by_cases hz : μ.w x = 0
    · rw [hz,zero_mul];exact θ.nn x
    · exact (mul_div_cancel₀ _ hz).le
  unfold liftRatio
  rw [Prob.avg_add,Prob.avg_one]
  rw [θ.total] at h1
  linarith

variable {α : Type} [Fintype α]

lemma shiftpos (P : Prob α) {f : α → ℝ} (hf : ∀ v, 1 ≤ f v) : 0 < P.avg f :=
  zero_lt_one.trans_le (P.le_avg hf)

def shiftBy (P : Prob α) (f : α → ℝ) (hf : ∀ v, 1 ≤ f v) : Prob α where
  w x := P.w x * f x / P.avg f
  nn x := div_nonneg (mul_nonneg (P.nn x) (zero_le_one.trans (hf x))) (shiftpos P hf).le
  total := by rw [← sum_div];exact div_self (shiftpos P hf).ne'

lemma shiftWithin (P : Prob (I → V)) (f : V → ℝ) (hf : ∀ v, 1 ≤ f v)
    (hi : i ∈ O) (x : I → V) :
    (shiftBy P (fun z => f (z i)) (fun _ => hf _)).within O x =
      P.within O x * f (x i) / (P.marg i).avg f := by
  rw [Prob.marg,Prob.avg_map]
  unfold Prob.within
  rw [Prob.mass_eq_sum,Prob.mass_eq_sum,sum_mul,sum_div]
  apply sum_congr rfl
  intro z hz
  change P.w z * f (z i) / _ = _
  rw [(mem_filter.mp hz).2 i hi]

lemma shiftIndep (σ : I → Prob V) (f : V → ℝ) (hf : ∀ v, 1 ≤ f v) (i : I) :
    shiftBy (Prob.pi σ) (fun z => f (z i)) (fun _ => hf _) =
      Prob.pi (Function.update σ i (shiftBy (σ i) f hf)) := by
  apply prob_ext
  funext x
  change (∏ j, (σ j).w (x j)) * f (x i) / (Prob.pi σ).avg (fun z => f (z i)) =
    ∏ j, ((Function.update σ i (shiftBy (σ i) f hf)) j).w (x j)
  rw [Prob.avg_pi_apply,← prod_erase_mul _ _ (mem_univ i),
    ← prod_erase_mul _ (fun j => (Function.update σ i (shiftBy (σ i) f hf) j).w (x j)) (mem_univ i)]
  have he : (∏ j ∈ univ.erase i, (Function.update σ i (shiftBy (σ i) f hf) j).w (x j)) =
      ∏ j ∈ univ.erase i, (σ j).w (x j) :=
    prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [he,Function.update_self]
  simp only [shiftBy,mul_assoc,mul_div_assoc]

def splitBase (C : Finset I) (y : I) (Q : Prob (I → V)) :=
  (C = ∅ ∧ ∃ σ, Q = Prob.pi σ) ∨ C = univ.erase y

lemma split_join {C : Finset I} {Q : Prob (I → V)} (b : splitBase C y Q)
    (hy : y ∉ O) (v : V) (ν : Prob V) (x : I → V) :
    (joinAt O y v Q ν).w x = Fitting.base (joinAt O y v Q ν) C x := by
  rcases b with ⟨rfl,σ,rfl⟩|rfl
  · exact join_base₀ hy _ _ _ _
  · exact join_base₁ hy _ _ _ _

lemma tilt_joint {C : Finset I} {Q : Prob (I → V)} (b : splitBase C y Q)
    (hy : y ∉ O) (hi : i ∈ O) (v : V) (ν : Prob V)
    (f g : V → ℝ) (hf : ∀ w, 1 ≤ f w) (hg : ∀ w, 1 ≤ g w)
    (h1 : (Q.marg i).avg f ≤ 3) (h2 : ν.avg g ≤ 3) :
    ∃ (P : Prob (I → V)) (D : ℝ), 0 < D ∧ D ≤ 9 ∧
      (∀ x, P.w x = Fitting.base P C x) ∧
      ∀ x, P.w x * D = (joinAt O y v Q ν).w x * f (x i) * g (x y) := by
  let R := shiftBy Q (fun z => f (z i)) (fun _ => hf _)
  let U := shiftBy ν g hg
  have hb : splitBase C y R := by
    rcases b with ⟨h,σ,hσ⟩|h
    · left
      refine ⟨h,Function.update σ i (shiftBy (σ i) f hf),?_⟩
      subst Q
      exact shiftIndep _ _ _ _
    · exact Or.inr h
  have hp := shiftpos (Q.marg i) hf
  have hq := shiftpos ν hg
  refine ⟨joinAt O y v R U,(Q.marg i).avg f * ν.avg g, mul_pos hp hq,
    (mul_le_mul h1 h2 hq.le (by norm_num)).trans (by norm_num),split_join hb hy v U,?_⟩
  intro x
  rw [join_w hy,join_w hy]
  split
  · unfold R
    rw [shiftWithin _ _ _ hi]
    change _ * (ν.w (x y) * g (x y) / ν.avg g) * _ = _
    field_simp
  · ring


end R3.Transfer.Arm

end

noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Transfer.Wire

variable {I J V : Type} [DecidableEq I] [Fintype I] [Fintype J] [Fintype V]

structure Inputs (D : Wire I J) (π : Space I J → Prob V)
    (P : Option J → Prob (I → V)) (v₀ : V) : Prop where
  dummy : ∀ b i, i ∉ D.live b → π (D.σ b i) = Clone.atom v₀
  ac : ∀ b, (P b).ac (Prob.pi (π ∘ D.σ b))
  share : ∀ j, sep (P none) (D.y none) (D.Y j) =
    sep (P (some j)) (D.X j) (D.y (some j))

def localMass (D : Wire I J) (π : Space I J → Prob V) (b : Option J)
    (O : Finset I) (x : Space I J → V) :=
  ∏ i ∈ O, (π (D.σ b i)).w (x (D.σ b i))

structure Source (D : Wire I J) (π : Space I J → Prob V)
    (P : Option J → Prob (I → V)) where
  T : Prob (Space I J → V)
  tO : (Space I J → V) → ℝ
  S : StarFibres π (D.old none) D.hub D.leaf D.priv
  tdep : Depends (D.old none) tO
  tnn : ∀ x, 0 ≤ tO x
  source : ∀ x, T.w x = (Prob.pi π).w x * tO x * S.R x
  project : ∀ b, T.map (fun x => x ∘ D.σ b) = P b
  centre : ∀ x, 0 < T.w x →
    tO x = (P none).within (D.O none) (x ∘ D.σ none) / D.localMass π none (D.O none) x
  future : ∀ x, 0 < T.w x →
    S.tX x = (P none).w (x ∘ D.σ none) /
      ((P none).within (D.O none) (x ∘ D.σ none) * (π D.hub).w (x D.hub))
  private_ratio : ∀ j x, 0 < T.w x →
    S.tB j x = (P (some j)).w (x ∘ D.σ (some j)) /
      ((P (some j)).within {D.X j,D.y (some j)} (x ∘ D.σ (some j)) *
        D.localMass π (some j) ((D.O (some j)).erase (D.X j)) x)

end R3.Transfer.Wire

end

/-! If the sending screen fails, tilting to the passing part reduces the
expected score. See Hexagon 2612.02598v2, section 7.5. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Transfer
open Params

namespace ScreenDrop

variable {p k : ℕ}

private structure Scale (p : ℕ) : Prop where
  pos : 1 ≤ p
  small : (sc p 143)⁻¹ ≤ 1/200
  all : (t p:ℝ) * (sc p 143)⁻¹ ≤ centreLoss p / 10
  basic : 2 * (sc p 146)⁻¹ ≤ (sc p 143)⁻¹
  large : 16 * (sc p 144)⁻¹ ≤ (sc p 141)⁻¹ * (sc p 143)⁻¹
  mass : sc p 8 * (sc p 145)⁻¹ ≤ (sc p 144)⁻¹
  cost : (t p:ℝ) * (sc p 168)⁻¹ ≤ (sc p 144)⁻¹
  pair : sc p 145 + cap p ≤ sc p 401
  energy : ∀ k ≤ p, Params.energy p k ≤ sc p 8

private lemma scale_at : ∀ᶠ p : ℕ in atTop, Scale p := by
  filter_upwards [eventually_ge_atTop 1, sc_large (by decide : 1 ≤ 143) 200,
    sc_absorb (by decide : 142 < 143) 10 3, sc_absorb_one (by decide : 143 < 146) 2,
    sc_absorb (by decide : 143 < 144) 16 2,
    sc_absorb (by decide : 144 < 145) 1 2,
    sc_absorb (by decide : 144 < 168) 1 2,
    sc_absorb_one (by decide : 400 < 401) 2, score_scale] with
      p hp hs hall hb hl hm hc hpair he
  have h₁ := sc_pos p 141
  have h₂ := sc_pos p 142
  have h₃ := sc_pos p 143
  have h₄ := sc_pos p 144
  have h₅ := sc_pos p 145
  have h₆ := sc_pos p 146
  have h₈ := sc_pos p 168
  refine ⟨hp,?_,?_,?_,?_,?_,?_,?_,fun k hk => (he k hk).energy_le⟩
  · rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hs
  · rw [centreLoss,t_cast]
    have ht := mul_le_mul_of_nonneg_right (sc_mono hp (by decide : 3 ≤ 142))
      (sq_nonneg (sc p 142))
    field_simp
    linarith only [hall,ht]
  · field_simp
    linarith only [hb]
  · have ht := mul_le_mul_of_nonneg_right (sc_mono hp (by decide : 141 ≤ 143)) h₃.le
    field_simp
    linarith only [hl,ht]
  · have ht := mul_le_mul_of_nonneg_right (sc_mono hp (by decide : 8 ≤ 144)) h₄.le
    field_simp
    linarith only [hm,ht]
  · rw [t_cast]
    have ht := mul_le_mul_of_nonneg_right (sc_mono hp (by decide : 3 ≤ 144)) h₄.le
    field_simp
    linarith only [hc,ht]
  · unfold cap
    linarith only [hpair,sc_mono hp (by decide : 145 ≤ 400)]

private lemma inv_mono (hp : Scale p) {j l : ℕ} (h : j ≤ l) :
    (sc p l)⁻¹ ≤ (sc p j)⁻¹ := (inv_le_inv₀ (sc_pos ..) (sc_pos ..)).mpr (sc_mono hp.pos h)

private lemma score_drop (hp : Scale p) {E l b h v L B H : ℝ}
    (hE : E ≤ sc p 8) (hl : 0 ≤ l) (hl' : l ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ (sc p 146)⁻¹)
    (ht : b+h+l = 1) (hf : (sc p 143)⁻¹ ≤ b+h)
    (hcost : v ≤ (sc p 144)⁻¹)
    (hlow : -v ≤ L) (hbad : -v ≤ B)
    (hhigh : (E + (sc p 141)⁻¹)*h ≤ H)
    (hup : B+H+L ≤ E + (sc p 166)⁻¹) :
    (sc p 145)⁻¹ ≤ l ∧ L ≤ (E - 2*epsDrop p) * l := by
  have h₀ := inv_pos.mpr (sc_pos p 144)
  have h₁ : (sc p 143)⁻¹ ≤ 2*h := by linarith only [hp.basic,hb',hf]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (inv_pos.mpr (sc_pos p 141)).le
  have h₃ : E*b ≤ (sc p 144)⁻¹ :=
    (mul_le_mul hE (hb'.trans (inv_mono hp (by decide))) hb (sc_pos _ _).le).trans hp.mass
  have hv : L ≤ E*l - 5*(sc p 144)⁻¹ := by
    linarith only [congrArg (E * ·) ht,hup,hhigh,hbad,hcost,h₃,h₂,hp.large,
      inv_mono hp (by decide : 144 ≤ 166)]
  constructor
  · apply le_of_mul_le_mul_left _ (sc_pos p 8)
    linarith only [h₀,hp.mass,hcost,hlow,hv,mul_le_mul_of_nonneg_right hE hl]
  · have he := inv_mono hp (by decide : 144 ≤ 150)
    have he' := mul_le_of_le_one_right (inv_pos.mpr (sc_pos p 150)).le hl'
    unfold epsDrop
    linarith only [he,he',hv,h₀]


section Estimates
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
    {A : OptProblem I V} {Z : OptResult A} {y : I}

private lemma slots (hz : Pre p k Z) :
    (A.old.card:ℝ) ≤ t p ∧ (A.future.card:ℝ) ≤ t p := by
  have hi : Fintype.card I ≤ t p := (Nat.le_succ _).trans (Z.good.size.trans_eq hz.sz)
  exact ⟨by exact_mod_cast (card_le_univ A.old).trans hi,
    by exact_mod_cast (card_le_univ A.future).trans hi⟩

private lemma accept (hp : Scale p) (hz : Pre p k Z)
    (hy : y ∈ A.future) (h : ∀ i ∈ A.old, Z.Q.mass (fun x => ¬ stamp p Z y i x) ≤ (sc p 143)⁻¹) :
    (send p Z y hy).acceptable A.old (centreLoss p) := by
  refine ⟨?_,?_⟩
  · intro i hi
    have he : (fun x => ¬ (send p Z y hy).gate i (x y) (x i)) = fun x => ¬ stamp p Z y i x := by
      funext x
      exact congrArg Not (propext (send_iff p Z y hy i x))
    change Z.Q.mass (fun x => ¬ (send p Z y hy).gate i (x y) (x i)) ≤ _
    rw [he]
    exact (h i hi).trans hp.small
  · let f (i : I) (x : I → V) := if ¬ stamp p Z y i x then (1:ℝ) else 0
    have hn (i : I) (x : I → V) : 0 ≤ f i x := by unfold f; split <;> norm_num
    calc
      _ ≤ Z.Q.avg (fun x => ∑ i ∈ A.old, f i x) := by
        apply Z.Q.avg_mono
        intro x
        split
        next he =>
          obtain ⟨i,hi,hf⟩ := he
          have hb := mt (send_iff p Z y hy i x).mpr hf
          have hh : f i x = 1 := ite_eq_left hb
          exact hh.symm.le.trans (single_le_sum (f:=fun i => f i x) (fun j _ => hn j x) hi)
        next => exact sum_nonneg fun j _ => hn j x
      _ = ∑ i ∈ A.old, Z.Q.avg (f i) := Z.Q.avg_sum A.old f
      _ ≤ ∑ _i ∈ A.old, (sc p 143)⁻¹ := sum_le_sum fun i hi =>
        (Opt.mass_eq_if Z.Q (fun x => ¬ stamp p Z y i x)).trans_le (h i hi)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right (slots hz).1 (inv_pos.mpr (sc_pos p 143)).le).trans hp.all

private lemma rmean_part {α : Type} [Fintype α] (Q : Prob α)
    (F L : α → Prop) (hs : ∀ x, L x → F x) (f : α → ℝ) :
    restrictMean Q (fun x => ¬F x) f + restrictMean Q (fun x => F x ∧ ¬L x) f +
      restrictMean Q L f = Q.avg f := by
  unfold restrictMean
  rw [← Prob.avg_add, ← Prob.avg_add]
  apply congrArg Q.avg
  funext x
  by_cases hl : L x
  · simp [hl,hs x hl]
  · by_cases hf : F x <;> simp [hl,hf]

private lemma mass_part {α : Type} [Fintype α] (Q : Prob α)
    (F L : α → Prop) (hs : ∀ x, L x → F x) :
    Q.mass (fun x => ¬F x) + Q.mass (fun x => F x ∧ ¬L x) = Q.mass (fun x => ¬L x) := by
  unfold Prob.mass
  rw [← Prob.avg_add]
  apply congrArg Q.avg
  funext x
  by_cases hl : L x
  · simp [hl,hs x hl]
  · by_cases hf : F x <;> simp [hl,hf]

private theorem pass (hp : Scale p) (hk : k < p) (hz : Pre p k Z)
    (hy : y ∈ A.future) (hs : Side p Z y) (hav : Z.Q.avg (J Z y) ≤ Z.E + (sc p 166)⁻¹)
    {i : I} (hi : i ∈ A.old) (hfail : (sc p 143)⁻¹ ≤ Z.Q.mass (fun x => ¬ stamp p Z y i x)) :
    (sc p 145)⁻¹ ≤ Z.Q.mass (stamp p Z y i) ∧
      restrictMean Z.Q (stamp p Z y i) (J Z y) ≤
        (Z.E - 2*epsDrop p)*Z.Q.mass (stamp p Z y i) := by
  let F := basic p Z y i
  let L := stamp p Z y i
  let B := fun x => ¬ F x
  let H := fun x => F x ∧ ¬ L x
  have hl (x) : L x → F x := fun h => h.1
  have hb : Depends {i,y} B :=
    fun x z he => congrArg Not (basic_dep p Z y i x z he)
  have hh : Depends {i,y} H := by
    intro x z he
    unfold H F L
    rw [basic_dep p Z y i x z he,stamp_dep p Z y i x z he]
  have high : (Z.E + (sc p 141)⁻¹)*Z.Q.mass H ≤ restrictMean Z.Q H (J Z y) := by
    refine event_lower _ i y _ _ hh _ ?_
    intro x hx
    exact le_of_not_gt fun h => hx.2 ⟨hx.1,h.le⟩
  have hcost : (A.future.card:ℝ) * (sc p 168)⁻¹ ≤ (sc p 144)⁻¹ :=
    (mul_le_mul_of_nonneg_right (slots hz).2 (inv_pos.mpr (sc_pos p 168)).le).trans hp.cost
  have hlow := lower_score Z hy hs hi (stamp_dep p Z y i)
  have hbad := lower_score Z hy hs hi hb
  rw [neg_mul] at hlow hbad
  have hmass : Z.Q.mass B + Z.Q.mass H + Z.Q.mass L = 1 :=
    (rmean_part Z.Q F L hl (fun _ => 1)).trans Z.Q.avg_one
  exact score_drop hp (hz.cost.trans (hp.energy k hk.le))
    (Z.Q.mass_nonneg L) (Z.Q.mass_le_one L) (Z.Q.mass_nonneg B) (hs.fail i hi) hmass
    (hfail.trans_eq (mass_part Z.Q F L hl).symm) hcost hlow hbad high
    ((rmean_part Z.Q F L hl (J Z y)).trans_le hav)

end Estimates
section Choice
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
    {A : OptProblem I V} {Z : OptResult A} {y i : I}

private lemma pair_edge (hi : i ∈ A.old) (hy : y ∈ A.future) :
    ({i,y} : Finset I) ∈ A.edges := by
  have hn := (mem_sdiff.mp hi).2
  have hne : i ≠ y := fun h => hn (h.symm ▸ hy)
  have he : ({i,y} : Finset I) ∩ A.future = {y} := by
    ext x
    simp only [mem_inter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨rfl|rfl,h⟩
      · exact (hn h).elim
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl,hy⟩
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,card_pair hne⟩, by
    rw [OptProblem.allowed,he,card_singleton]⟩

private lemma choose (hp : Scale p) (he : OptEstimates p k Z) (hy : y ∈ A.future)
    (hi : i ∈ A.old)
    (hl : (sc p 145)⁻¹ ≤ Z.Q.mass (stamp p Z y i))
    (hL : restrictMean Z.Q (stamp p Z y i) (J Z y) ≤
          (Z.E - 2*epsDrop p)*Z.Q.mass (stamp p Z y i)) :
    ∃ (P : Prob (I → V)) (h : (I → V) → ℝ), Change p Z y P h ∧
      (∀ x, h x ≤ sc p 145) ∧ P.avg (J Z y) ≤ Z.E - 2 * epsDrop p := by
  let L := stamp p Z y i
  have hl₀ : 0 < Z.Q.mass L := (inv_pos.mpr (sc_pos p 145)).trans_le hl
  let P := Opt.restricted Z.Q L hl₀
  let h (x : I → V) := (if L x then (1:ℝ) else 0) / Z.Q.mass L
  have hnn (x) : 0 ≤ h x := div_nonneg (by split <;> norm_num) hl₀.le
  have heq (x) : P.w x = h x * Z.Q.w x := by
    change Z.Q.w x * (if L x then (1:ℝ) else 0) / Z.Q.mass L = _
    unfold h
    ring
  have hb (x) : h x ≤ sc p 145 := by
    have ha : 1/Z.Q.mass L ≤ sc p 145 := by
      have hh := (inv_le_inv₀ hl₀ (inv_pos.mpr (sc_pos p 145))).mpr hl
      simpa only [one_div,inv_inv] using hh
    exact (div_le_div_of_nonneg_right
      (by split <;> norm_num : (if L x then (1:ℝ) else 0) ≤ 1) hl₀.le).trans ha
  refine ⟨P,h,⟨hnn,heq,Or.inr ⟨i,hi,?_,?_,Z.ν i,Z.ν y,?_⟩⟩,hb,?_⟩
  · intro x z hx
    unfold h L
    rw [stamp_dep p Z y i x z hx]
  · intro x hx
    have hm : L x := by
      by_contra hn
      simp [h,hn] at hx
    exact hm.1
  · intro x
    have hk := (he.bounded _ (pair_edge hi hy)).2 x
    have hc : h x * Z.K {i,y} x ≤ Real.exp (sc p 401) := by
      apply le_trans (mul_le_mul ((hb x).trans (by linarith [Real.add_one_le_exp (sc p 145)] :
        sc p 145 ≤ Real.exp (sc p 145))) hk.2 hk.1 (Real.exp_pos _).le)
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr hp.pair
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc ((Z.ν i).nn _)) ((Z.ν y).nn _)
  · have he' : P.avg (J Z y) = restrictMean Z.Q L (J Z y) / Z.Q.mass L := by
      rw [of_tilt heq,restrictMean,Prob.avg,Prob.avg,sum_div]
      exact sum_congr rfl fun x _ => by by_cases hm : L x <;> simp [h,hm]; ring
    rw [he',div_le_iff₀ hl₀]
    exact hL

end Choice
end ScreenDrop
open ScreenDrop

theorem screen_or_drop :
    ∀ᶠ p : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → k < p →
    ∀ (I V : Type) [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
      (A : OptProblem I V) (Z : OptResult A), Pre p k Z → OptEstimates p k Z →
    ∀ y (hy : y ∈ A.future), Side p Z y →
    Z.Q.avg (J Z y) ≤ Z.E + (sc p 166)⁻¹ →
    (send p Z y hy).acceptable A.old (centreLoss p) ∨
    ∃ (P : Prob (I → V)) (h : (I → V) → ℝ), Change p Z y P h ∧
      (∀ x, h x ≤ sc p 145) ∧ P.avg (J Z y) ≤ Z.E - 2 * Params.epsDrop p := by
  filter_upwards [scale_at] with p hp
  intro k _ hk I V _ _ _ _ A Z hz he y hy hs hav
  by_cases h : ∀ i ∈ A.old, Z.Q.mass (fun x => ¬ stamp p Z y i x) ≤ (sc p 143)⁻¹
  · exact Or.inl (accept hp hz hy h)
  push Not at h
  obtain ⟨i,hi,hfail⟩ := h
  obtain ⟨hl,hL⟩ := pass hp hk hz hy hs hav hi hfail.le
  exact Or.inr (choose hp he hy hi hl hL)


end R3.Transfer

end

/-! Isolating an old position. Only its incident old and mixed factors
cross the partition, all other factors are absorbed by a single mask. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Star
open Params

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {p : ℕ} {χ : ℝ} {hp : Large p}
variable (A : StarInput p χ I V) (B : PathBundle I V)
variable {Q : Prob (I → V)} {e : Finset I} {v : I}

def oldBoundary (v : I) := (pairs A.O).filter (fun e => v ∈ e)
def away (v : I) := (pairs A.O).filter (fun e => v ∉ e)
def arms (v : I) := A.mix.filter (fun e => v ∈ e)
def boundary (v : I) := oldBoundary A v ∪ arms A v
def cross (Q : Prob (I → V)) : Fac I V :=
  fun e => if e ∈ pairs A.O then starKernel Q e else A.U e
def crossed (Q : Prob (I → V)) (v : I) := mulF (cross A Q) (boundary A v)

lemma edge_all (e : Finset I) (he : e ∈ A.old ∪ A.mix) : e.card = 2 := A.edges _ he

lemma edge_mix (e : Finset I) (he : e ∈ A.mix) : e.card = 2 :=
  A.edges _ (mem_union_right _ he)

lemma edge_old (e : Finset I) (he : e ∈ A.old) : e.card = 2 :=
  A.edges _ (mem_union_left _ he)

lemma cross_old (Q : Prob (I → V)) (he : e ∈ pairs A.O) :
    cross A Q e = starKernel Q e := by simp [cross,he]

lemma cross_new (Q : Prob (I → V)) (he : e ∈ A.mix) :
    cross A Q e = A.U e := by
  have hn : e ∉ pairs A.O := fun h => disjoint_left.mp A.sep (A.base h) he
  simp [cross,hn]

lemma cross_mem (he : e ∈ boundary A v) : e ∈ A.old ∪ A.mix := by
  rcases mem_union.mp he with h|h
  · exact mem_union_left _ (A.base (mem_filter.mp h).1)
  exact mem_union_right _ (mem_filter.mp h).1

lemma cross_card (e : Finset I) (he : e ∈ boundary A v) : e.card = 2 :=
  A.edges e (cross_mem A he)

lemma cross_at (e : Finset I) (he : e ∈ boundary A v) : v ∈ e := by
  rcases mem_union.mp he with h|h <;> exact (mem_filter.mp h).2

lemma cross_bound (hQ : Q.dom (sc p 420) (Prob.pi Q.marg)) (hp : Large p) :
    BoundedFac (cross A Q) (boundary A v) (sc p 420) := by
  intro e he
  rcases mem_union.mp he with h|h
  · rw [cross_old A _ (mem_filter.mp h).1]
    exact kernel_bound hQ _ _ (mem_filter.mp h).1
  · rw [cross_new A _ (mem_filter.mp h).1]
    exact large_factors A.boundedU (hp.mono (by decide)) _ (mem_filter.mp h).1

lemma split_old (Q : Prob (I → V)) (v : I) (x : I → V) :
    kg (starKernel Q) A.O x = mulF (starKernel Q) (oldBoundary A v) x *
      mulF (starKernel Q) (away A v) x := by
  unfold kg mulF oldBoundary away
  exact (prod_filter_mul_prod_filter_not _ _ _).symm

lemma split_cross (Q : Prob (I → V)) (v : I) (x : I → V) :
    crossed A Q v x =
      mulF (starKernel Q) (oldBoundary A v) x * mulF A.U (arms A v) x := by
  have hd : Disjoint (oldBoundary A v) (arms A v) :=
    disjoint_left.mpr fun _ he hm =>
      disjoint_left.mp A.sep (A.base (mem_filter.mp he).1) (mem_filter.mp hm).1
  unfold crossed boundary mulF
  rw [prod_union hd]
  exact congrArg₂ (· * ·)
    (prod_congr rfl fun e he => congrFun (cross_old A Q (mem_filter.mp he).1) x)
    (prod_congr rfl fun e he => congrFun (cross_new A Q (mem_filter.mp he).1) x)

lemma split_all (x : I → V) : mulF A.H A.old x =
    kg A.H A.O x * mulF A.H (A.old \ pairs A.O) x := by
  unfold mulF kg
  rw [mul_comm]
  exact (prod_sdiff A.base).symm

variable {A B}

namespace First
variable (s : First A hp B)
include s

lemma sub_mass [Nonempty V] (z : B.Ω) {E : Finset (Finset I)} (he : E ⊆ pairs A.O) :
    (Prob.pi (B.Q z).marg).avg (mulF (starKernel (B.Q z)) E) ≤ 2 :=
  old_mass hp A.size (fun _ h => core_edges A _ (he h)) (s.cap z)
    (fun _ h => s.ku z _ (he h))

lemma complement [Nonempty V] (z : B.Ω) (v : I) (W : (I → V) → ℝ) (_hn : ∀ x, 0 ≤ W x)
    (hav : ∀ g : (I → V) → ℝ, Depends A.O g → (∀ x, 0 ≤ g x) →
      (Prob.pi A.π).avg (fun x => g x * W x) ≤ 4 * (Prob.pi A.π).avg g) :
    (Prob.pi (B.Q z).marg).avg (fun x => mulF (starKernel (B.Q z)) (away A v) x * W x) ≤ 8 := by
  let D := mulF (starKernel (B.Q z)) (away A v)
  have hb := kernel_bound (s.cap z) (away A v)
  have hd : Depends A.O D := fun x y h => prod_congr rfl fun e he =>
    (hb _ he).1 _ _ (fun i hi => h i ((mem_powersetCard.mp (mem_filter.mp he).1).1 hi))
  obtain ⟨g,hg,hgn,he⟩ := s.pi_form z
  have ho := hav (fun x => g x * D x)
    (fun x y h => congrArg₂ (· * ·) (hg x y h) (hd x y h))
    (fun x => mul_nonneg (hgn x) (nonneg_prod hb _))
  have hr : (Prob.pi (B.Q z).marg).avg D ≤ 2 := s.sub_mass z (filter_subset ..)
  have hh : (Prob.pi (B.Q z).marg).avg (fun x => D x * W x) ≤
      4 * (Prob.pi (B.Q z).marg).avg D := by
    simpa only [Prob.avg,he,mul_assoc] using ho
  exact hh.trans (by linarith)

lemma old_dom (z : Live A B) (x : I → V) :
    (restart z).w x ≤ Real.exp (sc p 245) * (Prob.pi (B.Q z.val).marg).w x * mulF A.H A.old x := by
  have ht := (Prob.pi (B.Q z.val).marg).nn x
  have hH := core_nn A x
  have hR : 0 ≤ mulF A.H (A.old \ pairs A.O) x :=
    nonneg_prod (L:=sc p 400) (fun e he => A.boundedH e (mem_sdiff.mp he).1) x
  rcases (restart z).nn x |>.eq_or_lt with hx|hx
  · rw [← hx]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le ht) (nonneg_prod A.boundedH x)
  have hg := (restart_good z hx).2.1
  have hL := s.out.lift z.val x (Real.exp (sc p 166) * kg A.H A.O x)
    (mul_nonneg (Real.exp_pos _).le hH)
    ((start_cap A hp x).trans_eq (by ring))
  have hi : 1 + sc p 180 + sc p 166 + sc p 242 ≤ sc p 245 := by
    linarith only [sc_one p 242,hp.mono (i:=180) (j:=242) (by decide),
      hp.mono (i:=166) (j:=242) (by decide),
      show 4 * sc p 242 ≤ sc p 245 from hp.times (by decide)]
  apply (restart_le z x).trans
  rw [split_all]
  refine (mul_le_mul (mul_le_mul (by linarith [Real.add_one_le_exp 1] :
    (2:ℝ) ≤ Real.exp 1) hL (Prob.nn ..) (Real.exp_pos _).le)
    (A.rbound x hg) (A.rnn x) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hi) ht) (mul_nonneg hH hR))
  simp only [Real.exp_add]
  exact le_of_eq (by ring)

lemma restart_dom (z : Live A B) :
    (restart z).dom (sc p 415) (Prob.pi (B.Q z.val).marg) := by
  have hsize := hp.card A.size (edge_old A)
  have hmax : sc p 245 + A.old.card * sc p 400 ≤ sc p 415 := by
    have hm := mul_le_mul_of_nonneg_right
      (hsize.trans (hp.mono (j:=400) (by decide))) (sc_pos p 400).le
    nlinarith only [hm,hp.mono (i:=245) (j:=400) (by decide),sc_one p 400,
      show 2 * (sc p 400)^2 ≤ sc p 415 from hp.mult (by decide)]
  intro x
  have hn := (Prob.pi (B.Q z.val).marg).nn x
  refine (s.old_dom z x).trans ((mul_le_mul_of_nonneg_left (upper_prod A.boundedH x)
    (mul_nonneg (Real.exp_pos _).le hn)).trans ?_)
  rw [mul_right_comm, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hmax) hn


lemma isolate [Nonempty V] (z : Live A B) (v : I) (hv : v ∈ A.O) :
    ∃ U : (I → V) → ℝ, Depends (univ.erase v) U ∧
      (Prob.pi (B.Q z.val).marg).avg U ≤ 8 ∧
      ∀ x, 0 ≤ crossed A (B.Q z.val) v x ∧ 0 ≤ U x ∧
        (restart z).w x ≤ Real.exp (cut p) * crossed A (B.Q z.val) v x *
          (Prob.pi (B.Q z.val).marg).w x * U x := by
  obtain ⟨W,hd,hn,hw,hr⟩ := A.isolate v hv
  let G := starKernel (B.Q z.val)
  have hg := kernel_bound (s.cap z.val) (away A v)
  have hg' : Depends (univ.erase v) (mulF G (away A v)) := by
    intro x y h
    refine prod_congr rfl fun e he => (hg e he).1 x y ?_
    intro i hi
    have hne : i ≠ v := by rintro rfl;exact (mem_filter.mp he).2 hi
    exact h _ (mem_erase.mpr ⟨hne, mem_univ _⟩)
  have hh := cross_bound A (v:=v) (s.cap z.val) hp
  refine ⟨fun x => mulF G (away A v) x * W x,
    fun x y h => congrArg₂ (· * ·) (hg' x y h) (hd x y h),
    s.complement z.val v W hn hw,?_⟩
  intro x
  have hC : 0 ≤ crossed A (B.Q z.val) v x := nonneg_prod hh x
  have hW := mul_nonneg (nonneg_prod hg x) (hn x)
  have hq := (Prob.pi (B.Q z.val).marg).nn x
  refine ⟨hC,hW,?_⟩
  rcases ((restart z).nn x).eq_or_lt with hx | hx
  · rw [← hx]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le hC) hq) hW
  have h1 := restart_price z hx
  have h2 := hr x (restart_good z hx).2.1
  have h3 := mul_pos (Real.exp_pos (sc p 182))
    (mul_pos (pi_pos (restart_good z hx).1)
      (mulF_pos (restart_good z hx).1 (pairs A.O)))
  have hi : 1 + sc p 182 + sc p 167 ≤ cut p := by
    unfold cut
    linarith only [sc_one p 182,hp.mono (i:=167) (j:=182) (by decide),
      show 3 * sc p 182 ≤ sc p 190 from hp.times (by decide)]
  refine (restart_le z x).trans ((mul_le_mul (mul_le_mul
    (by linarith [Real.add_one_le_exp 1] : (2:ℝ) ≤ Real.exp 1) h1 (Prob.nn ..)
    (Real.exp_pos _).le) h2 (A.rnn x) (mul_pos (Real.exp_pos _) h3).le).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hi) hC) hq) hW)
  rw [split_old,split_cross]
  simp only [Real.exp_add]
  unfold G arms
  exact le_of_eq (by ring)

end First

def Second (z : Live A B) (C : PathBundle I V) : Prop :=
  Step p 610 A.a (B.Q z.val).marg (restart z) (A.old ∪ A.mix) univ A.O
    (crossed A (B.Q z.val)) (sc p 415) C

lemma second_exists [Nonempty V] (go : Engine I V) (s : First A hp B) (z : Live A B) :
    ∃ C, Second z C := by
  choose! W hW using s.isolate z
  exact run_step go hp A.coeff A.size (by decide) (by decide) (sc_one ..) le_rfl
    (fun e he => ⟨A.edges e he,subset_univ _⟩) (s.restart_dom z)
    (full_tilt (s.restart_dom z)) hW

end R3.Star

end

noncomputable section
open scoped Classical
open Finset Filter Real
namespace R3.Transfer.Arm
open Opt Params Clone
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {O E C : Finset I} {y i : I} {A : OptProblem I V} {Z : OptResult A}
  {p k : ℕ} {P : Prob (I → V)} {h : (I → V) → ℝ}

lemma smooth (Z : OptResult A) (i : I) (v : V) : (Z.Q.marg i).w v ≤ 2 * (Z.ν i).w v := by
  have h := mul_le_mul_of_nonneg_right Z.good.refresh_rate.2.le ((Z.Q.marg i).nn v)
  have hk := mul_nonneg Z.good.refresh_rate.1.le ((A.π i).nn v)
  simp only [OptResult.ν]
  linarith only [h,hk,(Z.Q.marg i).nn v]

lemma co_weight {m n u v : ℝ} (hm : 0 < m) (hn : 0 < n)
    (a b c : ℝ) (ha : 0 ≤ a) (_hb : 0 ≤ b) (hc : 0 ≤ c)
    (hu : u ≤ m*a) (hv : v ≤ n*b) (_hu₀ : 0 ≤ u) (hv₀ : 0 ≤ v)
    {g : ℝ} (h : g*m*n ≤ c*u*v) : g ≤ c*a*b := by
  apply le_of_mul_le_mul_right _ (mul_pos hm hn)
  calc
    _ = g*m*n := by ring
    _ ≤ c*u*v := h
    _ ≤ c*(m*a)*(n*b) := mul_le_mul (mul_le_mul_of_nonneg_left hu hc) hv hv₀
      (mul_nonneg hc (mul_nonneg hm.le ha))
    _ = _ := by ring

lemma marginal_le (Q : Prob (I → V)) {e : Finset I} (hi : i ∈ e) (x : I → V) :
    Q.within e x ≤ (Q.marg i).w (x i) := by
  rw [Prob.marg,Prob.map_w]
  exact Q.mass_mono (fun u hu => hu i hi)

lemma fcap {μ ν : Prob V} (hn : ∀ x, 0 ≤ h x)
    (hb : ∀ x, 0 < h x → basic p Z y i x)
    (hc : ∀ x, h x * Z.K {i,y} x * (Z.ν i).w (x i) * (Z.ν y).w (x y) ≤
        exp (sc p 401) * μ.w (x i) * ν.w (x y)) (x : I → V) :
    h x * Z.K {i,y} x ≤ exp (sc p 401) * liftRatio (Z.ν i) μ (x i) * liftRatio (Z.ν y) ν (x y) := by
  have hu := (zero_le_one.trans (ratio_one (Z.ν i) μ (x i)))
  have hv := (zero_le_one.trans (ratio_one (Z.ν y) ν (x y)))
  rcases (hn x).eq_or_lt with h'|h'
  · rw [← h',zero_mul];positivity
  have hxy : 0 < Z.Q.within {i,y} x := (hb x h').1
  have hi : 0 < (Z.ν i).w (x i) :=
    pos_of_mul_pos_right ((hxy.trans_le (marginal_le _ (mem_insert_self ..) x)).trans_le
      (smooth Z _ _)) (by norm_num)
  have hy : 0 < (Z.ν y).w (x y) :=
    pos_of_mul_pos_right ((hxy.trans_le (marginal_le _ (mem_insert_of_mem
      (mem_singleton_self y)) x)).trans_le (smooth Z _ _)) (by norm_num)
  exact co_weight hi hy _ _ _ hu hv (exp_pos _).le (lift_den _ μ hi) (lift_den _ ν hy)
    (μ.nn _) (ν.nn _) (hc x)

omit [Fintype I] [DecidableEq I] [Fintype V] in
lemma default_factors {U D : Finset (Finset I)} {F : Fac I V} {L : ℝ}
    (hu : U ⊆ D) (hl : 0 ≤ L) (hf : BoundedFac F U L) :
    ∃ T : Fac I V, BoundedFac T D L ∧ ∀ x, mulF T D x = mulF F U x := by
  let T : Fac I V := fun e => if e ∈ U then F e else fun _ => 1
  refine ⟨T,?_,?_⟩
  · intro e _
    by_cases he : e ∈ U
    · simpa only [T,ite_eq_left he] using hf e he
    · simp only [T,ite_eq_right he]
      exact ⟨fun _ _ _ => rfl,fun _ => ⟨zero_le_one,one_le_exp hl⟩⟩
  · intro x
    rw [mulF,mulF,← prod_subset hu (f:=fun e => T e x) (fun e _ hn => by simp [T,hn])]
    exact prod_congr rfl fun e he => by simp [T,he]

lemma change_factor {Q : Prob (I → V)} (b : splitBase C y Q)
    (hy : y ∈ A.future) (v : V) (he : Change p Z y P h)
    (hdom : ∀ i ∈ A.old, ∀ a, (Q.marg i).w a ≤ 2*(Z.ν i).w a)
    {U D : Finset (Finset I)} (hu : U ⊆ D)
    (hE : ∀ i ∈ A.old, ({i,y}:Finset I) ∈ U)
    (hk : BoundedFac Z.K U (sc p 400)) (hp : 1 ≤ p)
    (hs : 9 * exp (sc p 401) ≤ exp (sc p 499)) :
    ∃ (R : Prob (I → V)) (F : Fac I V), (∀ x, R.w x = Fitting.base R C x) ∧
      BoundedFac F D (sc p 499) ∧ ∀ x,
        R.w x * mulF F D x = (joinAt A.old y v Q (Z.ν y)).w x * (h x * mulF Z.K U x) := by
  have hk' (e) (hem : e ∈ U) : Depends e (Z.K e) ∧
      ∀ x, 0 ≤ Z.K e x ∧ Z.K e x ≤ exp (sc p 499) := by
    have hh := hk _ hem
    exact ⟨hh.1,fun x => ⟨(hh.2 x).1,(hh.2 x).2.trans (exp_le_exp.mpr (sc_mono hp (by decide)))⟩⟩
  rcases he.arm with h1|⟨i,hi,hd,hb,μ,ν,hc⟩
  · obtain ⟨F,hF,heq⟩ := default_factors hu (sc_pos _ _).le hk'
    refine ⟨_,F,split_join b (not_old hy) v (Z.ν y),hF,?_⟩
    intro x
    rw [heq,h1,one_mul]
  let a := liftRatio (Z.ν i) μ
  let d := liftRatio (Z.ν y) ν
  have ha : ∀ z, 1 ≤ a z := ratio_one (Z.ν i) μ
  have hv : ∀ z, 1 ≤ d z := ratio_one (Z.ν y) ν
  obtain ⟨R,c,hcp,hc9,hR,hchange⟩ := tilt_joint b (not_old hy) hi v (Z.ν y) a d ha hv
    (ratio_cost _ _ _ (hdom i hi)) (ratio_cost _ _ _ (fun z => by linarith [(Z.ν y).nn z]))
  let e : Finset I := {i,y}
  have hem : e ∈ U := hE i hi
  let f (x : I → V) := c * (h x * Z.K e x) / (a (x i) * d (x y))
  have hf : Depends e f := by
    intro x z hx
    unfold f
    rw [hd x z hx,(hk e hem).1 x z hx,hx i (mem_insert_self ..),
      hx y (mem_insert_of_mem (mem_singleton_self ..))]
  have hfb (x) : 0 ≤ f x ∧ f x ≤ exp (sc p 499) := by
    have ha' : 0 < a (x i) := zero_lt_one.trans_le (ha _)
    have hd' : 0 < d (x y) := zero_lt_one.trans_le (hv _)
    have hden := mul_pos ha' hd'
    refine ⟨div_nonneg (mul_nonneg hcp.le (mul_nonneg (he.nn x) ((hk _ hem).2 x).1)) hden.le,?_⟩
    apply (div_le_iff₀ hden).mpr
    apply le_trans (mul_le_mul_of_nonneg_left (fcap he.nn hb hc x) hcp.le)
    change c * (exp (sc p 401) * a (x i) * d (x y)) ≤ _
    rw [← mul_assoc,← mul_assoc,mul_assoc _ (a _) (d _)]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hc9
      (exp_pos _).le).trans hs) hden.le
  let T : Fac I V := fun r => if r=e then f else Z.K r
  have ht : BoundedFac T U (sc p 499) := by
    intro r hr
    by_cases hh : r=e
    · subst r
      simpa only [T,ite_true] using And.intro hf hfb
    · simpa only [T,ite_eq_right hh] using hk' r hr
  obtain ⟨F,hF,heq⟩ := default_factors hu (sc_pos _ _).le ht
  refine ⟨R,F,hR,hF,?_⟩
  intro x
  rw [heq,mulF,mulF,← mul_prod_erase _ _ hem,← mul_prod_erase U (fun r => Z.K r x) hem]
  have hrest : (∏ r ∈ U.erase e, T r x) = ∏ r ∈ U.erase e, Z.K r x :=
    prod_congr rfl fun r hr => by simp [T,(mem_erase.mp hr).1]
  rw [hrest,show T e x = f x by simp [T]]
  have ha' : 0 < a (x i) := zero_lt_one.trans_le (ha _)
  have hd' : 0 < d (x y) := zero_lt_one.trans_le (hv _)
  calc
    _ = R.w x * c * (h x * Z.K e x) * (∏ r ∈ U.erase e, Z.K r x) / (a (x i)*d (x y)) := by
      unfold f; ring
    _ = _ := by rw [hchange];field_simp

end R3.Transfer.Arm

end

/-! One representation for the ordinary, conditioned and simultaneous
experiments of §7 of Hexagon 2612.02598v2. An empty family of neighbours
gives the two single-block cases. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Transfer

structure Program (p k : ℕ) (I V J : Type) [Fintype I] [DecidableEq I] [Fintype V]
    [Fintype J] where
  A : Option J → OptProblem I V
  Z : ∀ j, OptResult (A j)
  pre : ∀ j, Pre p k (Z j)
  y : Option J → I
  ynew : ∀ j, y j ∈ (A j).future
  X : J → I
  Y : J → I
  inj : Function.Injective Y
  Yold : ∀ j, Y j ∈ (A none).old
  Xold : ∀ j, X j ∈ (A (some j)).old
  size : Fintype.card (Option J) * Fintype.card I ≤ Params.t p
  α : Option J → I → ℝ
  rate : ∀ j, Rates p k (A j).future (α j)
  eqX : ∀ j, α (some j) (X j) = α none (y none)
  eqY : ∀ j, α (some j) (y (some j)) = α none (Y j)
  hard : Option J → (I → V) → Prop
  swap : ∀ b x, (∀ y ∈ (A b).future, ∃ (z : I → V) (v : I), v ∈ (A b).future ∧
      hard b z ∧ (∀ i ∈ (A b).old, z i = x i) ∧ z v = x y) → hard b x
  v₀ : V
  P : Option J → Prob (I → V)
  h : Option J → (I → V) → ℝ
  tilt : ∀ b, Change p (Z b) (y b) (P b) (h b)
  share : ∀ j, sep (P none) (y none) (Y j) = sep (P (some j)) (X j) (y (some j))
  score : ∀ b, (P b).avg (R3.Transfer.J (Z b) (y b)) ≤ sc p 8 + 1

variable {p k : ℕ} {I V J : Type} [Fintype I] [DecidableEq I] [Fintype V] [Fintype J]
namespace Program
variable (F : Program p k I V J)

def D : Wire I J where
  O j := (F.A j).old
  y := F.y
  X := F.X
  Y := F.Y
  yout j := Clone.not_old (F.ynew j)
  inj := F.inj
  own := F.Yold
  recv := F.Xold

def prior : Wire.Space I J → Prob V
  | (none,i) => if i ∈ F.D.live none then (F.Z none).ν i else Clone.atom F.v₀
  | (some j,i) => if i ∈ (F.A (some j)).old ∧ i ≠ F.X j then (F.Z (some j)).ν i
      else Clone.atom F.v₀

def alloc (z : Wire.Space I J) : ℝ := F.α z.1 z.2 / (Params.t p : ℝ)^2

def localP (b : Option J) : Prob (I → V) :=
  (F.P b).map (pad (F.A b).old (F.y b) F.v₀)

def K (b : Option J) : Fac I V := (F.Z b).K

def newCap : Option J → Finset I → ℝ
  | none, e => bump p (F.A none) e
  | some j,e =>
      if F.X j ∈ e ∧ ¬ e ⊆ (F.A (some j)).old then
        (F.A none).L {F.Y j,F.y none} + sc p 220
      else bump p (F.A (some j)) e

def target (b : Option J) (π : I → Prob V) : OptProblem I V :=
  { F.A b with
    hard := F.hard b
    π := π
    α := F.α b
    L := F.newCap b
    ω := 0
    targets := ∅ }

def fresh (Q : Prob (Wire.Space I J → V)) (b : Option J) (i : I) : Prob V :=
  if i ∈ (F.A b).future then (Q.map (fun x => x ∘ F.D.σ b)).marg (F.y b) else (Q.map (fun x => x ∘ F.D.σ b)).marg i

def reference (b : Option J) (i : I) : Prob V :=
  if i ∈ (F.A b).future then F.prior (F.D.σ b (F.y b)) else F.prior (F.D.σ b i)

def price (e : Finset (Wire.Space I J)) : ℝ :=
  F.D.lift F.D.mixEdges (fun b a _ => (F.A b).L a) e (fun _ => F.v₀)

def paid (ε : ℝ) : Prop :=
  ∃ (Q : Prob (Wire.Space I J → V)) (Y : ∀ b, OptTrial (F.target b (F.fresh Q b))),
    (∀ b, Prior p (F.A b).future (F.reference b) (F.fresh Q b) (F.α b)) ∧
    (∀ b, ∀ j ∈ (F.A b).future, ∀ i ∈ (F.A b).old,
      sep (Y b).Q j i = sep (Q.map (fun x => x ∘ F.D.σ b)) (F.y b) i) ∧
    (∑ b, (F.target b (F.fresh Q b)).energy (Y b).Q (Y b).M) ≤
      (∑ b, (F.P b).avg (R3.Transfer.J (F.Z b) (F.y b))) + ε

structure Matched {χ : ℝ} (S : StarInput p χ (Wire.Space I J) V)
    (R : Wire.Source F.D F.prior F.localP) : Prop where
  law : S.T = R.T
  pos : ∀ x, S.good x → 0 < R.T.w x
  prior : S.π = F.prior
  alloc : S.a = F.alloc
  old : S.old = F.D.oldAll
  mix : S.mix = F.D.mixAll
  H : S.H = F.D.lift F.D.oldEdges F.K
  L : S.L = F.price
  reg : regulated S
  support : ∀ x, S.good x → ∀ b, ∃ z, F.hard b z ∧
    ∀ i ∈ F.D.live b, z i = x (F.D.σ b i)

end Program
end R3.Transfer

end

/-! Conditional densities on a subproduct. At a null condition we use
density one. In particular the resulting fibres are normalized everywhere. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Transfer.Wire

variable {I G V : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    [Fintype V]

def port (A : Finset I) (x y : I → V) : ℝ :=
  @ite ℝ (∀ i ∈ A, y i = x i) (Classical.propDecidable _) 1 0

omit [Fintype I] [Fintype V] [DecidableEq I] in
lemma port_dep (A : Finset I) (x : I → V) : Depends A (port A x) := by
  intro y z h
  unfold port
  have he : (∀ i ∈ A, y i = x i) ↔ (∀ i ∈ A, z i = x i) :=
    ⟨fun hy i hi => (h _ hi).symm.trans (hy _ hi),fun hz i hi => (h _ hi).trans (hz _ hi)⟩
  simp only [he]
  split_ifs <;> rfl

omit [Fintype I] [Fintype V] in
lemma port_union (A B : Finset I) (x y : I → V) :
    port (A ∪ B) x y = port A x y * port B x y := by
  have he : (∀ i ∈ A ∪ B, y i = x i) ↔ (∀ i ∈ A, y i = x i) ∧ (∀ i ∈ B, y i = x i) :=
    ⟨fun h => ⟨fun i hi => h i (mem_union_left _ hi), fun i hi => h i (mem_union_right _ hi)⟩,
     fun h i hi => (mem_union.mp hi).elim (h.1 i) (h.2 i)⟩
  unfold port
  simp only [he]
  split_ifs <;> norm_num <;> grind

omit [Fintype I] [Fintype G] [Fintype V] [DecidableEq I] in
lemma port_image (σ : I → G) (A : Finset I) (x y : G → V) :
    port (A.image σ) x y = port A (x ∘ σ) (y ∘ σ) := by
  simp only [port,Finset.forall_mem_image,Function.comp_apply]
  split_ifs <;> rfl

lemma port_within (Q : Prob (I → V)) (A : Finset I) (x : I → V) :
    Q.avg (port A x) = Q.within A x := rfl

lemma within_sub (Q : Prob (I → V)) {A B : Finset I} (hAB : A ⊆ B) (x : I → V) :
    Q.within B x ≤ Q.within A x :=
  Q.mass_mono fun _ hy i hi => hy i (hAB hi)

lemma within_ac {P Q : Prob (I → V)} (h : P.ac Q) (A : Finset I) {x : I → V}
    (hx : 0 < P.within A x) : 0 < Q.within A x := by
  rw [Prob.within_res] at hx ⊢
  exact Opt.ac_iff.mp (Opt.ac_map h _) _ hx

def jointCond (π : I → Prob V) (P : Prob (I → V)) (A B : Finset I) (x : I → V) :=
  if 0 < P.within A x then
    P.within (A ∪ B) x / (P.within A x * (Prob.pi π).within B x)
  else 1

lemma jointCond_nn (π : I → Prob V) (P : Prob (I → V)) (A B : Finset I) (x : I → V) :
    0 ≤ jointCond π P A B x := by
  unfold jointCond
  split
  · exact div_nonneg (P.mass_nonneg _) (mul_nonneg (P.mass_nonneg _) (Prob.mass_nonneg ..))
  exact zero_le_one

lemma jointCond_dep (π : I → Prob V) (P : Prob (I → V)) (A B : Finset I) :
    Depends (A ∪ B) (jointCond π P A B) := by
  intro x y h
  have hA : P.within A x = P.within A y :=
    Opt.within_dep _ _ x y (fun i hi => h i (mem_union_left _ hi))
  have hB : (Prob.pi π).within B x = (Prob.pi π).within B y :=
    Opt.within_dep _ _ x y (fun i hi => h i (mem_union_right _ hi))
  simp only [jointCond,hA,hB,Opt.within_dep P _ x y h]

lemma jointCond_mul {π : I → Prob V} {P : Prob (I → V)} (h : P.ac (Prob.pi π))
    (A B : Finset I) (x : I → V) :
    P.within A x * (Prob.pi π).within B x * jointCond π P A B x =
      P.within (A ∪ B) x := by
  rcases (P.mass_nonneg (fun y => ∀ i ∈ A, y i = x i)).eq_or_lt with hn|hn
  · have ha : P.within A x = 0 := hn.symm
    rw [ha,zero_mul,zero_mul]
    exact le_antisymm (P.mass_nonneg _) ((within_sub P subset_union_left x).trans_eq ha)
  have ha : 0 < P.within A x := hn
  rw [jointCond,ite_eq_left ha]
  rcases (P.mass_nonneg (fun y => ∀ i ∈ A ∪ B, y i = x i)).eq_or_lt with hm|hm
  · rw [show P.within (A ∪ B) x = 0 from hm.symm,zero_div,mul_zero]
  have hb := within_ac h B (lt_of_lt_of_le hm (within_sub P subset_union_right x))
  exact mul_div_cancel₀ _ (mul_pos ha hb).ne'

lemma jointCond_avg {π : I → Prob V} {P : Prob (I → V)} (h : P.ac (Prob.pi π))
    {A B : Finset I} (hd : Disjoint A B) (x : I → V) :
    fibreAvg π B (jointCond π P A B) x = 1 := by
  let M := Prob.pi π
  have ha (y : I → V) : P.within A (splice B y x) = P.within A x :=
    Opt.within_dep _ _ _ _ fun i hi => by simp [splice,disjoint_left.mp hd hi]
  have hb (y : I → V) : M.within B (splice B y x) = M.within B y :=
    Opt.within_dep _ _ _ _ fun i hi => by simp [splice,hi]
  have he (y z : I → V) :
      port (A ∪ B) (splice B y x) z = port A x z * port B z y := by
    rw [port_union]
    have hf : (∀ i ∈ A, z i = splice B y x i) ↔ (∀ i ∈ A, z i = x i) := by
      exact forall_congr' fun i => forall_congr' fun hi => by
        simp [splice,disjoint_left.mp hd hi]
    have hg : (∀ i ∈ B, z i = splice B y x i) ↔ (∀ i ∈ B, y i = z i) := by
      exact forall_congr' fun i => forall_congr' fun hi => by simp [splice,hi,eq_comm]
    simp only [port,hf,hg]
    split_ifs <;> rfl
  have hstep (y : I → V) :
      P.within (A ∪ B) (splice B y x) / M.within B y =
        P.avg (fun z => port A x z * (port B z y / M.within B z)) := by
    rw [← port_within,div_eq_mul_inv,← Prob.avg_mul]
    apply Opt.avg_eq
    intro z _
    rw [he]
    by_cases hn : ∀ i ∈ B, y i = z i
    · rw [Opt.within_dep M _ _ _ hn,div_eq_mul_inv,mul_assoc]
    · simp only [port,hn,ite_false,mul_zero,zero_mul,zero_div]
  have hint : M.avg (fun y => P.within (A ∪ B) (splice B y x) / M.within B y) =
      P.within A x := by
    simp_rw [hstep]
    rw [M.avg_comm P (fun y z => port A x z * (port B z y / M.within B z)),← port_within]
    apply Opt.avg_eq
    intro z hz
    have hz' := M.within_pos B (Opt.ac_iff.mp h z hz)
    simp only [div_eq_mul_inv,Prob.avg_const_mul,Prob.avg_mul,port_within,
      mul_inv_cancel₀ hz'.ne',mul_one]
  change M.avg (fun y => jointCond π P A B (splice B y x)) = 1
  by_cases hh : 0 < P.within A x
  · have heq (y : I → V) : jointCond π P A B (splice B y x) =
        P.within (A ∪ B) (splice B y x) / M.within B y * (P.within A x)⁻¹ := by
      rw [jointCond,ha,ite_eq_left hh]
      change _ / (_ * M.within B _) = _
      rw [hb,div_eq_mul_inv,mul_inv_rev,div_eq_mul_inv,mul_assoc]
    simp only [heq,Prob.avg_mul,hint,mul_inv_cancel₀ hh.ne']
  simp only [jointCond,ha,hh,ite_false,Prob.avg_one]

lemma fibre_project [Nonempty V] (π : G → Prob V) (σ : I → G) (hs : Function.Injective σ)
    (B : Finset I) (f : (I → V) → ℝ) (x : G → V) :
    fibreAvg π (B.image σ) (fun y => f (y ∘ σ)) x =
      fibreAvg (π ∘ σ) B f (x ∘ σ) := by
  unfold fibreAvg
  rw [← project_pi _ _ hs,Prob.avg_map]
  congr 1
  funext y
  apply congrArg f
  funext i
  simp only [Function.comp_apply,splice]
  by_cases h : i ∈ B
  · rw [ite_eq_left h, ite_eq_left (mem_image_of_mem σ h)]
  have hn : σ i ∉ B.image σ := by
    intro hh
    obtain ⟨u, hu, he⟩ := mem_image.mp hh
    exact h (hs he ▸ hu)
  rw [ite_eq_right hn,ite_eq_right h]

omit [Fintype I] [Fintype G] [Fintype V] [DecidableEq I] in
lemma lift_dep {σ : I → G} {A : Finset I} {f : (I → V) → ℝ} (hf : Depends A f) :
    Depends (A.image σ) (fun y => f (y ∘ σ)) :=
  fun x y h => hf (x ∘ σ) (y ∘ σ) fun i hi => h (σ i) (mem_image_of_mem σ hi)

lemma independent_port (π : G → Prob V) {A B : Finset G}
    {f : (G → V) → ℝ} (hf : Depends A f) (hd : Disjoint A B) (x : G → V) :
    (Prob.pi π).avg (fun y => f y * port B x y) = (Prob.pi π).avg f * (Prob.pi π).within B x := by
  rw [← Prob.avg_pi_splice π B (fun y => f y * port B x y)]
  have he (y z : G → V) : f (splice B y z) * port B x (splice B y z) = f z * port B x y :=
    congrArg₂ (· * ·) (hf _ _ (fun i hi => by simp [splice,disjoint_left.mp hd hi]))
      (port_dep B x _ _ (fun i hi => by simp [splice,hi]))
  simp only [he,Prob.avg_mul,Prob.avg_const_mul,port_within]

lemma propagate {π : G → Prob V} {P : Prob (I → V)} {σ : I → G}
    (hs : Function.Injective σ) (hac : P.ac (Prob.pi (π ∘ σ)))
    {A B : Finset I} {C : Finset G} (hd : Disjoint C (B.image σ))
    (hsub : A.image σ ⊆ C) {f : (G → V) → ℝ} (hf : Depends C f)
    (hbase : ∀ x, (Prob.pi π).avg (fun y => f y * port (A.image σ) x y) =
      P.within A (x ∘ σ)) (x : G → V) :
    (Prob.pi π).avg (fun y => f y * jointCond (π ∘ σ) P A B (y ∘ σ) *
      port ((A ∪ B).image σ) x y) = P.within (A ∪ B) (x ∘ σ) := by
  let k := jointCond (π ∘ σ) P A B
  have hj (y : G → V) :
      f y * k (y ∘ σ) * port ((A ∪ B).image σ) x y =
        (f y * port (A.image σ) x y) * port (B.image σ) x y * k (x ∘ σ) := by
    rw [image_union, mul_assoc (f y) (port _ _ _),← port_union]
    by_cases hh : ∀ i ∈ A.image σ ∪ B.image σ, y i = x i
    · have h' : ∀ i ∈ (A ∪ B).image σ, y i = x i := by rw [image_union]; exact hh
      have hk : k (y ∘ σ) = k (x ∘ σ) := lift_dep (jointCond_dep _ _ _ _) y x h'
      rw [hk]
      ring
    simp only [port,ite_eq_right hh,mul_zero,zero_mul]
  let h (y : G → V) := f y * port (A.image σ) x y
  have hh : Depends C h := fun y z hyz => congrArg₂ (· * ·) (hf _ _ hyz)
    (port_dep _ _ _ _ (fun i hi => hyz i (hsub hi)))
  change (Prob.pi π).avg (fun y => f y * k (y ∘ σ) * _) = _
  simp_rw [hj]
  rw [Prob.avg_mul]
  have hr := independent_port π hh hd x
  unfold h at hr
  rw [hr,hbase]
  have hp : (Prob.pi π).within (B.image σ) x = (Prob.pi (π ∘ σ)).within B (x ∘ σ) := by
    rw [Prob.within_pi,Prob.within_pi,prod_image hs.injOn]
    rfl
  rw [hp]
  exact jointCond_mul hac A B _

end R3.Transfer.Wire

end

/-! Transfer of the old and mixed price estimates through the last experiment. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Star
open Params

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {p : ℕ} {χ : ℝ} {hp : Large p}
variable {A : StarInput p χ I V} {B : PathBundle I V}

namespace Second

variable {z : Live A B} {C : PathBundle I V}
variable (c : Second z C) (s : First A hp B)

lemma out (c : Second z C) :
    Step p 610 A.a (B.Q z.val).marg (restart z) (A.old ∪ A.mix) univ A.O
      (crossed A (B.Q z.val)) (sc p 415) C := c

include c

lemma good (u : C.Ω) (x : I → V) (hx : 0 < (C.Q u).w x) : A.good x :=
  (restart_good z (c.out.dom.support u x hx).1).2.1

lemma cap (hp : Large p) (u : C.Ω) : (C.Q u).dom (sc p 420) (Prob.pi (C.Q u).marg) := by
  intro x
  apply (c.out.cap u x).trans
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Prob.nn ..)
  linarith [hp.mono (i:=180) (j:=415) (by decide),
    show 2*sc p 415 ≤ sc p 420 from hp.times (by decide)]

lemma ku (hp : Large p) (u : C.Ω) (e : Finset I) (he : e ∈ A.old ∪ A.mix) :
    KU (C.Q u).marg (starKernel (C.Q u)) e (1+eps p) (sc p 600) :=
  c.out.ku hp (by decide) A.coeff u he (A.edges _ he)

include s

lemma marginal (u : C.Ω) (i : I) :
    ((C.Q u).marg i).dom (sc p 660/A.a i) (A.π i) := by
  intro x
  have ha : valid p A.a := A.coeff
  have h0 := ha.pos i
  have he : sc p (610+1)/A.a i + sc p (630+1)/A.a i ≤ sc p 660/A.a i := by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ h0.le
    linarith only [hp.mono (i:=610+1) (j:=630+1) (by decide),
      show 2*sc p (630+1) ≤ sc p 660 from hp.times (by decide)]
  refine (c.out.marginal u i x).trans ((mul_le_mul_of_nonneg_left (s.out.marginal z.val i x)
    (Real.exp_pos _).le).trans ?_)
  rw [← mul_assoc,← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) (Prob.nn ..)

lemma weight (u : C.Ω) : Real.exp (-(sc p 660 * Real.exp (sc p 10))) ≤
    pre A B z.val * C.w u := by
  have hv : -(sc p 660 * Real.exp (sc p 10)) ≤
      -2 + -(sc p 640 * Real.exp (sc p 10)) + -(sc p 640 * Real.exp (sc p 10)) := by
    have h1 := Real.one_le_exp (sc_pos p 10).le
    have h2 : 4 * sc p 640 ≤ sc p 660 := hp.times (by decide)
    nlinarith only [h1,h2,sc_one p 640,
      mul_le_mul_of_nonneg_right h2 (Real.exp_pos (sc p 10)).le,
      one_le_mul_of_one_le_of_one_le (sc_one p 640) h1]
  have h2 : Real.exp (-2) ≤ 1/4 := by
    rw [Real.exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
    nlinarith [Real.add_one_le_exp 1]
  refine (Real.exp_le_exp.mpr hv).trans ?_
  rw [Real.exp_add,Real.exp_add]
  exact mul_le_mul
    ((mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans (s.pre_prob z))
    (c.out.prob u) (Real.exp_pos _).le (s.pre_pos z).le

lemma old_lift (u : C.Ω) (x : I → V) :
    (C.Q u).w x ≤ Real.exp (sc p 246) * (Prob.pi (C.Q u).marg).w x * mulF A.H A.old x := by
  have hx := nonneg_prod A.boundedH x
  have hν := (Prob.pi (C.Q u).marg).nn x
  have he : sc p 180 + sc p 245 ≤ sc p 246 := by
    linarith [hp.mono (i:=180) (j:=245) (by decide),
      show 2 * sc p 245 ≤ sc p 246 from hp.times (by decide)]
  refine (c.out.lift u x (Real.exp (sc p 245) * mulF A.H A.old x) (by positivity)
    ((s.old_dom z x).trans_eq (by ring))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) hν) hx)
  rw [Real.exp_add]
  exact le_of_eq (by ring)

lemma prior [Nonempty V] (u : C.Ω) :
    (C.Q u).avg (fun x => max 0
      ((∑ e ∈ A.old, max 0 (Real.log (starKernel (C.Q u) e x))) -
       (Real.log (mulF A.H A.old x) + sc p 250))) ≤ eps p :=
  old_price hp A.size (edge_old A) (c.cap hp u)
    (fun e he => c.ku hp u e (mem_union_left _ he)) (c.old_lift s u)

lemma ku_others (u : C.Ω) {v : I} (hv : v ∈ A.O) {e : Finset I} (he : e ∈ A.mix)
    (hi : v ∈ e) (f : Finset I) (hf : f ∈ boundary A v) (hne : f ≠ e) :
    KU (C.Q u).marg (cross A (B.Q z.val)) f 10 (sc p 500) := by
  have hcard := cross_card A f hf
  rcases mem_union.mp hf with ho|hm
  · have hA := (mem_filter.mp ho).1
    have hh := pair_to_rect (K:=starKernel (B.Q z.val)) hcard
      (s.out.power z.val _ hA) (fun _ => rfl)
    have h := ku_shift (m:=630) (u:=610+1) hp (by decide) (by decide) (by decide)
      A.coeff (by linarith [rate_pos p]) (by linarith [hp.rsmall]) hcard
      ((kernel_bound (s.cap z.val) (pairs A.O) _ hA).1)
      (fun i _ => c.out.marginal u i) hh
    simpa only [KU,cross_old A _ hA] using h
  · obtain ⟨hm',hi'⟩ := mem_filter.mp hm
    have h := ku_shift (m:=680) (u:=660) hp (by decide) (by decide) (by decide)
      A.coeff (by norm_num) (by norm_num) hcard (A.boundedU _ hm').1
      (fun i _ => c.marginal s u i) (A.powers v hv e he hi f hm' hi' hne)
    simpa only [KU,cross_new A _ hm'] using h

lemma mixed [Nonempty V] (u : C.Ω) (e : Finset I) (he : e ∈ A.mix) :
    (C.Q u).avg (fun x => max 0
      (Real.log (starKernel (C.Q u) e x) - (A.L e + sc p 220))) ≤ eps p := by
  obtain ⟨v,hv,hi⟩ := A.incident e he
  obtain ⟨W,hd,hw,hh⟩ := c.out.cuts u v hv
  have hem : e ∈ boundary A v := mem_union_right _ (mem_filter.mpr ⟨he,hi⟩)
  refine mixed_price hp A.size (cross_card A (v:=v))
    (cross_bound A (s.cap z.val) hp) (c.cap hp u) hem
    (c.ku hp u e (mem_union_right _ he)) (c.ku_others s u hv he hi)
    (cross_at A) hd (fun x => (hh x).1) hw (A.limits e he).1 ?_
    (fun x => (hh x).2)
  intro x hx
  rw [cross_new A _ he]
  exact A.ubound e he x (c.good u x hx)

end Second
end R3.Star

end

noncomputable section
open scoped Classical
open Finset Filter Real
namespace R3.Transfer.Arm
open Opt Params Clone
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {O E C : Finset I} {y i : I} {A : OptProblem I V} {Z : OptResult A}
  {p k : ℕ} {P : Prob (I → V)} {h : (I → V) → ℝ}

lemma change_dep (_hy : y ∈ A.future) (he : Change p Z y P h) :
    Depends (insert y A.old) h := by
  rcases he.arm with h1|⟨i,hi,hd,_⟩
  · exact fun _ _ _ => (h1 _).trans (h1 _).symm
  · intro x z hx
    apply hd
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact hx _ (mem_insert_of_mem hi)
    · exact hx j (mem_insert.mpr (Or.inl (mem_singleton.mp hj)))

lemma change_within (he : Change p Z y P h) {D : Finset I} (hd : Depends D h) (x : I → V) :
    P.within D x = h x * Z.Q.within D x := by
  simp only [Prob.within,Prob.mass_eq_sum,mul_sum]
  exact sum_congr rfl fun z hz => by rw [he.tilt,hd z x (mem_filter.mp hz).2]

lemma normalization (he : Change p Z y P h) : Z.Q.avg h = 1 := by
  rw [← P.total]
  exact sum_congr rfl fun x _ => by rw [he.tilt,mul_comm]

lemma mean_bound {R Q : Prob (I → V)} {k h : (I → V) → ℝ}
    (hne : i ≠ y) (hd : Depends {i,y} h)
    (hn : ∀ x, 0 ≤ h x) (hz : Q.avg h = 1) {b : ℝ}
    (hb : ∀ x, 0 < h x →
      R.avg (fun z => if onPair i y x z then k z else 0) ≤ b * Q.within {i,y} x) :
    R.avg (fun x => h x * k x) ≤ b := by
  let a (u : V × V) := Function.update (fun _ : I => u.1) y u.2
  let w (u : V × V) (x : I → V) : ℝ := if onPair i y (a u) x then 1 else 0
  have hw (x : I → V) (u : V × V) : onPair i y (a u) x ↔ (x i,x y) = u := by
    cases u; simp [onPair,a,Function.update_of_ne hne]
  have hsum (x : I → V) : (∑ u, h (a u) * w u x) = h x := by
    rw [sum_eq_single (x i,x y)]
    · have heq : h (a (x i,x y)) = h x := by
        apply hd
        intro j hj
        rcases mem_insert.mp hj with rfl|hj
        · simp [a,Function.update_of_ne hne]
        · rw [mem_singleton.mp hj];simp [a]
      unfold w;rw [ite_eq_left ((hw x _).mpr rfl),heq,mul_one]
    · intro u _ hn
      unfold w;rw [ite_eq_right (mt (hw x u).mp (Ne.symm hn)),mul_zero]
    · simp
  have hq : ∑ u, h (a u)*Q.avg (w u) = 1 := by
    simp_rw [← Prob.avg_const_mul]
    rw [← Q.avg_sum univ (fun u x => h (a u) * w u x)]
    simpa only [hsum] using hz
  have hr : R.avg (fun x => h x*k x) =
      ∑ u, h (a u) * R.avg (fun x => w u x * k x) := by
    simp_rw [← Prob.avg_const_mul]
    rw [← R.avg_sum univ (fun u x => h (a u) * (w u x * k x))]
    apply R.avg_congr_w
    intro x _
    simp only [← mul_assoc,← sum_mul,hsum]
  rw [hr,← mul_one b,← hq,mul_sum]
  apply sum_le_sum
  intro u _
  rcases (hn (a u)).eq_or_lt with h₀|h₀
  · rw [← h₀,zero_mul,zero_mul,mul_zero]
  rw [mul_left_comm b]
  apply mul_le_mul_of_nonneg_left _ h₀.le
  have hw' : Q.avg (w u) = Q.within {i,y} (a u) := by
    unfold Prob.within Prob.mass w onPair
    simp only [forall_mem_insert,mem_singleton,forall_eq]
    congr 1
    funext x
    congr 1
  rw [hw']
  exact le_trans (le_of_eq (R.avg_congr_w fun x _ => by simp only [w,ite_mul,one_mul,zero_mul]))
    (hb _ h₀)

lemma pair_host (hy : y ∈ A.future) :
    pairs (insert y A.old) ⊆ A.edges := by
  rw [insert_pairs (not_old hy)]
  exact union_subset (fun _ h => old_edge h) (fun _ h => arm_edge hy h)

omit [Fintype I] [DecidableEq I] [Fintype V] in
lemma prod_dep {D : Finset I} {U : Finset (Finset I)} {K : Fac I V}
    (hs : ∀ e ∈ U, e ⊆ D) {c : ℝ} (hk : BoundedFac K U c) :
    Depends D (mulF K U) := by
  exact fun x z hx => prod_congr rfl fun e he =>
    (hk e he).1 x z fun _ hi => hx _ (hs e he hi)

lemma join_zero {O : Finset I} (hy : y ∉ O) (v : V) (σ : I → Prob V) :
    joinAt O y v (Prob.pi σ) (σ y) = (Prob.pi σ).map (pad O y v) := by
  apply prob_ext
  funext x
  rw [join_w hy,pad_weight,Prob.within_pi,Prob.within_pi,prod_insert hy]
  simp only [padded,mul_comm]

lemma join_test0 {O : Finset I} (hy : y ∉ O) (v : V) (σ : I → Prob V)
    {f : (I → V) → ℝ} (hd : Depends (insert y O) f) :
    (joinAt O y v (Prob.pi σ) (σ y)).avg f = (Prob.pi σ).avg f := by
  rw [join_zero hy]; exact avg_pad _ _ _ _ hd

lemma join_test1 (O : Finset I) (y : I) (v : V) (Q : Prob (I → V)) (ν : Prob V)
    {f : (I → V) → ℝ} (hd : Depends (insert y O) f) :
    (joinAt O y v Q ν).avg f =
      Q.avg (fun z => ν.avg (fun x => f (Function.update z y x))) := by
  rw [join_avg]
  apply Q.avg_congr_w
  intro z _
  exact ν.avg_congr_w fun x _ => hd _ _ (fun _ hi => pad_apply v _ hi)

omit [Fintype I] [Fintype V] in
lemma tested {O : Finset I} {y i : I} {f : (I → V) → ℝ}
    (hi : i ∈ O) (x : I → V) (hf : Depends (insert y O) f) :
    Depends (insert y O) (fun z => if onPair i y x z then f z else 0) := by
  intro z w hz
  simp only [onPair,hz _ (mem_insert_of_mem hi),hz _ (mem_insert_self ..),hf z w hz];congr 1

lemma total0 (hs : Side p Z y) (hy : y ∈ A.future) (v : V) (hc : Change p Z y P h)
    (hd : Depends (insert y A.old) (kg Z.K (insert y A.old))) :
    (joinAt A.old y v (Prob.pi Z.ν) (Z.ν y)).avg
      (fun x => h x * kg Z.K (insert y A.old) x) ≤ 1+(sc p 162)⁻¹ := by
  rcases hc.arm with hh|⟨i,hi,ha,hb,_⟩
  · simp only [hh,one_mul,join_test0 (not_old hy) v Z.ν hd]
    simpa only [graphMass,ite_true] using hs.total₀
  · apply mean_bound (show i ≠ y from fun h => not_old hy (h ▸ hi)) ha hc.nn (normalization hc)
    intro x hx
    rw [join_test0 (not_old hy) v Z.ν (tested hi x hd)]
    exact (hb _ hx).2.1

lemma total1 (hs : Side p Z y) (hy : y ∈ A.future) (v : V) (hc : Change p Z y P h)
    (hd : Depends (insert y A.old) (mulF Z.K (arms A.old y))) :
    (joinAt A.old y v Z.Q (Z.ν y)).avg
      (fun x => h x * mulF Z.K (arms A.old y) x) ≤ 1+(sc p 162)⁻¹ := by
  rcases hc.arm with hh|⟨i,hi,ha,hb,_⟩
  · simp only [hh,one_mul]
    rw [join_test1 _ _ _ _ _ hd]
    simpa only [armMass,ite_true] using hs.total₁
  · apply mean_bound (show i ≠ y from fun h => not_old hy (h ▸ hi)) ha hc.nn (normalization hc)
    intro x hx
    rw [join_test1 _ _ _ _ _ (tested hi x hd)]
    exact (hb _ hx).2.2.1

lemma pos_input (he : Change p Z y P h) (hy : y ∈ A.future) {x : I → V}
    (hx : 0 < P.within (insert y A.old) x) :
    0 < h x ∧ 0 < Z.Q.within (insert y A.old) x ∧
      ∃ z, 0 < Z.Q.w z ∧ same (insert y A.old) z x := by
  rw [change_within he (change_dep hy he)] at hx
  have hz : 0 < Z.Q.within (insert y A.old) x := pos_of_mul_pos_right hx (he.nn _)
  refine ⟨pos_of_mul_pos_left hx hz.le,hz,?_⟩
  rw [Prob.within,Prob.mass_eq_sum] at hz
  by_contra hh
  exact not_le.mpr hz (sum_nonpos fun z hm => le_of_not_gt fun h' => hh ⟨z,h',(mem_filter.mp hm).2⟩)

lemma use_factor (hy : y ∈ A.future) (v : V) (he : Change p Z y P h)
    {U : Finset (Finset I)} {Q : Prob (I → V)} {C : Finset I}
    (b : splitBase C y Q)
    (hdom : ∀ i ∈ A.old, ∀ a, (Q.marg i).w a ≤ 2*(Z.ν i).w a)
    (hu : U ⊆ visible (insert y A.old) C)
    (hE : ∀ i ∈ A.old, ({i,y}:Finset I) ∈ U)
    (hk : BoundedFac Z.K U (sc p 400)) (hp : 1 ≤ p)
    (hs : 9 * exp (sc p 401) ≤ exp (sc p 499))
    (htot : (joinAt A.old y v Q (Z.ν y)).avg (fun x => h x * mulF Z.K U x) ≤
        1 + (sc p 162)⁻¹)
    (hf : ∀ x, 0 < P.within (insert y A.old) x →
      0 < Q.within A.old x * (Z.ν y).w (x y) * mulF Z.K U x)
    (r : (I → V) → ℝ)
    (heq : ∀ x, r x = log (Z.Q.within (insert y A.old) x /
      (Q.within A.old x * (Z.ν y).w (x y) * mulF Z.K U x))) :
    Ref p (P.map (pad A.old y v)) (insert y A.old) C r := by
  let M := P.map (pad A.old y v)
  obtain ⟨R,F,hr,hF,hw⟩ := change_factor b hy v he hdom hu hE hk hp hs
  have hx (x) (hz : 0 < M.w x) : R.w x * mulF F (visible (insert y A.old) C) x =
      h x * (Q.within A.old x * (Z.ν y).w (x y) * mulF Z.K U x) := by
    rw [hw,join_w (not_old hy),ite_eq_left (padded_pos hz).1]
    ring
  refine ⟨R,F,hr,hF,?_,?_,?_⟩
  · intro x hz
    have hu' := (padded_pos hz).2
    rw [hx _ hz]
    exact mul_pos (pos_input he hy hu').1 (hf x hu')
  · simp_rw [hw]
    exact htot
  · intro x hz
    have h' := (pos_input he hy (padded_pos hz).2).1
    rw [hx x hz,heq,pad_weight,ite_eq_left (show ∀ i ∉ insert y A.old, x i = v from (padded_pos hz).1),
      change_within he (change_dep hy he),mul_div_mul_left _ _ h'.ne']

omit [Fintype V] in
lemma vis_sub {S : Finset I} {U : Finset (Finset I)}
    (ha : U ⊆ pairs S) (hb : ∀ e ∈ U, ¬ e ⊆ C) : U ⊆ visible S C := by
  exact fun e he => mem_insert_of_mem (mem_union_left _ (mem_union_left _
    (mem_filter.mpr ⟨ha he,hb e he⟩)))

lemma arms_in (hy : y ∈ A.future) : arms A.old y ⊆ pairs (insert y A.old) := by
  rw [insert_pairs (not_old hy)];exact subset_union_right

lemma all_ref0 (Z : OptResult A) (hy : y ∈ A.future)
    (ho : OptEstimates p k Z) (hs : Side p Z y) (v : V) (hc : Change p Z y P h)
    (hp : 1 ≤ p) (hcap : 9*exp (sc p 401) ≤ exp (sc p 499)) :
    Ref p (P.map (pad A.old y v)) (insert y A.old) ∅ (raw₀ Z y) := by
  let O := insert y A.old
  have hb : BoundedFac Z.K (pairs O) (sc p 400) := fun e he => ho.bounded e (pair_host hy he)
  have hd : Depends O (kg Z.K O) := prod_dep (fun _ he => (mem_powersetCard.mp he).1) hb
  apply use_factor hy v hc (Q:=Prob.pi Z.ν) (U:=pairs O) (Or.inl ⟨rfl,Z.ν,rfl⟩)
    (fun i _ a => by rw [marg_pi];linarith [(Z.ν i).nn a]) _
    (fun i hi => arms_in hy (mem_image.mpr ⟨i,hi,rfl⟩)) hb hp hcap (total0 hs hy v hc hd)
  · intro x hx
    obtain ⟨_,_,z,hz,he⟩ := pos_input hc hy hx
    rw [Prob.within_pi]
    have he' : (∏ i ∈ A.old, (Z.ν i).w (x i)) =
        ∏ i ∈ A.old, (Z.ν i).w (z i) :=
      prod_congr rfl fun i hi => by rw [he i (mem_insert_of_mem hi)]
    rw [he',← he y (mem_insert_self ..),← show mulF Z.K (pairs O) z = mulF Z.K (pairs O) x from hd z x he]
    exact mul_pos (mul_pos (prod_pos fun i _ => nu_pos Z hz i) (nu_pos Z hz y))
      (prod_pos fun e _ => K_pos Z hz e)

  · intro x
    rw [raw₀,OptResult.Γ,Prob.within_pi,prod_insert (not_old hy),mul_comm ((Z.ν y).w (x y))]
    rfl
  · refine vis_sub (Subset.refl _) ?_
    intro e he hem
    have hle := card_le_card hem
    have h2 := (mem_powersetCard.mp he).2
    rw [card_empty] at hle
    omega

lemma all_ref1 (Z : OptResult A) (hy : y ∈ A.future)
    (ho : OptEstimates p k Z) (hs : Side p Z y) (v : V) (hc : Change p Z y P h)
    (hp : 1 ≤ p) (hcap : 9*exp (sc p 401) ≤ exp (sc p 499)) :
    Ref p (P.map (pad A.old y v)) (insert y A.old) (univ.erase y) (raw₁ Z y) := by
  have hb : BoundedFac Z.K (arms A.old y) (sc p 400) :=
    fun e he => ho.bounded e (arm_edge hy he)
  have hd := prod_dep (D:=insert y A.old)
    (fun e he => (mem_powersetCard.mp (arms_in hy he)).1) hb
  apply use_factor hy v hc (Q:=Z.Q) (U:=arms A.old y) (Or.inr rfl) (fun i _ => smooth Z i) _
    (fun i hi => mem_image.mpr ⟨i,hi,rfl⟩) hb hp hcap (total1 hs hy v hc hd)
  · intro x hx
    obtain ⟨_,_,z,hz,he⟩ := pos_input hc hy hx
    rw [← within_dep Z.Q A.old z x (fun i hi => he i (mem_insert_of_mem hi)),
        ← he y (mem_insert_self ..), ← hd z x he]
    exact mul_pos (mul_pos (Z.Q.within_pos _ hz) (nu_pos Z hz y)) (arm_pos Z hz _)

  · exact fun x => rfl
  · apply vis_sub (arms_in hy)
    intro e he hs'
    exact (mem_erase.mp (hs' (arm_pair (not_old hy) he).2.1)).1 rfl
end R3.Transfer.Arm

namespace R3.Transfer
open Arm Params

theorem arm_references :
    ∀ᶠ p : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → k < p →
    ∀ (I V : Type) [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
      (A : OptProblem I V) (Z : OptResult A), Pre p k Z → OptEstimates p k Z →
      ∀ y ∈ A.future, Side p Z y → ∀ (v₀ : V) (P : Prob (I → V)) (h : (I → V) → ℝ),
        Change p Z y P h →
        let M := P.map (pad A.old y v₀)
        Ref p M (insert y A.old) ∅ (raw₀ Z y) ∧
        Ref p M (insert y A.old) (univ.erase y) (raw₁ Z y) := by
  filter_upwards [eventually_ge_atTop 1,sc_absorb_one (by decide : 401<499) 10] with
    p hp hs k _ _ I V _ _ _ _ A Z _ ho y hy hside v P h hc
  have hcap : 9*exp (sc p 401) ≤ exp (sc p 499) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul (by norm_num) (exp_pos _).ne',log_exp,log_exp]
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<9),hs,sc_one p 401]
  exact ⟨all_ref0 _ hy ho hside v hc hp hcap,all_ref1 _ hy ho hside v hc hp hcap⟩

end R3.Transfer

end

noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Transfer.Program
variable {I V J : Type} [Fintype I] [DecidableEq I] [Fintype J] [Fintype V]
    {p k : ℕ} (F : Program p k I V J)

def cut (j : J) (v : V) : Prop :=
  ((F.Z none).ν (F.Y j)).w v ≤ 2 * ((F.Z none).Q.marg (F.Y j)).w v

structure Prepared (χ : ℝ) (gate : (I → V) → Prop) : Prop where
  small : (sc p 162)⁻¹ ^ 2 ≤ χ ∧ χ ≤ (sc p 142)⁻¹ ^ 2
  est : ∀ i, OptEstimates p k (F.Z i)
  side : ∀ i, Side p (F.Z i) (F.y i)
  bound : ∀ z, F.h none z ≤ sc p 145
  all : Nonempty J → ∀ z, F.h none z = 1
  pass : (F.localP none).mass (fun x => ¬ gate x) ≤ χ/10
  dep : ∀ j, Depends {F.X j,F.y (some j)} (F.h (some j))
  ready : ∀ j z, 0 < F.h (some j) z →
    basic p (F.Z (some j)) (F.y (some j)) (F.X j) z

def good (R : Wire.Source F.D F.prior F.localP) (gate : (I → V) → Prop)
    (x : Wire.Space I J → V) : Prop :=
  0 < R.T.w x ∧ gate (x ∘ F.D.σ none) ∧
  (∀ b, inpCaps p (F.Z b) (F.y b) (x ∘ F.D.σ b)) ∧
  (∀ b, |raw₀ (F.Z b) (F.y b) (x ∘ F.D.σ b)| ≤ sc p 163) ∧
  (∀ b, |raw₁ (F.Z b) (F.y b) (x ∘ F.D.σ b)| ≤ sc p 163) ∧
  (F.Z none).Q.within (F.A none).old (x ∘ F.D.σ none) ≤
    sc p 163 * (F.P none).within (F.A none).old (x ∘ F.D.σ none) ∧
  (∀ i ∈ (F.A none).old, omitted (F.Z none) (F.y none) i (x ∘ F.D.σ none) ≤ 2) ∧
  ∀ j, F.cut j (x (F.D.leaf j))

end R3.Transfer.Program

end

/-!
Interfaces for reoptimizing after the pair experiment of §7 of
Hexagon 2612.02598v2. The simultaneous support keeps each previously
required hard condition and adds a gate at every receiver future.
-/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Transfer
open Params

variable {p k : ℕ} {I V J : Type} [Fintype I] [DecidableEq I] [Fintype V] [Fintype J]

private lemma wide (hp : 100 ≤ p) : 100 ≤ vbase p :=
  (show (100:ℝ) ≤ (p:ℝ) by exact_mod_cast hp).trans
    (le_sc (by omega) (by decide : 1 ≤ 800))

private lemma positive_lower (p k : ℕ) : 0 < alphaTwo p k := by
  have hv := v_pos p
  have hr := r_pos p k
  unfold alphaTwo
  positivity

private lemma mixed_nonneg {A : OptProblem I V} (Z : OptResult A) {i y : I}
    (hi : i ∈ A.old) (hy : y ∈ A.future) : 0 ≤ A.L {i,y} :=
  Z.good.caps _ (Clone.arm_edge hy (mem_image_of_mem _ hi))

namespace Meeting
variable (M : Meeting p k I V J)

theorem after_rates (hp : 100 ≤ p) (b : Option J) :
    Rates p k (M.A b).future (M.coeff b) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,_⟩ := alpha_order (by omega : 1 ≤ p) (wide hp) k
  have h := h₂.trans (h₃.trans h₄)
  refine ⟨?_,?_,?_⟩
  · intro i
    cases b <;> simp only [coeff] <;> split <;> first | exact h₁ | exact h₁.trans h
  · intro i
    cases b <;> simp only [coeff] <;> split <;> first | exact h₅ | exact h.trans h₅
  · intro i hi u hu
    cases b with
    | none => simp only [coeff,ite_eq_left hi,ite_eq_left hu]
    | some j =>
      have hne (a : I) (ha : a ∈ (M.A (some j)).future) : a ≠ M.X j :=
        fun e => Clone.not_old ha (e.symm ▸ M.Xold j)
      simp only [coeff,ite_eq_right (hne i hi),ite_eq_right (hne u hu)]

theorem after_X (j : J) :
    M.coeff (some j) (M.X j) = M.coeff none (M.S none).sel := by
  rw [coeff,coeff,ite_eq_left rfl,ite_eq_left (M.S none).sel_mem]

theorem after_Y (j : J) :
    M.coeff (some j) (M.S (some j)).sel = M.coeff none (M.Y j) := by
  have hn : (M.S (some j)).sel ≠ M.X j :=
    fun e => Clone.not_old (M.S (some j)).sel_mem (e.symm ▸ M.Xold j)
  rw [coeff,coeff,ite_eq_right hn,ite_eq_right (mem_sdiff.mp (M.Yold j)).2]

theorem after_swap (b : Option J) (x : I → V)
    (h : ∀ y ∈ (M.A b).future, ∃ (z : I → V) (v : I), v ∈ (M.A b).future ∧
      M.support b z ∧ (∀ i ∈ (M.A b).old, z i = x i) ∧ z v = x y) :
    M.support b x := by
  cases b with
  | none => exact (M.pre none).swap x h
  | some j =>
    constructor
    · apply (M.pre (some j)).swap x
      intro y hy
      obtain ⟨z,v,hv,hz,h₁,h₂⟩ := h y hy
      exact ⟨z,v,hv,hz.1,h₁,h₂⟩
    · intro y hy
      obtain ⟨z,v,hv,hz,h₁,h₂⟩ := h y hy
      rw [← h₁ _ (M.Xold j),← h₂]
      exact hz.2 v hv

theorem edges_ok (b : Option J) : M.edges b ⊆ (M.A b).edges := by
  cases b with
  | none =>
    intro e he
    apply Clone.arm_edge (M.first_in none)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact mem_image_of_mem _ (M.Yold j)
  | some j =>
    intro e he
    rw [mem_singleton.mp he]
    exact Clone.arm_edge (M.first_in _) (mem_image_of_mem _ (M.Xold j))

end Meeting

namespace Program
variable (F : Program p k I V J)

private lemma packet_small (hp : 1 ≤ p) : alphaPacket p < beta p / 2 := by
  have hv := v_pos p
  have hv' : 2 ≤ vbase p := sc_two hp 800
  have ht : (t p:ℝ) ≤ vbase p := sc_mono hp (by decide : 3 ≤ 800)
  have hb : sc p 80 ≤ vbase p := sc_mono hp (by decide : 80 ≤ 800)
  have he := sc_pos p 80
  have h20 : 20 < vbase p ^ 8 :=
    (by norm_num : (20:ℝ) < 2^8).trans_le (pow_le_pow_left₀ (by norm_num) hv' 8)
  have hh : (t p:ℝ) * sc p 80 ≤ vbase p ^ 2 := by
    rw [sq]
    exact mul_le_mul ht hb he.le hv.le
  have hpow : 20 * vbase p ^ 2 < vbase p ^ 10 := by
    rw [show 10 = 8+2 by rfl, pow_add]
    exact mul_lt_mul_of_pos_right h20 (pow_pos hv _)
  rw [alphaPacket,beta,←one_div,div_div,div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [hh,hpow]

include F in
theorem p_pos : 1 ≤ p := by
  have hn : 1 ≤ Fintype.card I := Fintype.card_pos_iff.mpr ⟨F.y none⟩
  have h := (F.Z none).good.size
  rw [(F.pre none).sz] at h
  by_contra! hp
  have e : p = 0 := by omega
  have h₁ : Params.t p = 1 := by rw [e]; norm_num [Params.t,scN]
  omega

theorem target_good (b : Option J) (π : I → Prob V)
    (U : OptTrial (F.target b π)) : (F.target b π).Good := by
  have h := (F.Z b).good
  have hpacket := packet_small F.p_pos
  refine ⟨h.size,h.futures,h.beta,h.gap,?_,h.eta,h.refresh_rate,le_rfl,?_,
    empty_subset _,?_,?_⟩
  · intro i
    refine ⟨(positive_lower p k).trans_le ((F.rate b).lo i),?_⟩
    exact ((F.rate b).hi i).trans_lt (hpacket.trans_eq (by rw [target,(F.pre b).be]))
  · intro e he
    have h₀ := (F.Z b).good.caps e he
    have hd := sc_pos p 220
    change 0 ≤ F.newCap b e
    cases b with
    | none =>
      change 0 ≤ (F.A none).L e at h₀
      rw [newCap,bump]
      split <;> linarith
    | some j =>
      change 0 ≤ (F.A (some j)).L e at h₀
      rw [newCap]
      split
      · exact add_nonneg (mixed_nonneg (F.Z none) (F.Yold j) (F.ynew none)) hd.le
      rw [bump]
      split <;> linarith
  · have hex : ∃ x, 0 < U.Q.w x := by
      by_contra! hh
      have hm := sum_nonpos (s := univ) (fun i _ => hh i)
      rw [U.Q.total] at hm
      exact zero_lt_one.not_ge hm
    obtain ⟨x,hx⟩ := hex
    exact ⟨x,lt_of_le_of_ne ((F.target b π).prior.nn x)
      (fun he => hx.ne' (U.ac x he.symm)),U.hard _ hx⟩
  · intro x hh
    apply F.swap b x
    intro y hy
    obtain ⟨z,hz,he⟩ := hh y hy
    exact ⟨z,y,hy,hz,fun i hi => he i (mem_insert_of_mem hi),
      he _ (mem_insert_self _ _)⟩

end Program
end R3.Transfer

end

/-!
The joint source for the star transfer of §7 of Hexagon 2612.02598v2.
Inactive coordinates have deterministic priors. A leaf is drawn conditional
on its two shared values, so no positivity is assumed on null fibres.
-/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Transfer.Wire
variable {I J V : Type} [DecidableEq I] [Fintype I] [Fintype J] [Fintype V]

section Build
variable (D : Wire I J) (π : Space I J → Prob V) (P : Option J → Prob (I → V))

def headDensity (x : Space I J → V) : ℝ :=
  (P none).within (D.O none) (x ∘ D.σ none) /
    (Prob.pi (π ∘ D.σ none)).within (D.O none) (x ∘ D.σ none)

def rootDensity (x : Space I J → V) : ℝ :=
  jointCond (π ∘ D.σ none) (P none) (D.O none) {D.y none} (x ∘ D.σ none)

def branchDensity (j : J) (x : Space I J → V) : ℝ :=
  jointCond (π ∘ D.σ (some j)) (P (some j)) {D.X j,D.y (some j)}
    ((D.O (some j)).erase (D.X j)) (x ∘ D.σ (some j))

omit [Fintype I] [Fintype J] in
lemma pair_space (j : J) :
    ({D.X j,D.y (some j)}:Finset I).image (D.σ (some j)) = {D.hub,D.leaf j} := by
  simp [D.σ_X,D.σ_y]

omit [Fintype I] [Fintype J] in
lemma leaf_union (j : J) :
    {D.X j,D.y (some j)} ∪ (D.O (some j)).erase (D.X j) = D.live (some j) := by
  rw [insert_union,singleton_union,insert_comm,insert_erase (D.recv j)]
  rfl

omit [Fintype I] [Fintype J] in
lemma centre_union : D.O none ∪ {D.y none} = D.live none := by
  rw [union_singleton];rfl

omit [Fintype I] [Fintype J] in
lemma centre_image :
    (D.live none).image (D.σ none) = insert D.hub (D.old none) := by
  rw [live,image_insert];rfl

omit [Fintype I] [Fintype J] in
lemma branch_image (j : J) :
    (D.live (some j)).image (D.σ (some j)) =
      insert D.hub (insert (D.leaf j) (D.priv j)) := by
  rw [← D.leaf_union j,image_union,D.pair_space,insert_union,singleton_union]
  rfl

omit [Fintype I] [Fintype J] in
lemma leaf_old (j : J) : D.leaf j ∈ D.old none :=
  mem_image.mpr ⟨D.Y j, D.own j,rfl⟩

omit [Fintype I] [Fintype J] in
lemma hub_free : D.hub ∉ D.old none := by
  intro h
  obtain ⟨i,hi,he⟩ := mem_image.mp h
  have hi' : i = D.y none := D.slot_inj none he
  exact D.yout _ (hi' ▸ hi)

omit [Fintype I] [Fintype J] in
lemma branch_free (j : J) : Disjoint (D.priv j) (insert D.hub (D.old none)) := by
  rw [D.private_eq, ← D.centre_image]
  refine disjoint_left.mpr fun a ha ha' => ?_
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  obtain ⟨k,_,hk⟩ := mem_image.mp ha'
  simp [σ] at hk

omit [Fintype I] [Fintype J] in
lemma branch_distinct (j k : J) (h : j ≠ k) : Disjoint (D.priv j) (D.priv k) := by
  rw [D.private_eq,D.private_eq]
  refine disjoint_left.mpr fun a ha ha' => ?_
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  obtain ⟨l,_,hl⟩ := mem_image.mp ha'
  exact h (Option.some.inj (congrArg Prod.fst hl).symm)

omit [Fintype J] in
lemma head_dep : Depends (D.old none) (D.headDensity π P) := by
  unfold headDensity old
  exact lift_dep (f:=fun x => (P none).within (D.O none) x /
    (Prob.pi (π ∘ D.σ none)).within (D.O none) x) (fun x y h =>
      congrArg₂ (· / ·) (Opt.within_dep _ _ x y h) (Opt.within_dep _ _ x y h))

omit [Fintype J] in
lemma head_nn (x : Space I J → V) : 0 ≤ D.headDensity π P x :=
  div_nonneg (Prob.mass_nonneg ..) (Prob.mass_nonneg ..)

omit [Fintype J] in
lemma root_dep : Depends (insert D.hub (D.old none)) (D.rootDensity π P) := by
  rw [← D.centre_image,← D.centre_union]
  exact lift_dep (jointCond_dep _ _ _ _)

omit [Fintype J] in
lemma branch_dep (j : J) :
    Depends (insert D.hub (insert (D.leaf j) (D.priv j))) (D.branchDensity π P j) := by
  rw [← D.branch_image,← D.leaf_union]
  exact lift_dep (jointCond_dep _ _ _ _)

end Build

variable {D : Wire I J} {π : Space I J → Prob V} {P : Option J → Prob (I → V)} {v₀ : V}
namespace Inputs
variable (h : Inputs D π P v₀)

def fibres (h : Inputs D π P v₀) :
    StarFibres π (D.old none) D.hub D.leaf D.priv where
  xout := D.hub_free
  old := D.leaf_old
  inj := fun j k he => D.inj (congrArg Prod.snd he)
  priv := D.branch_free
  sep := D.branch_distinct
  tX := D.rootDensity π P
  tB := D.branchDensity π P
  dx := D.root_dep π P
  db := D.branch_dep π P
  nx _ := jointCond_nn ..
  nb _ _ := jointCond_nn ..
  ux := by
    let _ : Nonempty V := ⟨v₀⟩
    intro x
    have hd := disjoint_singleton_right.mpr (D.yout none)
    unfold rootDensity
    simpa only [image_singleton,hub,σ] using
      (fibre_project π (D.σ none) (D.slot_inj none) {D.y none}
        (jointCond _ _ _ _) x).trans (jointCond_avg (h.ac none) hd _)
  ub := by
    let _ : Nonempty V := ⟨v₀⟩
    intro j x
    have hd : Disjoint ({D.X j,D.y (some j)}:Finset I)
        ((D.O (some j)).erase (D.X j)) := by
      simp [D.yout (some j)]
    exact (fibre_project π (D.σ (some j)) (D.slot_inj (some j)) _
      (jointCond _ _ _ _) x).trans (jointCond_avg (h.ac (some j)) hd _)

include h
lemma head_avg (g : (I → V) → ℝ) (hg : Depends (D.O none) g) :
    (Prob.pi π).avg (fun x => D.headDensity π P x * g (x ∘ D.σ none)) =
      (P none).avg g := by
  let _ : Nonempty V := ⟨v₀⟩
  have hh := Opt.disintegrate (h.ac none) (D.O none) hg
  rw [← project_pi π (D.σ none) (D.slot_inj none),Prob.avg_map] at hh
  rw [project_pi π (D.σ none) (D.slot_inj none)] at hh
  exact hh

lemma head_total : (Prob.pi π).avg (D.headDensity π P) = 1 := by
  simpa only [mul_one,Prob.avg_one] using h.head_avg (fun _ => 1) (fun _ _ _ => rfl)

def all (h : Inputs D π P v₀) : Prob (Space I J → V) where
  w x := (Prob.pi π).w x * D.headDensity π P x * h.fibres.R x
  nn x := mul_nonneg (mul_nonneg (Prob.nn ..) (D.head_nn π P x)) (h.fibres.rnn x)
  total := by
    simp only [mul_assoc]
    exact (h.fibres.rnorm _ (D.head_dep π P)).trans h.head_total

lemma centre_mass (A : Finset (Space I J)) (ha : A ⊆ insert D.hub (D.old none))
    (x : Space I J → V) :
    h.all.within A x =
      (Prob.pi π).avg (fun y => D.headDensity π P y * D.rootDensity π P y * port A x y) := by
  let g := fun y => D.headDensity π P y * port A x y
  have hd : Depends (insert D.hub (D.old none)) g := fun y z he =>
    congrArg₂ (· * ·) (D.head_dep π P y z fun _ hi => he _ (mem_insert_of_mem hi))
      (port_dep _ _ _ _ fun _ hi => he _ (ha hi))
  calc
    _ = (Prob.pi π).avg (fun y => g y * h.fibres.R y) := by
      rw [← port_within]
      refine sum_congr rfl fun y _ => ?_
      dsimp only [all,g]
      ring
    _ = (Prob.pi π).avg (fun y => g y * h.fibres.tX y) := h.fibres.central g hd
    _ = _ := by
      apply congrArg (Prob.pi π).avg
      funext y
      dsimp only [g, fibres]
      ring

lemma centre_live (x : Space I J → V) :
    h.all.within ((D.live none).image (D.σ none)) x =
      (P none).within (D.live none) (x ∘ D.σ none) := by
  rw [h.centre_mass _ (D.centre_image.le),← D.centre_union]
  have hd : Disjoint (D.old none) (({D.y none}:Finset I).image (D.σ none)) := by
    rw [image_singleton]
    exact disjoint_singleton_right.mpr D.hub_free
  apply propagate (D.slot_inj none) (h.ac none) hd (Subset.refl _)
    (D.head_dep π P)
  intro y
  simp only [port_image]
  exact h.head_avg (port (D.O none) (y ∘ D.σ none)) (port_dep _ _)

lemma lifted_ac (b : Option J) : (h.all.map (fun x => x ∘ D.σ b)).ac
    (Prob.pi (π ∘ D.σ b)) := by
  let _ : Nonempty V := ⟨v₀⟩
  have ha : h.all.ac (Prob.pi π) := by
    intro x hx
    simp [all,hx]
  rw [← project_pi _ _ (D.slot_inj b)]
  exact Prob.ac_map ha _

omit [Fintype J] in
lemma supported (b : Option J) {R : Prob (I → V)} (ha : R.ac (Prob.pi (π ∘ D.σ b)))
    {y : I → V} (hy : 0 < R.w y) : padded (D.O b) (D.y b) v₀ y := by
  intro i hi
  have hpos : 0 < (π (D.σ b i)).w (y i) := Opt.pi_pos (Prob.ac_pos ha hy) i
  rw [h.dummy b i hi] at hpos
  by_contra hn
  simp [Clone.atom,hn] at hpos

omit [Fintype J] in
lemma padded_weight (b : Option J) {R : Prob (I → V)}
    (ha : R.ac (Prob.pi (π ∘ D.σ b))) (y : I → V) :
    R.w y = if padded (D.O b) (D.y b) v₀ y then R.within (D.live b) y else 0 := by
  have hh : R.map (pad (D.O b) (D.y b) v₀) = R := by
    apply Opt.prob_ext
    funext u
    rw [Prob.map]
    dsimp only
    have he : ∀ x : I → V, (@ite ℝ (pad (D.O b) (D.y b) v₀ x = u) (Classical.propDecidable _) (R.w x) 0) =
        (if x = u then R.w x else 0) := by
      intro x
      rcases (R.nn x).eq_or_lt with hx|hx
      · simp [← hx]
      have he' : pad (D.O b) (D.y b) v₀ x = x := by
        funext i
        by_cases hi : i ∈ D.live b
        · exact pad_apply v₀ x hi
        exact (pad_padded _ _ v₀ x i hi).trans (h.supported b ha hx i hi).symm
      rw [he']
      split_ifs <;> rfl
    simp only [he]
    simp
  have hr := pad_weight R (D.O b) (D.y b) v₀ y
  rw [hh] at hr
  unfold padded live
  split_ifs at hr ⊢ <;> assumption

lemma project_live (b : Option J) (hv : ∀ x, h.all.within ((D.live b).image (D.σ b)) x =
      (P b).within (D.live b) (x ∘ D.σ b)) :
    h.all.map (fun x => x ∘ D.σ b) = P b := by
  apply Opt.prob_ext
  funext y
  let x := Function.extend (D.σ b) y (fun _ => v₀)
  have he : x ∘ D.σ b = y := funext fun i => (D.slot_inj b).extend_apply y (fun _ => v₀) i
  rw [h.padded_weight b (h.lifted_ac b),h.padded_weight b (h.ac b),← he,
    project_within,hv]

lemma centre : h.all.map (fun x => x ∘ D.σ none) = P none :=
  h.project_live none h.centre_live

omit h in
private lemma sep_cell (Q : Prob (I → V)) (i j : I) (x : I → V) :
    (sep Q i j).w (x i,x j) = Q.within {i,j} x := by
  rw [sep,Prob.map_w,Prob.within]
  apply congrArg Q.mass
  funext y
  apply propext
  simp

lemma shared (j : J) (x : Space I J → V) :
    h.all.within {D.hub,D.leaf j} x =
      (P (some j)).within {D.X j,D.y (some j)} (x ∘ D.σ (some j)) := by
  have he := project_within h.all (D.σ none) {D.y none,D.Y j} x
  rw [h.centre,← sep_cell,image_insert,image_singleton,h.share] at he
  rw [← sep_cell (P (some j))]
  simp only [Function.comp_apply,D.σ_X,D.σ_y]
  exact he.symm

lemma leaf_pair (j : J) (x : Space I J → V) :
    (Prob.pi π).avg (fun y => (D.headDensity π P y * D.rootDensity π P y) *
      port (({D.X j,D.y (some j)} : Finset I).image (D.σ (some j))) x y) =
      (P (some j)).within {D.X j,D.y (some j)} (x ∘ D.σ (some j)) := by
  have hs : ({D.hub,D.leaf j} : Finset (Space I J)) ⊆ insert D.hub (D.old none) :=
    insert_subset_insert _ (singleton_subset_iff.mpr (D.leaf_old j))
  rw [D.pair_space,← h.centre_mass _ hs,h.shared]

lemma leaf_live (j : J) (x : Space I J → V) :
    h.all.within ((D.live (some j)).image (D.σ (some j))) x =
      (P (some j)).within (D.live (some j)) (x ∘ D.σ (some j)) := by
  let g := fun y => D.headDensity π P y * port ((D.live (some j)).image (D.σ (some j))) x y
  let C := insert D.hub (D.old none)
  have hsub : (D.live (some j)).image (D.σ (some j)) ⊆ C ∪ D.priv j := by
    rw [D.branch_image]
    exact insert_subset_iff.mpr
      ⟨mem_union_left _ (mem_insert_self ..), insert_subset_iff.mpr
        ⟨mem_union_left _ (mem_insert_of_mem (D.leaf_old j)),subset_union_right⟩⟩
  have hd : Depends (C ∪ D.priv j) g := fun y z he =>
    congrArg₂ (· * ·) (D.head_dep π P y z fun _ hi => he _ (mem_union_left _ (mem_insert_of_mem hi)))
      (port_dep _ _ _ _ fun _ hi => he _ (hsub hi))
  have hf : Depends C (fun y => D.headDensity π P y * D.rootDensity π P y) :=
    fun y z he => congrArg₂ (· * ·) (D.head_dep π P y z fun _ hi =>
      he _ (mem_insert_of_mem hi)) (D.root_dep π P y z he)
  have hc : ({D.X j,D.y (some j)}:Finset I).image (D.σ (some j)) ⊆ C := by
    rw [D.pair_space]
    exact insert_subset_insert _ (singleton_subset_iff.mpr (D.leaf_old j))
  have hp := propagate (D.slot_inj (some j)) (h.ac (some j)) (B:=(D.O (some j)).erase (D.X j))
    (D.branch_free j).symm hc hf (h.leaf_pair j) x
  rw [D.leaf_union] at hp
  calc
    _ = (Prob.pi π).avg (fun y => g y * h.fibres.R y) := by
      rw [← port_within]
      refine sum_congr rfl fun y _ => ?_
      dsimp only [all,g]
      ring
    _ = (Prob.pi π).avg (fun y => g y * (h.fibres.tX y * h.fibres.tB j y)) :=
      h.fibres.leaf j g hd
    _ = _ := by
      refine Eq.trans ?_ hp
      apply congrArg (Prob.pi π).avg
      funext y
      dsimp only [g, fibres, branchDensity]
      ring

lemma project (b : Option J) : h.all.map (fun x => x ∘ D.σ b) = P b := by
  cases b
  · exact h.centre
  · exact h.project_live _ (h.leaf_live _)

lemma on_block (b : Option J) {x : Space I J → V} (hx : 0 < h.all.w x) :
    0 < (P b).w (x ∘ D.σ b) := by
  rw [← h.project b]
  exact hx.trans_le (h.all.map_ge (fun y => y ∘ D.σ b) x)

lemma weight_live (b : Option J) {x : Space I J → V} (hx : 0 < h.all.w x) :
    (P b).within (D.live b) (x ∘ D.σ b) = (P b).w (x ∘ D.σ b) := by
  have he := h.padded_weight b (h.ac b) (x ∘ D.σ b)
  rw [ite_eq_left (h.supported b (h.ac b) (h.on_block b hx))] at he
  exact he.symm

lemma future_ratio (x : Space I J → V) (hx : 0 < h.all.w x) :
    h.fibres.tX x = (P none).w (x ∘ D.σ none) /
      ((P none).within (D.O none) (x ∘ D.σ none) * (π D.hub).w (x D.hub)) := by
  change D.rootDensity π P x = _
  rw [rootDensity,jointCond,ite_eq_left ((P none).within_pos _ (h.on_block _ hx)),
    D.centre_union,h.weight_live _ hx,Prob.within_pi,prod_singleton]
  rfl

lemma leaf_ratio (j : J) (x : Space I J → V) (hx : 0 < h.all.w x) :
    h.fibres.tB j x = (P (some j)).w (x ∘ D.σ (some j)) /
      ((P (some j)).within {D.X j,D.y (some j)} (x ∘ D.σ (some j)) *
        D.localMass π (some j) ((D.O (some j)).erase (D.X j)) x) := by
  change D.branchDensity π P j x = _
  rw [branchDensity,jointCond,ite_eq_left ((P (some j)).within_pos _ (h.on_block _ hx)),
    D.leaf_union,h.weight_live _ hx,Prob.within_pi]
  rfl

end Inputs

theorem source_exists (D : Wire I J) (π : Space I J → Prob V)
    (P : Option J → Prob (I → V)) (v₀ : V) (h : Inputs D π P v₀) :
    Nonempty (Source D π P) := by
  refine ⟨⟨h.all, D.headDensity π P, h.fibres, D.head_dep π P, D.head_nn π P,
    fun _ => rfl, h.project, ?_, h.future_ratio, h.leaf_ratio⟩⟩
  intro x _
  rw [headDensity,Prob.within_pi]
  rfl

end R3.Transfer.Wire

end

/-! Averaging over the finitely many possible representatives and lowering
the chosen projected pair mass to the required threshold. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Promotion
open Site Params Pressure

variable {p k q : ℕ} {V : Type} [Fintype V] [Nonempty V]
  {A : OptProblem (Idx p k q) V} {L C : Finset (Label p q)}
  {ν : Idx p k q → Prob V} {r : Label p q}

omit [Nonempty V] in
theorem slot_size (Z : OptResult A) (hpost : Post p k Z) :
    Fintype.card (Idx p k q) ≤ t p := by
  rw [← hpost.sz]
  exact (Nat.le_succ _).trans Z.good.size

theorem fan_size (r : Label p q) (hi : Fintype.card (Idx p k q) ≤ t p) :
    2^k ≤ t p := by
  have h := Fintype.card_le_of_injective
    (fun j : Fin (2^k) => (Sum.inl (r,j) : Idx p k q))
    (fun _ _ h => (Prod.mk.inj (Sum.inl.inj h)).2)
  rw [Fintype.card_fin] at h
  exact h.trans hi

theorem plan_bound (hp : 1000 ≤ p) (hi : Fintype.card (Idx p k q) ≤ t p)
    (ha : 2^k ≤ t p) :
    5*(t p:ℝ)*(Fintype.card (Plan p k q (batch p)):ℝ) ≤ (Real.exp (-priceA p))⁻¹ := by
  rw [Real.exp_neg,inv_inv]
  refine le_trans ?_ (final_choice hp)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast select_size hp hi ha) (by positivity)

theorem choose_success {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [Nonempty R]
    {a : ℕ} {μ₀ : I → Prob V} {K F : Fac I V} {E T : Finset (Finset I)}
    {O : Finset I} {Y : I} {D : V → V → Prop} {c : Finset V → Bool} {B : (I → V) → Prop}
    (H : PromoInput p μ₀ K F E T) (hp : 1000 ≤ p)
    (hi : Fintype.card I ≤ t p) (ha : a ≤ t p)
    (hc : 5*(t p:ℝ)*(Fintype.card R:ℝ) ≤ (Real.exp (-priceA p))⁻¹)
    (hw : 1/(2*(t p:ℝ)) ≤ weighted (sample μ₀ Y a (batch p)) (density K F E T O Y a (batch p))
      (success p μ₀ K O Y D c B))
    (sel : R → I → Cloud I a (batch p)) (m : R → I → I)
    (S : Finset I) (win : R → (I → V) → Prop)
    (hsel : ∀ w, kind Y ∘ sel w = m w)
    (hinj : ∀ w, Set.InjOn (sel w) (S : Set I))
    (hpart : ∀ w, ∀ i ∈ S, sel w i ∈ field a (batch p) O)
    (hd : ∀ w, Depends S (fun x => if win w x then (1:ℝ) else 0))
    (hplan : ∀ z : Cloud I a (batch p) → V, success p μ₀ K O Y D c B z →
      ∃ w, win w (z ∘ sel w)) :
    ∃ w, Real.exp (-priceA p) ≤ weighted (Prob.pi (μ₀ ∘ m w)) (view (m w) S E T K F) (win w) := by
  obtain ⟨w,hc'⟩ := w_max (sample μ₀ Y a (batch p)) (density K F E T O Y a (batch p))
    (view_nn _ _ H.capK H.capF) (success p μ₀ K O Y D c B)
    (fun w z => win w (z ∘ sel w)) hplan
  have hdrop := drop_ready hp
  have ht : (0:ℝ) < t p := sc_pos p 3
  refine ⟨w,projection_threshold ht hdrop.pos (tiny_half hp) (last_loss p)
    (Real.exp_pos _) (Nat.cast_nonneg _) hc (hw.trans hc') ?_⟩
  have hMask : Mask (fun z => if win w z then (1:ℝ) else 0) := by
    intro z
    by_cases h : win w z <;> simp [h]
  have hpre : S.image (sel w) ⊆ field a (batch p) O := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact hpart w i hi
  have h1 := H.project hdrop (kind Y) _ (size_field hp hi ha O)
    (sel w) S (hinj w) hpre _ hMask (hd w)
  rw [hsel] at h1
  exact h1

theorem draw (G : Input V p k q) (Z : OptResult A)
    (hp : 10000 ≤ p) (hprod : ProductEstimate p)
    (hi : Fintype.card (Idx p k q) ≤ t p)
    (hν : ∀ i ∈ old (2^k) L, ν i = Z.ν i)
    (he : ∀ i ∈ old (2^k) L, first p k q ≠ i ∧ {first p k q,i} ∈ A.edges)
    (hd : 1/(t p:ℝ) < (ν (first p k q)).pairMass (live G Z L C r))
    (H : PromoInput p ν Z.K (Z.F (energy p k)) A.edges A.faces)
    (hf : (Prob.pi ν).avg (fun x => view id (insert (first p k q) (old (2^k) L))
      A.edges A.faces Z.K (Z.F (energy p k)) x * failure Z L x) ≤ tiny p) :
    ∃ rep : Label p q → Fin (2^k),
      Real.exp (-priceA p) ≤ weighted (Prob.pi (ν ∘ useRep L rep))
        (view (useRep L rep) (region k L) A.edges A.faces Z.K (Z.F (energy p k)))
        (wins G Z L r rep) := by
  have hp' : 1000 ≤ p := by omega
  have ha := fan_size r hi
  have h₀ : 1 ≤ batch p := Nat.one_le_pow _ _ (min_size hp')
  let _ : Nonempty (Fin (batch p)) := ⟨⟨0,h₀⟩⟩
  have hw := many_success H hp hprod hi ha he (live G Z L C r) hd G.c
    (ProfileGood p k Z L L (clearCost p k)) (fail_dep Z L) hf
  obtain ⟨w,hc⟩ := choose_success H hp' hi ha (plan_bound hp' hi ha) hw
    (selectCell L) (fun w => useRep L w.1) (region k L)
    (fun w => wins G Z L r w.1) (select_kind L) (select_inj L)
    (fun w _ hi => select_part L w (mem_image_of_mem (selectCell L w) hi))
    (fun w => wins_dep G Z L r w.1) (pick_success G Z hp' hν)
  exact ⟨w.1,hc⟩

omit [Nonempty V] in
theorem first_edge (haf : A.future = future (2^k) L) :
    ∀ i ∈ old (2^k) L, first p k q ≠ i ∧ {first p k q,i} ∈ A.edges := by
  intro i hi
  have hy : first p k q ∈ A.future := haf.symm ▸ fstY_mem _ _
  have hx : i ∈ A.old := by
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    rw [haf]
    exact fun he => (mem_sdiff.mp he).2 hi
  have h : first p k q ≠ i := fun he => (mem_sdiff.mp hx).2 (he ▸ hy)
  refine ⟨h,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,card_pair h⟩,?_⟩⟩
  apply one_scope A hy
  simp [hx]

theorem fixed_draw (G : Input V p k q) (Z : OptResult A)
    (hp : 10000 ≤ p) (hprod : ProductEstimate p)
    (hpost : Post p k Z) (haf : A.future = future (2^k) L) (ξ : Prob V)
    (hd : (sc p 3)⁻¹ < ξ.pairMass (live G Z L C r))
    (H : PromoInput p (Function.update Z.ν (first p k q) ξ)
      Z.K (Z.F (energy p k)) A.edges A.faces)
    (hf : (Prob.pi (Function.update Z.ν (first p k q) ξ)).avg (fun x =>
      view id (insert (first p k q) (old (2^k) L)) A.edges A.faces Z.K
        (Z.F (energy p k)) x * failure Z L x) ≤ tiny p) :
    ∃ rep : Label p q → Fin (2^k),
      Real.exp (-priceA p) ≤ weighted
        (Prob.pi ((Function.update Z.ν (first p k q) ξ) ∘ useRep L rep))
        (view (useRep L rep) (region k L) A.edges A.faces Z.K (Z.F (energy p k)))
        (wins G Z L r rep) := by
  refine draw G Z (C:=C) hp hprod (slot_size Z hpost) ?_ (first_edge haf) ?_ H hf
  · exact fun i hi => Function.update_of_ne (first_edge haf _ hi).1.symm _ _
  · rw [one_div,t_cast,Function.update_self]
    exact hd

end R3.Promotion

end

/-! Composition of the retained likelihoods in the two experiments. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Star
open Params

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {p : ℕ} {χ : ℝ} {hp : Large p}
variable {A : StarInput p χ I V} {B : PathBundle I V}
variable (s : First A hp B) (C : Live A B → PathBundle I V)

def outer (B : PathBundle I V) (O : Finset I) (z : B.Ω) : Fac I V :=
  fun e x => if e ∈ pairs O then B.edge z e x else 1

def combine (s : First A hp B) (C : Live A B → PathBundle I V) : PathBundle I V where
  Ω := Σ z : Live A B, (C z).Ω
  w w := pre A B w.1.val * (C w.1).w w.2
  pos w := mul_pos (s.pre_pos w.1) ((C w.1).pos w.2)
  Q w := (C w.1).Q w.2
  single w i v := B.single w.1.val i v * (C w.1).single w.2 i v
  edge w e x := outer B A.O w.1.val e x * (C w.1).edge w.2 e x

lemma initial_edges (A : StarInput p χ I V) : pairs A.O ⊆ A.old ∪ A.mix :=
  fun _ h => mem_union_left _ (A.base h)

lemma outer_prod (A : StarInput p χ I V) (B : PathBundle I V) (z : B.Ω) (x : I → V) :
    mulF (outer B A.O z) (A.old ∪ A.mix) x = mulF (B.edge z) (pairs A.O) x := by
  unfold mulF outer
  rw [← prod_filter]
  congr 1
  exact filter_mem_eq_inter.trans (inter_eq_right.mpr (initial_edges A))

lemma combine_lik (z : Live A B) (y : (C z).Ω) (x : I → V) :
    (combine s C).lik (A.old ∪ A.mix) ⟨z,y⟩ x =
      B.lik (pairs A.O) z.val x * (C z).lik (A.old ∪ A.mix) y x := by
  change ((∏ i, B.single z.val i (x i) * (C z).single y i (x i)) *
    ∏ e ∈ A.old ∪ A.mix, outer B A.O z.val e x * (C z).edge y e x) = _
  rw [prod_mul_distrib,prod_mul_distrib]
  have he := outer_prod A B z.val x
  unfold mulF at he
  rw [he]
  unfold PathBundle.lik mulF
  ring

variable (c : ∀ z, Second z (C z))
include c

lemma combine_single (w : (combine s C).Ω) (i : I) : Mask ((combine s C).single w i) := by
  rcases w with ⟨z,y⟩
  intro v
  obtain ⟨hx,hx'⟩ := s.out.masks.1 z.val i v
  obtain ⟨hy,hy'⟩ := (c z).out.masks.1 y i v
  exact ⟨mul_nonneg hx hy,(mul_le_of_le_one_left hy hx').trans hy'⟩

lemma combine_edge (w : (combine s C).Ω) :
    BoundedFac ((combine s C).edge w) (A.old ∪ A.mix) 0 := by
  rcases w with ⟨z,y⟩
  intro e he
  have hh : Depends e (outer B A.O z.val e) ∧ Mask (outer B A.O z.val e) := by
    unfold outer
    by_cases h : e ∈ pairs A.O
    · simpa only [h,ite_true] using And.intro (s.out.masks.2.1 z.val e h).1
        (s.out.masks.edge_mask z.val h)
    · simp only [h,ite_false]
      exact ⟨fun _ _ _ => rfl, fun _ => ⟨zero_le_one,le_rfl⟩⟩
  refine ⟨fun x x' h => congrArg₂ (· * ·) (hh.1 _ _ h)
    (((c z).out.masks.2.1 y _ he).1 _ _ h),?_⟩
  intro x
  rw [Real.exp_zero]
  obtain ⟨hx,hx'⟩ := hh.2 x
  obtain ⟨hy,hy'⟩ := (c z).out.masks.edge_mask y he x
  exact ⟨mul_nonneg hx hy,(mul_le_of_le_one_left hy hx').trans hy'⟩

lemma combine_masks : (combine s C).Masks (A.old ∪ A.mix) := by
  refine ⟨combine_single s C c, combine_edge s C c,?_⟩
  intro x
  change (∑ w : (Σ z : Live A B, (C z).Ω), (combine s C).lik (A.old ∪ A.mix) w x) ≤ 1
  rw [Fintype.sum_sigma]
  calc
    _ ≤ ∑ z : Live A B, B.lik (pairs A.O) z.val x := by
      refine sum_le_sum fun z _ => ?_
      simp only [combine_lik,← mul_sum]
      exact mul_le_of_le_one_right (s.out.masks.lik_mask z.val x).1
        ((c z).out.masks.2.2 x)
    _ ≤ ∑ z, B.lik (pairs A.O) z x := by
      have he := sum_subtype (F:=inferInstanceAs (Fintype (Live A B)))
        (p:=fun z => 1/2 ≤ kept A B z) (univ.filter fun z => 1/2 ≤ kept A B z)
        (by simp) (fun z => B.lik (pairs A.O) z x)
      refine he.ge.trans ?_
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun i _ _ => (s.out.masks.lik_mask i x).1)
    _ ≤ _ := s.out.masks.2.2 x

lemma combine_dom : (combine s C).Dom A.T (A.old ∪ A.mix) := by
  rintro ⟨z,y⟩ x
  rw [combine_lik]
  change pre A B z.val * (C z).w y * ((C z).Q y).w x ≤ _
  rw [mul_assoc, (c z).out.exactLaw, mul_left_comm, mul_comm (B.lik ..),mul_assoc]
  exact mul_le_mul_of_nonneg_left (s.keep_dom z x) ((c z).out.masks.lik_mask y x).1

lemma combine_lower [Nonempty V] (ht : Thin p) : 1 - 4*χ ≤ (combine s C).wsum := by
  have h0 : 0 ≤ 1-2*loss p := by linarith [hp.lsmall]
  change 1 - 4*χ ≤ ∑ w : (Σ z : Live A B, (C z).Ω), pre A B w.1.val * (C w.1).w w.2
  rw [Fintype.sum_sigma]
  calc
    _ ≤ (1-3*χ-4*loss p)*(1-2*loss p) := by
      nlinarith only [sm_loss A hp,loss_pos p, mul_nonneg (sm_pos A).le (loss_pos p).le,sq_nonneg (loss p)]
    _ ≤ (∑ z : Live A B, pre A B z.val) * (1-2*loss p) :=
      mul_le_mul_of_nonneg_right (s.live_lower ht) h0
    _ ≤ _ := by
      rw [sum_mul]
      exact sum_le_sum fun z _ => by
        dsimp only
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (c z).out.lower (s.pre_pos z).le

lemma output [Nonempty V] (ht : Thin p) : StarOutput A (combine s C) where
  masks := combine_masks s C c
  dom := combine_dom s C c
  lower := combine_lower s C c ht
  support w := (c w.1).good w.2
  prob w := (c w.1).weight s w.2
  marginal w := (c w.1).marginal s w.2
  cap w := (c w.1).cap hp w.2
  power w := (c w.1).out.power w.2
  ku w := (c w.1).ku hp w.2
  mixed w := (c w.1).mixed s w.2
  prior w := (c w.1).prior s w.2

omit c in
lemma finish [Nonempty V] (go : Engine I V) (hp : Large p) (ht : Thin p)
    (A : StarInput p χ I V) : ∃ B : PathBundle I V, StarOutput A B := by
  obtain ⟨B,s⟩ := first_exists A go hp
  choose C hc using second_exists go s
  exact ⟨combine s C,output s C hc ht⟩

end R3.Star

namespace R3

theorem finish_star_of_experiment
    (go : ∀ (I V : Type) [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V],
      Star.Engine I V) :
    ∀ᶠ p : ℕ in atTop, ∀ (I V : Type) [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
      (χ : ℝ) (S : StarInput p χ I V), ∃ B : PathBundle I V, StarOutput S B := by
  filter_upwards [Star.thin_eventually,eventually_ge_atTop 1000000000] with p ht hp
  intro I V _ _ _ _ χ S
  exact Star.finish (go I V) hp ht S

end R3

end
