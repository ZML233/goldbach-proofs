import Conjectures.Cuts.Refute7e056058e0767656293a7779.P005
import Conjectures.Cuts.Refute7e056058e0767656293a7779.P006

/-! Integrated error bounds for the finite box argument. These implement
the §3 marginal comparison in the manuscript submitted by Ryan Alweiss,
Hexagon 2612.02598v2, without selecting exceptional sets in the iteration. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Fitting
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]

structure Flat (Q : Prob (I → V)) (ρ : (I → V) → ℝ)
    (R : Finset (Finset I)) (θ η B : ℝ) : Prop where
  nn : ∀ x, 0 ≤ ρ x
  ok : ∀ S ∈ R, Supported Q S ρ
  cap : ∀ S ∈ R, ∀ x, 4 * slice S ρ x ≤ B * Q.within S x
  near : ∀ S ∈ R, ∀ T ∈ R, ∀ f g : (I → V) → ℝ,
    Depends S f → Depends T g → (∀ x, |f x| ≤ B) → (∀ x, |g x| ≤ 1) →
    |W ρ (fun x => f x * g x) -
       Q.avg (fun x => f x * CE Q (S ∩ T) g x)| ≤
      θ * Q.avg (fun x => |f x|) + η

structure Precision (R : Finset (Finset I)) (a r θ η B : ℝ) : Prop where
  ra : 1 ≤ r
  rb : (R.card : ℝ) ≤ r
  ap : 0 < a
  small : r*a ≤ 1
  positive : 0 ≤ θ
  upper : θ ≤ 1
  add : 0 ≤ η
  big : 1 ≤ B
  budget : (r+1)*θ + 2*(r*a)^2 ≤ a/(20*r)

variable {Q : Prob (I → V)} {ρ : (I → V) → ℝ} {O : Finset I}
  {E R : Finset (Finset I)} {v : Fac I V} {a r θ η B : ℝ}

lemma CE_L1 (Q : Prob (I → V)) (S : Finset I) (f : (I → V) → ℝ) :
    Q.avg (fun x => |CE Q S f x|) ≤ Q.avg (fun x => |f x|) := by
  calc
    _ ≤ Q.avg (CE Q S (fun x => |f x|)) := by
      apply Q.avg_mono
      intro x
      simp only [CE,dens,abs_div,abs_of_nonneg (within_nn Q S x)]
      apply div_le_div_of_nonneg_right _ (within_nn Q S x)
      refine (slice_abs S _ x).trans ?_
      exact cell_mono S (fun y => by rw [abs_mul,abs_of_nonneg (Q.nn y)]) _
    _ = _ := CE_avg _ _ _

lemma Flat.mass (h : Flat Q ρ R θ η B) (h0 : ∅ ∈ R)
    {S : Finset I} (hS : S ∈ R) {f : (I → V) → ℝ}
    (hf : Depends S f) (hfb : ∀ x, |f x| ≤ B) :
    |W ρ f - Q.avg f| ≤ θ * Q.avg (fun x => |f x|) + η := by
  simpa only [inter_empty,CE_empty,Q.avg_one,mul_one] using
    h.near S hS ∅ h0 f (fun _ => 1) hf (dep_const _ _) hfb (by simp)

omit [Fintype I] [DecidableEq I] [Fintype V] in
lemma Precision.pot (P : Precision R a r θ η B) (hv : InBox a v) (x : I → V) :
    |Fitting.pot R v x| ≤ r*a :=
  (pot_bd R hv x).trans (mul_le_mul_of_nonneg_right P.rb P.ap.le)

lemma Precision.lin (P : Precision R a r θ η B) (hv : InBox a v)
    (Q : Prob (I → V)) (S : Finset I) (x : I → V) :
    |linearField Q R v S x| ≤ r*a :=
  (lin_abs Q R P.ap.le (fun T _ => (hv T).2) S x).trans
    (mul_le_mul_of_nonneg_right P.rb P.ap.le)

omit [Fintype I] [DecidableEq I] in
lemma Precision.ale (P : Precision R a r θ η B) : a ≤ 1 :=
  (le_mul_of_one_le_left P.ap.le P.ra).trans P.small

omit [Fintype I] [DecidableEq I] in
lemma Precision.rp (P : Precision R a r θ η B) : 0 < r := lt_of_lt_of_le one_pos P.ra

omit [Fintype I] [DecidableEq I] in
lemma Precision.coeff (P : Precision R a r θ η B) : θ ≤ a/(20*r) := by
  exact le_trans (le_trans (le_mul_of_one_le_left P.positive (by linarith [P.ra] : 1 ≤ r+1))
    (le_add_of_nonneg_right (by positivity : 0 ≤ 2*(r*a)^2))) P.budget

lemma Flat.err_bd (h : Flat Q ρ R θ η B) (P : Precision R a r θ η B)
    (hv : InBox a v) {S : Finset I} (hS : S ∈ R) (x : I → V) :
    |err Q (update ρ R v) S x| ≤ B := by
  have hlo : 0 ≤ slice S (update ρ R v) x :=
    cell_nonneg _ (fun y => mul_nonneg (h.nn y) (Real.exp_pos _).le) _
  have he (y : I → V) : update ρ R v y ≤ ρ y*4 := by
    apply mul_le_mul_of_nonneg_left _ (h.nn y)
    exact (Real.exp_le_exp.mpr ((le_abs_self _).trans
      ((P.pot hv y).trans P.small))).trans (by linarith [Real.exp_one_lt_d9])
  have hu : slice S (update ρ R v) x ≤ B*Q.within S x := by
    calc
      _ ≤ slice S (fun y => ρ y*4) x := cell_mono _ he _
      _ = 4*slice S ρ x := by rw [cell_pull ρ (dep_const _ 4),mul_comm]
      _ ≤ _ := h.cap _ hS _
  unfold err dens
  rcases (within_nn Q S x).eq_or_lt with hz|hz
  · simpa [← hz] using P.big
  exact abs_le.mpr ⟨by linarith [div_nonneg hlo hz.le,P.big],
    by linarith [(div_le_iff₀ hz).mpr hu]⟩

lemma Flat.taylor (h : Flat Q ρ R θ η B) (P : Precision R a r θ η B)
    (hv : InBox a v) (h0 : ∅ ∈ R) {S : Finset I} (hS : S ∈ R)
    {u : (I → V) → ℝ} (hu : Depends S u) (hb : ∀ x, |u x| ≤ B) :
    |W ρ (fun x => u x * (Real.exp (pot R v x)-1-pot R v x))| ≤
      2*(r*a)^2 * Q.avg (fun x => |u x|) + η := by
  let g := fun x => |u x|
  have he (x : I → V) : |Real.exp (pot R v x)-1-pot R v x| ≤ (r*a)^2 := by
    refine (Real.abs_exp_sub_one_sub_id_le ((P.pot hv x).trans P.small)).trans ?_
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (P.pot hv x) 2
  have hg := h.mass h0 hS (dep_fun hu abs) (fun x => by simpa using hb x)
  simp only [abs_abs] at hg
  have hq : 0 ≤ Q.avg g := Q.avg_nonneg fun _ => abs_nonneg _
  have hw : W ρ g ≤ 2*Q.avg g + η := by
    change |W ρ g-Q.avg g| ≤ θ * Q.avg g + η at hg
    linarith [(abs_le.mp hg).2,mul_le_mul_of_nonneg_right P.upper hq]
  calc
    _ ≤ W ρ (fun x => g x * (r*a)^2) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
      intro x _
      rw [abs_mul,abs_of_nonneg (h.nn _),abs_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (he x) (abs_nonneg _)) (h.nn _)
    _ = W ρ g * (r*a)^2 := W_mul _ _ _
    _ ≤ (2*Q.avg g + η) * (r*a)^2 := mul_le_mul_of_nonneg_right hw (sq_nonneg _)
    _ ≤ _ := by
      have hb' : (r*a)^2 ≤ 1 := by
        simpa using pow_le_pow_left₀ (mul_nonneg P.rp.le P.ap.le) P.small 2
      change (2 * Q.avg g + η) * (r*a)^2 ≤ 2*(r*a)^2 * Q.avg g + η
      linarith [mul_le_mul_of_nonneg_left hb' P.add]

lemma Flat.mismatch (h : Flat Q ρ R θ η B) (P : Precision R a r θ η B)
    (hv : InBox a v) (h0 : ∅ ∈ R) {S : Finset I} (hS : S ∈ R)
    {u : (I → V) → ℝ} (hu : Depends S u) (hb : ∀ x, |u x| ≤ B) :
    |Q.avg (fun x => (err Q (update ρ R v) S x - linearField Q R v S x) * u x)| ≤
      a/(20*r) * Q.avg (fun x => |u x|) + (r+2)*η := by
  let K := Q.avg (fun x => |u x|)
  let rem := W ρ (fun x => u x * (Real.exp (pot R v x) - 1 - pot R v x))
  let d (T : Finset I) := W ρ (fun x => u x * v T x) -
    Q.avg (fun x => u x * CE Q (S ∩ T) (v T) x)
  have hk : 0 ≤ K := Q.avg_nonneg fun _ => abs_nonneg _
  have hr : |rem| ≤ 2*(r*a)^2*K + η := h.taylor P hv h0 hS hu hb
  have hu' : |W ρ u - Q.avg u| ≤ θ*K+η := h.mass h0 hS hu hb
  have hd : |∑ T ∈ R, d T| ≤ r * (θ*K+η) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _T ∈ R, (θ*K+η) := sum_le_sum fun T hT =>
        h.near S hS T hT u (v T) hu (hv T).1 hb (fun x => ((hv T).2 x).trans P.ale)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right P.rb (add_nonneg (mul_nonneg P.positive hk) P.add)
  have hs : Supported Q S (update ρ R v) :=
    (h.ok S hS).mul (fun x => Real.exp (pot R v x))
  have he : Q.avg (fun x => (err Q (update ρ R v) S x - linearField Q R v S x) * u x) =
      rem + (W ρ u - Q.avg u) + ∑ T ∈ R, d T := by
    simp only [sub_mul,Q.avg_sub,err_test hs hu]
    have hw : W (update ρ R v) u = rem + W ρ u + ∑ T ∈ R, W ρ (fun x => u x * v T x) := by
      unfold rem
      rw [← W_sum ρ R (fun T x => u x * v T x),← W_add,← W_add]
      unfold W update
      apply sum_congr rfl
      intro x _
      simp only [← mul_sum,pot]
      ring
    rw [hw]
    have hq : Q.avg (fun x => linearField Q R v S x * u x) =
        ∑ T ∈ R, Q.avg (fun x => u x * CE Q (S ∩ T) (v T) x) := by
      simp only [linearField,mul_comm _ (u _),mul_sum,Q.avg_sum]
    rw [hq]
    simp only [d,sum_sub_distrib]
    ring
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add hr hu')) hd).trans ?_)
  change 2 * (r*a)^2*K + η + (θ*K+η) + r*(θ*K+η) ≤ a/(20*r)*K+(r+2)*η
  linarith [mul_le_mul_of_nonneg_right P.budget hk]

lemma Flat.mismatch_any (h : Flat Q ρ R θ η B) (P : Precision R a r θ η B)
    (hv : InBox a v) (h0 : ∅ ∈ R) {S : Finset I} (hS : S ∈ R)
    {u : (I → V) → ℝ} (hb : ∀ x, |u x| ≤ B) :
    |Q.avg (fun x => (err Q (update ρ R v) S x - linearField Q R v S x) * u x)| ≤
      a/(20*r) * Q.avg (fun x => |u x|) + (r+2)*η := by
  have hm := h.mismatch P hv h0 hS (CE_dep Q S u)
    (CE_abs _ _ (zero_le_one.trans P.big) hb)
  have hd := dep_sub (err_dep Q (update ρ R v) S) (lin_dep Q R v S)
  have he := CE_test Q u hd
  simp_rw [mul_comm (CE _ _ u _),mul_comm (u _)] at he
  rw [← he]
  exact hm.trans (add_le_add_left (mul_le_mul_of_nonneg_left (CE_L1 Q S u)
    (div_nonneg P.ap.le (mul_nonneg (by norm_num) P.rp.le))) _)

lemma Flat.cov_lin (h : Flat Q ρ R θ η B) (P : Precision R a r θ η B)
    (h0 : ∅ ∈ R) {i j : I} (hij : i ≠ j)
    (hi : {i} ∈ R) (hj : {j} ∈ R) (he : {i,j} ∈ R)
    {u v : (I → V) → ℝ} (hu : Depends {i} u) (hv : Depends {j} v)
    (hub : ∀ x, |u x| ≤ B) (hvb : ∀ x, |v x| ≤ 1) :
    |cov Q u v| ≤ 2*(θ * Q.avg (fun x => |u x|) + η) := by
  have hp (x : I → V) : |u x*v x| ≤ |u x| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hvb _)
  have h1 := h.mass h0 he (dep_mul (dep_mono hu (by simp : ({i}:Finset I) ⊆ {i,j}))
    (dep_mono hv (by simp : ({j}:Finset I) ⊆ {i,j}))) (fun x => (hp x).trans (hub x))
  have h2 := h.near _ hi _ hj u v hu hv hub hvb
  rw [show ({i} : Finset I) ∩ {j} = ∅ by ext;simp;grind] at h2
  simp only [CE_empty,Q.avg_mul] at h2
  have h3 := mul_le_mul_of_nonneg_left (Q.avg_mono hp) P.positive
  unfold cov
  exact abs_le.mpr ⟨by linarith [abs_le.mp h1,abs_le.mp h2],
    by linarith [abs_le.mp h1,abs_le.mp h2]⟩

def loss (a r η M : ℝ) := a/(20*r)*M+(r+2)*η

omit [Fintype I] [DecidableEq I] in
lemma Precision.loss_ge (P : Precision R a r θ η B)
    {u M : ℝ} (hu : 0 ≤ u) (hm : u ≤ M) : θ*u + η ≤ loss a r η M := by
  refine add_le_add (mul_le_mul P.coeff hm hu (P.positive.trans P.coeff)) ?_
  exact le_mul_of_one_le_left P.add (by linarith [P.ra])

lemma Flat.mismatch_budget (h : Flat Q ρ R θ η B) (P : Precision R a r θ η B)
    (hv : InBox a v) (h0 : ∅ ∈ R) {S : Finset I} (hS : S ∈ R)
    {u : (I → V) → ℝ} (hb : ∀ x, |u x| ≤ B)
    (hu : Q.avg (fun x => |u x|) ≤ totalErr Q (update ρ R v) R) :
    |Q.avg (fun x => (err Q (update ρ R v) S x - linearField Q R v S x) * u x)| ≤
      loss a r η (totalErr Q (update ρ R v) R) :=
  (h.mismatch_any P hv h0 hS hb).trans (add_le_add_left
    (mul_le_mul_of_nonneg_left hu (P.positive.trans P.coeff)) _)

lemma Flat.cov_err (h : Flat Q ρ R θ η B) (P : Precision R a r θ η B)
    (hv : InBox a v) (h0 : ∅ ∈ R) {i j : I} (hij : i ≠ j)
    (hi : {i} ∈ R) (hj : {j} ∈ R) (he : {i,j} ∈ R) :
    cov Q (err Q (update ρ R v) {i}) (err Q (update ρ R v) {j}) ≤
      4 * loss a r η (totalErr Q (update ρ R v) R) := by
  let μ := update ρ R v
  let u := err Q μ {i}
  let vj := err Q μ {j}
  let f := linearField Q R v {j}
  have hb : ∀ x, |u x| ≤ B := h.err_bd P hv hi
  have hm : Q.avg (fun x => |u x|) ≤ totalErr Q μ R := totalErr_ge _ _ hi
  have h1 : |cov Q u f| ≤ 2 * loss a r η (totalErr Q μ R) :=
    (h.cov_lin P h0 hij hi hj he (err_dep _ _ _) (lin_dep Q R v _) hb
      (fun x => (P.lin hv Q _ x).trans P.small)).trans
        (mul_le_mul_of_nonneg_left (P.loss_ge
          (Q.avg_nonneg (fun _ => abs_nonneg _)) hm) (by norm_num))
  have h2 : |Q.avg (fun x => (vj x - f x)*u x)| ≤ loss a r η (totalErr Q μ R) :=
    h.mismatch_budget P hv h0 hj hb hm
  have h3 : |Q.avg (fun x => (vj x - f x)*Q.avg u)| ≤ loss a r η (totalErr Q μ R) :=
    h.mismatch_budget P hv h0 hj (u := fun _ => Q.avg u) (fun _ => avg_bd Q hb)
      (by rw [Q.avg_const];exact (abs_avg_le Q _).trans hm)
  rw [Q.avg_mul,Q.avg_sub] at h3
  simp only [mul_sub,Q.avg_sub,mul_comm _ (u _)] at h2
  change cov Q u vj ≤ 4 * loss a r η (totalErr Q μ R)
  unfold cov at h1 ⊢
  linarith [abs_le.mp h1,abs_le.mp h2,abs_le.mp h3]


omit [Fintype I] [DecidableEq I] in
lemma Precision.loss_nonneg (P : Precision R a r θ η B) {M : ℝ} (hm : 0 ≤ M) :
    0 ≤ loss a r η M := by
  have := P.rp
  have := P.ap
  have := P.add
  unfold loss
  positivity

private lemma absorb {a r η M n t D V : ℝ} (hr : 1 ≤ r)
    (ha : 0 < a) (he : 0 ≤ η)
    (hn : n ≤ r) (ht : t ≤ r) (hm : 0 ≤ M)
    (hbox : D ≤ -a*M)
    (hvar : -t*(2*(4*loss a r η M)) ≤ V)
    (hpert : V-n*loss a r η M ≤ D) :
    M ≤ 18*r*(r+2)*η/a := by
  have rp : 0 < r := by linarith
  have hn' : 0 ≤ loss a r η M := by unfold loss;positivity
  have step : a*M ≤ 9*r*loss a r η M := by
    linarith [mul_le_mul_of_nonneg_right hn hn',mul_le_mul_of_nonneg_right ht hn']
  have heq : 9*r*loss a r η M = 9/20*(a*M)+9*r*(r+2)*η := by
    unfold loss
    field_simp
  rw [heq] at step
  exact (le_div_iff₀ ha).mpr (by nlinarith)

lemma Flat.total_bound [Nonempty V] (G : Frame O E) (h : Flat Q ρ (roots O E) θ η B)
    (P : Precision (roots O E) a r θ η B)
    (hr : 1 + 2*(Fintype.card I:ℝ) + 4*(E.card:ℝ) ≤ r) :
    ∃ v : Fac I V, InBox a v ∧
      totalErr Q (update ρ (roots O E) v) (roots O E) ≤ 18*r*(r+2)*η/a := by
  obtain ⟨v,hv,hbal⟩ := box_balance Q G h.ok P.ap.le
  let R := roots O E
  let μ := update ρ R v
  let c := loss a r η (totalErr Q μ R)
  have hs (S : Finset I) (hS : S ∈ R) : Supported Q S μ :=
    (h.ok S hS).mul (fun x => Real.exp (pot R v x))
  have hc : 0 ≤ c := P.loss_nonneg (totalErr_nonneg _ _ _)
  have hp (i j : I) (hij : i ≠ j) (he : ({i,j} : Finset I) ∈ E) :
      cov Q (err Q μ {i}) (err Q μ {j}) ≤ 4*c :=
    h.cov_err P hv (rt_empty _ _) hij (rt_one _ _ _) (rt_one _ _ _) (rt_edge he)
  have hpert (S : Finset I) (hS : S ∈ R) :
      |Q.avg (fun x => err Q μ S x * linearField Q R v S x) - sqErr Q μ S| ≤ c := by
    have hh := h.mismatch_budget P hv (rt_empty _ _) hS (h.err_bd P hv hS)
      (totalErr_ge Q μ hS)
    change |Q.avg (fun x => (err Q μ S x-linearField Q R v S x)*err Q μ S x)| ≤ c at hh
    rw [abs_sub_comm]
    unfold sqErr
    rw [← Q.avg_sub]
    convert hh using 3
    funext x
    ring
  refine ⟨v,hv,?_⟩
  exact absorb P.ra P.ap P.add hr (by linarith) (totalErr_nonneg _ _ _)
    hbal (G.signed_variance hs hp) (G.mob_perturb hc hpert)

end R3.Fitting

end

/-! Normalization and regrouping of finite field corrections.
The fit used below follows the marginal objectives of §3 of
Hexagon 2612.02598v2, with the finite compact-box argument. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Fitting
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]

def Approx (Q A : Prob (I → V)) (ρ : (I → V) → ℝ)
    (T : Finset (Finset I)) (ε τ : ℝ) : Prop :=
  (∀ S ∈ T, tv A Q S ≤ τ) ∧
  ∃ (v : Fac I V) (b : Finset I → ℝ),
    (∀ S ∈ T, Depends S (v S) ∧ 0 ≤ b S ∧ ∀ x, |v S x| ≤ b S) ∧
    (∑ S ∈ T, b S) ≤ ε ∧
    ∀ x, A.w x = ρ x * Real.exp (∑ S ∈ T, v S x)

def normalized {α : Type} [Fintype α] (μ : α → ℝ)
    (hn : ∀ x, 0 ≤ μ x) (hp : 0 < ∑ x, μ x) : Prob α where
  w x := μ x / (∑ y, μ y)
  nn x := div_nonneg (hn _) hp.le
  total := by rw [← Finset.sum_div,div_self hp.ne']

variable {R T : Finset (Finset I)} {Q A : Prob (I → V)}
  {ρ μ : (I → V) → ℝ} {a r θ η B ε τ : ℝ}

lemma near_log {m t : ℝ} (ht : t ≤ 1/2) (hm : |m-1| ≤ t) :
    0 < m ∧ |Real.log m| ≤ 2*t := by
  have hp : 0 < m := by linarith [abs_le.mp hm]
  have ht0 := (abs_nonneg _).trans hm
  refine ⟨hp,abs_le.mpr ⟨?_,?_⟩⟩
  · have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv] at h
    have h' : m⁻¹ ≤ 1+2*t := (inv_le_iff_one_le_mul₀ hp).mpr (by
      nlinarith [(abs_le.mp hm).1])
    linarith
  · linarith [Real.log_le_sub_one_of_pos hp,(abs_le.mp hm).2]

lemma norm_cell (hn : ∀ x, 0 ≤ μ x) (hp : 0 < ∑ x, μ x) (S : Finset I) :
    ∑ z, |((normalized μ hn hp).res S).w z - cell S μ z| = |(∑ x, μ x)-1| := by
  rw [← cell_prob]
  let m := ∑ x, μ x
  have he (z : ↥S → V) :
      |cell S (normalized μ hn hp).w z - cell S μ z| = cell S μ z * |1/m-1| := by
    have h : cell S (normalized μ hn hp).w z = cell S μ z / m := by
      simp only [cell,normalized,Finset.sum_div,ite_div,zero_div,m]
    rw [h,show cell S μ z/m - cell S μ z = cell S μ z * (1/m-1) by ring,
      abs_mul,abs_of_nonneg (cell_nonneg _ hn _)]
  simp only [he,← sum_mul,cell_sum]
  change m * |1/m-1| = |m-1|
  have hm : 0 < m := hp
  calc
    _ = |m * (1/m-1)| := by rw [abs_mul,abs_of_pos hm]
    _ = |1-m| := by rw [mul_sub,mul_one_div_cancel hm.ne',mul_one]
    _ = _ := abs_sub_comm _ _

lemma norm_tv (hn : ∀ x, 0 ≤ μ x) (hp : 0 < ∑ x, μ x)
    {S : Finset I} (hs : Supported Q S μ) (hS : S ∈ R) (h0 : ∅ ∈ R) :
    tv (normalized μ hn hp) Q S ≤ 2*totalErr Q μ R := by
  have hm : |(∑ x, μ x)-1| ≤ totalErr Q μ R := by
    simpa only [err_empty,Q.avg_const] using totalErr_ge Q μ h0
  have hl : (∑ z, |cell S μ z - (Q.res S).w z|) ≤ totalErr Q μ R := by
    rw [← abs_dens_err hs]
    exact totalErr_ge _ _ hS
  have h := norm_cell hn hp S
  rw [two_mul]
  refine le_trans ?_ (add_le_add (h.trans_le hm) hl)
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => abs_sub_le _ _ _

lemma Approx.regroup (h : Approx Q A ρ R ε τ) (ht : T ⊆ R)
    (hcover : ∀ S ∈ R, ∃ U ∈ T, S ⊆ U) : Approx Q A ρ T ε τ := by
  obtain ⟨htv,v,b,hv,hb,ha⟩ := h
  have hfun : ∀ S : Finset I, ∃ U, S ∈ R → U ∈ T ∧ S ⊆ U := by
    intro S
    by_cases hs : S ∈ R
    · obtain ⟨U,hu⟩ := hcover S hs
      exact ⟨U,fun _ => hu⟩
    exact ⟨∅,fun he => (hs he).elim⟩
  choose f hf using hfun
  have hmap (S : Finset I) (hS : S ∈ R) : f S ∈ T := (hf S hS).1
  let grp (U : Finset I) := R.filter fun S => f S = U
  refine ⟨fun S hS => htv S (ht hS),fun U x => ∑ S ∈ grp U, v S x,
    fun U => ∑ S ∈ grp U, b S,?_,?_,?_⟩
  · intro U _
    refine ⟨?_,sum_nonneg fun _ h => (hv _ (mem_filter.mp h).1).2.1,?_⟩
    · intro x y he
      apply sum_congr rfl
      intro S hS
      obtain ⟨hr,hu⟩ := mem_filter.mp hS
      have hsu : S ⊆ U := hu ▸ (hf S hr).2
      exact (hv S hr).1 x y fun i hi => he _ (hsu hi)
    · intro x
      exact (abs_sum_le_sum_abs _ _).trans
        (sum_le_sum fun _ hs => (hv _ (mem_filter.mp hs).1).2.2 x)
  · exact (sum_fiberwise_of_maps_to hmap b).trans_le hb
  · intro x
    exact (ha x).trans (congrArg (fun u => ρ x * Real.exp u)
      (sum_fiberwise_of_maps_to hmap (fun S => v S x)).symm)

lemma fit_full_scopes [Nonempty I] (O : Finset I) (E : Finset (Finset I)) :
    ∀ S ∈ roots O E, ∃ U ∈ scopes O E, S ⊆ U := by
  have hOne (i : I) : ∃ U ∈ scopes O E, ({i} : Finset I) ⊆ U := by
    by_cases hi : i ∈ O
    · have ho : O ≠ ∅ := nonempty_iff_ne_empty.mp ⟨i,hi⟩
      exact ⟨O,by simp [scopes,ho],singleton_subset_iff.mpr hi⟩
    · exact ⟨{i}, mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨i,by simp [hi],rfl⟩)),Subset.rfl⟩
  have he : (scopes O E).Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty I›
    obtain ⟨U,hU,_⟩ := hOne i
    exact ⟨U,hU⟩
  intro S hS
  rcases rt_cases hS with h|h|⟨i,h⟩|h
  · obtain ⟨U,hU⟩ := he
    exact ⟨U,hU,h.symm ▸ empty_subset _⟩
  · by_cases ho : O = ∅
    · obtain ⟨U,hU⟩ := he
      exact ⟨U,hU,by rw [h,ho];exact empty_subset _⟩
    exact ⟨O,by simp [scopes,ho],h.le⟩
  · rw [h]
    exact hOne i
  · exact ⟨S,mem_union_left _ (mem_union_left _ h),Subset.rfl⟩

lemma fit_extra_scopes (O : Finset I) (E : Finset (Finset I)) :
    ∀ S ∈ roots O E, ∃ U ∈ insert O (scopes O E), S ⊆ U := by
  intro S hS
  rcases rt_cases hS with h|h|⟨i,h⟩|h
  · exact ⟨O,mem_insert_self ..,by rw [h]; exact empty_subset _⟩
  · exact ⟨O,mem_insert_self ..,h.le⟩
  · by_cases hi : i ∈ O
    · exact ⟨O,mem_insert_self ..,by rw [h];exact singleton_subset_iff.mpr hi⟩
    · rw [h]
      exact ⟨{i},mem_insert_of_mem (mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨i,by simp [hi],rfl⟩))),Subset.rfl⟩
  · exact ⟨S,mem_insert_of_mem (mem_union_left _ (mem_union_left _ h)),Subset.rfl⟩

lemma Approx.to_fitted [Nonempty I] {O : Finset I} {E : Finset (Finset I)}
    (h : Approx Q A (graph Q O E) (roots O E) ε τ) :
    Fitted Q A O E ε τ :=
  h.regroup (fun _ h => rt_scope h) (fit_full_scopes O E)

lemma Approx.at_extra {O : Finset I} {E : Finset (Finset I)}
    (h : Approx Q A (graph Q O E) (roots O E) ε τ) :
    Approx Q A (graph Q O E) (insert O (scopes O E)) ε τ := by
  refine h.regroup ?_ (fit_extra_scopes O E)
  intro S hS
  rcases mem_insert.mp hS with hs | hs
  · exact hs.symm ▸ rt_old O E
  exact rt_scope hs

lemma normalize_fit {v : Fac I V} {e : ℝ}
    (h0 : ∅ ∈ R) (hs : ∀ S ∈ R, Supported Q S ρ) (hn : ∀ x, 0 ≤ ρ x)
    (hv : InBox a v) (ha : 0 ≤ a)
    (h : totalErr Q (update ρ R v) R ≤ e)
    (he : e ≤ 1/2) (hc : R.card*a+2*e ≤ ε) (ht : 2*e ≤ τ) :
    ∃ A, Approx Q A ρ R ε τ := by
  let μ := update ρ R v
  let m := ∑ x, μ x
  have hn' (x : I → V) : 0 ≤ μ x := mul_nonneg (hn _) (Real.exp_pos _).le
  have hm : |m-1| ≤ e := by
    have hu := (totalErr_ge Q μ h0).trans h
    simpa only [err_empty,Prob.avg_const] using hu
  obtain ⟨hp,hl⟩ := near_log he hm
  let corr (S : Finset I) := if S = ∅ then Real.log m else 0
  let cost (S : Finset I) := if S = ∅ then |Real.log m| else 0
  have hc' : ∑ S ∈ R, corr S = Real.log m := by simp [corr,h0]
  have ht' : ∑ S ∈ R, cost S = |Real.log m| := by simp [cost,h0]
  refine ⟨normalized μ hn' hp,?_,fun S x => v S x - corr S,fun S => a + cost S,?_,?_,?_⟩
  · intro S hS
    have hμ : Supported Q S μ := (hs S hS).mul (fun x => Real.exp (pot R v x))
    exact (norm_tv hn' hp hμ hS h0).trans
      ((mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans ht)
  · intro S _
    have hab : |corr S| = cost S := by unfold corr cost;split <;> simp
    refine ⟨dep_sub (hv S).1 (dep_const S (corr S)),add_nonneg ha
      (hab ▸ abs_nonneg (corr S)),fun x => ?_⟩
    exact (abs_sub _ _).trans (add_le_add ((hv S).2 x) hab.le)
  · rw [sum_add_distrib,ht',sum_const,nsmul_eq_mul]
    exact (add_le_add le_rfl hl).trans hc
  · intro x
    change ρ x * Real.exp (pot R v x) / m = _
    rw [sum_sub_distrib,hc',Real.exp_sub,Real.exp_log hp,mul_div_assoc]
    rfl

lemma Flat.normalize [Nonempty V] {O : Finset I} {E : Finset (Finset I)}
    (G : Frame O E) (h : Flat Q ρ (roots O E) θ η B)
    (P : Precision (roots O E) a r θ η B)
    (hr : 1 + 2*(Fintype.card I:ℝ) + 4*(E.card:ℝ) ≤ r)
    (he : 18*r*(r+2)*η/a ≤ 1/2)
    (hc : r*a+2*(18*r*(r+2)*η/a) ≤ ε)
    (ht : 2*(18*r*(r+2)*η/a) ≤ τ) :
    ∃ A, Approx Q A ρ (roots O E) ε τ := by
  obtain ⟨v,hv,hv'⟩ := h.total_bound G P hr
  exact normalize_fit (rt_empty _ _) h.ok h.nn hv P.ap.le hv' he
    ((add_le_add (mul_le_mul_of_nonneg_right P.rb P.ap.le) le_rfl).trans hc) ht

end R3.Fitting

end

/-! First variations by removing a small amount of mass from a single atom.
This works with the absolute-deviation penalty, including its corner points. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.OptResult
open Opt

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : OptProblem I V} (Z : OptResult A)

def grad (x : I → V) : ℝ :=
  Real.log (Z.Q.w x / A.prior.w x) -
    (1-A.β) * (A.logH Z.H x - (1-A.η) * Real.log (A.norm Z.H)) -
    (∑ i, (A.β-A.α i) * Real.log ((Z.Q.marg i).w (x i)/(A.π i).w (x i))) -
    A.charge Z.M x

def asTrial (P : Prob (I → V)) (h : P.ac Z.Q) : OptTrial A where
  Q := P
  M := Z.M
  ac := ac_trans h Z.ac
  hard x hx := Z.hard x (Prob.ac_pos h hx)
  price := Z.price
  pos x hx := Z.pos x (Prob.ac_pos h hx)

theorem admiss_below {P : Prob (I → V)} (h : P.ac Z.Q) :
    A.admissible P Z.H :=
  ⟨Z.adm.1,Z.adm.2.1,fun x hx => Z.adm.2.2 x (Prob.ac_pos h hx)⟩

theorem avg_grad (P : Prob (I → V)) :
    P.avg Z.grad =
      P.avg (fun x => Real.log (Z.Q.w x / A.prior.w x)) -
      (1-A.β) * A.score P Z.H -
      (∑ i, (A.β-A.α i) * P.avg
        (fun x => Real.log ((Z.Q.marg i).w (x i)/(A.π i).w (x i)))) -
      P.avg (A.charge Z.M) := by
  unfold grad OptProblem.score
  simp only [Prob.avg_sub,Prob.avg_const_mul,Prob.avg_const,Prob.avg_sum]

theorem mean_grad : Z.Q.avg Z.grad = Z.E := by
  rw [avg_grad,E,OptProblem.energy,OptProblem.valueAt,Z.best]
  have he (i : I) : KL (Z.Q.marg i) (A.π i) = Z.Q.avg
      (fun x => Real.log ((Z.Q.marg i).w (x i)/(A.π i).w (x i))) := by
    rw [KL,Prob.marg,Prob.avg_map]
  simp only [he,OptProblem.D₀]
  rfl

theorem remainder {P : Prob (I → V)} (h : P.ac Z.Q) :
    A.valueAt P Z.M (A.score P Z.H) =
      P.avg Z.grad + KL P Z.Q - ∑ i, (A.β-A.α i) * KL (P.marg i) (Z.Q.marg i) := by
  rw [avg_grad,OptProblem.valueAt,OptProblem.D₀,entropy_change h Z.ac]
  simp_rw [entropy_marg_change h (π:=A.π) Z.ac]
  rw [sum_congr rfl (fun i (_ : i ∈ (univ : Finset I)) => mul_add (A.β - A.α i) _ _)]
  rw [sum_add_distrib]
  ring

theorem value_upper {P : Prob (I → V)} (h : P.ac Z.Q) :
    A.valueAt P Z.M (A.score P Z.H) ≤ P.avg Z.grad + KL P Z.Q := by
  rw [Z.remainder h]
  exact sub_le_self _ (sum_nonneg fun i _ => mul_nonneg
    (by linarith [Z.good.beta.1,(Z.good.small i).2]) (KL_nonneg (Prob.ac_map h _)))

theorem var_le {P : Prob (I → V)} (h : P.ac Z.Q) {H : Fac I V} (hh : A.admissible P H) :
    Z.E + A.penalty Z.Q ≤ A.valueAt P Z.M (A.score P H) + A.penalty P :=
  (Z.optimal (Z.asTrial P h)).trans
    (add_le_add_left (A.energy_le Z.good (ac_trans h Z.ac) hh Z.M) _)

include Z in
theorem penalty_lt (Q : Prob (I → V)) :
    A.penalty Q ≤ 2 * (A.t:ℝ)^2 * A.ω := by
  calc
    _ ≤ A.ω * ∑ _e ∈ A.targets, (2:ℝ) := mul_le_mul_of_nonneg_left
      (sum_le_sum (fun e _ => tv_le Q (A.T e) e)) Z.good.omega
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul, mul_comm A.ω, mul_comm _ (2:ℝ)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (targets_le A Z.good) (by norm_num)) Z.good.omega

theorem penalty_change {x : I → V} {s : ℝ} (hs : 0 ≤ s) (ha : s ≤ Z.Q.w x) :
    A.penalty (decAtom Z.Q x s hs ha) ≤ A.penalty Z.Q + s * (2 * (A.t:ℝ)^2 * A.ω) := by
  have hc := targets_le A Z.good
  calc
    _ ≤ A.ω * ∑ e ∈ A.targets, (tv Z.Q (A.T e) e + 2*s) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun e _ => tv_dec hs ha (A.T e) e) Z.good.omega
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_add,OptProblem.penalty]
      exact add_le_add (le_refl _)
        ((mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hc (by positivity)) Z.good.omega).trans_eq (by ring))

private lemma grad_upper_real {a q E l D : ℝ} (hq : 0 < q)
    (h : ∀ s, 0 < s → s ≤ q →
      E + D ≤ ((1+s)*E-s*a) + s^2/q + (D+s*l)) :
    a ≤ E+l := by
  by_contra! ht
  let b := min 1 ((a-E-l)/2)
  have hb : 0 < b := lt_min zero_lt_one (by linarith)
  have hu : b ≤ 1 := min_le_left _ _
  have hv : b ≤ (a-E-l)/2 := min_le_right _ _
  have he := h (b*q) (mul_pos hb hq) (mul_le_of_le_one_left hq.le hu)
  rw [show (b*q)^2/q = (b*q)*b by field_simp] at he
  linarith only [he,mul_lt_mul_of_pos_left (show b < a-E-l by linarith) (mul_pos hb hq)]

theorem grad_upper (x : I → V) (hx : 0 < Z.Q.w x) :
    Z.grad x ≤ Z.E + 2 * (A.t:ℝ)^2 * A.ω := by
  refine grad_upper_real (D := A.penalty Z.Q) hx ?_
  intro s hs ha
  have hp := decAtom_ac hs.le ha
  have h₁ := Z.var_le hp (Z.admiss_below hp)
  have h₂ := Z.value_upper hp
  rw [decAtom_avg,Z.mean_grad] at h₂
  exact h₁.trans (add_le_add
    (h₂.trans (add_le_add_right (decAtom_kl hs.le ha hx) _)) (Z.penalty_change hs.le ha))

theorem ac_W : Z.Q.ac Z.W := by
  apply ac_iff.mpr
  intro x hx
  exact div_pos (mul_pos (Prob.ac_pos Z.ac hx) (prod_pos (Z.adm.2.2 x hx))) Z.adm.2.1

theorem mass_pos_avg {P : Prob (I → V)} (h : P.ac Z.Q) (f : (I → V) → ℝ)
    (hn : ∀ x, 0 ≤ f x) (hp : ∀ x, 0 < P.w x → 0 < f x) :
    0 < Z.W.avg f := by
  obtain ⟨x,hx⟩ := P.pos_some
  exact sum_pos' (fun i _ => mul_nonneg (Z.W.nn i) (hn _))
    ⟨x,mem_univ x,mul_pos (Prob.ac_pos Z.ac_W (Prob.ac_pos h hx)) (hp x hx)⟩

theorem field_comparison {P : Prob (I → V)} (h : P.ac Z.Q)
    {B : Fac I V} (hf : A.field B)
    (hp : ∀ x, 0 < P.w x → ∀ S ∈ A.scopes, 0 < B S x) :
    ∃ H, A.admissible P H ∧
      A.score P H = A.score P Z.H + P.avg (A.logH B) -
        (1-A.η)*Real.log (Z.W.avg (mulF B A.scopes)) := by
  let G := fun S x => Z.H S x * B S x
  have hZ : 0 < Z.W.avg (mulF B A.scopes) :=
    Z.mass_pos_avg h _ (fun x => (OptProblem.weight_mask hf x).1)
      (fun x hx => prod_pos (hp x hx))
  have he : A.norm G = A.norm Z.H * Z.W.avg (mulF B A.scopes) := by
    unfold OptProblem.norm Prob.avg
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    change _ = A.norm Z.H * ((A.prior.w x * mulF Z.H A.scopes x / A.norm Z.H) *
      mulF B A.scopes x)
    rw [← mul_assoc,mul_div_cancel₀ _ Z.adm.2.1.ne',mul_assoc]
    exact congrArg (A.prior.w x * ·) prod_mul_distrib
  have hl : P.avg (A.logH G) = P.avg (A.logH Z.H) + P.avg (A.logH B) := by
    rw [← P.avg_add]
    refine avg_eq fun x hx => ?_
    simp only [OptProblem.logH, ← sum_add_distrib]
    exact sum_congr rfl fun i hi => Real.log_mul
      (Z.adm.2.2 x (Prob.ac_pos h hx) i hi).ne' (hp x hx i hi).ne'
  refine ⟨G,⟨?_, by rw [he]; exact mul_pos Z.adm.2.1 hZ, ?_⟩,?_⟩
  · intro S hS
    obtain ⟨hm,hm'⟩ := Z.adm.1 S hS
    obtain ⟨hn,hn'⟩ := hf S hS
    refine ⟨fun x y hxy => congrArg₂ (· * ·) (hm x y hxy) (hn x y hxy),fun x => ?_⟩
    exact ⟨mul_nonneg (hm' x).1 (hn' x).1,
      (mul_le_of_le_one_right (hm' x).1 (hn' x).2).trans (hm' x).2⟩
  · exact fun x hx i hi => mul_pos (Z.adm.2.2 _ (Prob.ac_pos h hx) i hi) (hp x hx i hi)
  · rw [OptProblem.score,OptProblem.score,hl,he,Real.log_mul Z.adm.2.1.ne' hZ.ne']
    ring

theorem mask_compare {P : Prob (I → V)} (h : P.ac Z.Q)
    {B : Fac I V} (hf : A.field B)
    (hp : ∀ x, 0 < P.w x → ∀ S ∈ A.scopes, B S x = 1) :
    (1-A.β)*(1-A.η)*(-Real.log (Z.W.avg (mulF B A.scopes))) +
      (∑ i, (A.β-A.α i)*KL (P.marg i) (Z.Q.marg i)) ≤ KL P Z.Q + A.u₀ := by
  obtain ⟨H,hH,he⟩ := Z.field_comparison h hf fun x hx i hi => by rw [hp x hx i hi]; norm_num
  have hz : P.avg (A.logH B) = 0 := by
    rw [← P.avg_zero]
    exact avg_eq fun x hx => sum_eq_zero fun i hi => by rw [hp x hx i hi,Real.log_one]
  have hcmp := Z.var_le h hH
  rw [he,hz] at hcmp
  have hv := Z.remainder h
  have hu : P.avg Z.grad ≤ Z.E + 2*(A.t:ℝ)^2*A.ω :=
    (P.avg_mono_w (g := fun _ => Z.E + 2*(A.t:ℝ)^2*A.ω)
      fun x hx => Z.grad_upper x (Prob.ac_pos h hx)).trans_eq (P.avg_const _)
  have hw : 0 ≤ A.penalty Z.Q :=
    mul_nonneg Z.good.omega (sum_nonneg fun _ _ => tv_ge _ _ _)
  unfold OptProblem.valueAt at hcmp hv
  unfold OptProblem.u₀
  linarith only [hcmp,hv,hu,hw,Z.penalty_lt P,mul_nonneg (sq_nonneg (A.t:ℝ)) Z.good.omega]

end R3.OptResult

end

/-! Thinning and one-sided entropy comparison on the actual scopes.
Adapted from §3 of Hexagon 2612.02598v2. We use the mass of the missing
marginal against each reference probability instead of integrating tails. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Fitting
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]

def gate (Q A : Prob (I → V)) (S : Finset I) (x : I → V) :=
  min 1 (Q.within S x / A.within S x)

def cut (Q A : Prob (I → V)) (T : Finset (Finset I)) (x : I → V) :=
  A.w x * ∏ S ∈ T, gate Q A S x

def dropMass (B : (I → V) → ℝ) := 1 - ∑ x, B x

def SubMarg (Q : Prob (I → V)) (B : (I → V) → ℝ) (S : Finset I) :=
  ∀ x, slice S B x ≤ Q.within S x

variable {Q A : Prob (I → V)} {T : Finset (Finset I)} {S : Finset I}

lemma gate_mask (Q A : Prob (I → V)) (S : Finset I) : Mask (gate Q A S) :=
  fun _ => ⟨le_min zero_le_one (div_nonneg (within_nn _ _ _) (within_nn _ _ _)),
    min_le_left ..⟩

lemma gate_dep (Q A : Prob (I → V)) (S : Finset I) : Depends S (gate Q A S) := by
  intro x y he
  rw [gate,within_dep Q S x y he,within_dep A S x y he]
  rfl

lemma cut_nn (Q A : Prob (I → V)) (T : Finset (Finset I)) (x : I → V) :
    0 ≤ cut Q A T x := mul_nonneg (A.nn x) (prod_nonneg fun _ _ => (gate_mask _ _ _ _).1)

lemma cut_le (Q A : Prob (I → V)) (T : Finset (Finset I)) (x : I → V) :
    cut Q A T x ≤ A.w x :=
  mul_le_of_le_one_right (A.nn x) (prod_le_one₀ (fun _ _ => (gate_mask _ _ _ _).1)
    (fun _ _ => (gate_mask _ _ _ _).2))

lemma cut_marg (Q A : Prob (I → V)) (hS : S ∈ T) : SubMarg Q (cut Q A T) S := by
  have h (x : I → V) : cut Q A T x ≤ A.w x * gate Q A S x := by
    apply mul_le_mul_of_nonneg_left _ (A.nn _)
    rw [← mul_prod_erase _ _ hS]
    exact mul_le_of_le_one_right (gate_mask Q A S x).1
      (prod_le_one₀ (fun _ _ => (gate_mask _ _ _ _).1) (fun _ _ => (gate_mask _ _ _ _).2))
  intro x
  calc
    _ ≤ slice S (fun y => A.w y * gate Q A S y) x := cell_mono _ h _
    _ = A.within S x * gate Q A S x := by rw [cell_pull _ (gate_dep _ _ _),slice_prob]
    _ ≤ _ := by
      rcases (within_nn A S x).eq_or_lt with hz|hz
      · rw [← hz,zero_mul]
        exact within_nn _ _ _
      apply (mul_le_mul_of_nonneg_left (min_le_right 1 (Q.within S x / A.within S x))
        hz.le).trans
      exact le_of_eq (by field_simp)

lemma drop_nn (Q A : Prob (I → V)) (T : Finset (Finset I)) :
    0 ≤ dropMass (cut Q A T) := by
  exact sub_nonneg.mpr ((sum_le_sum (fun _ _ => cut_le _ _ _ _)).trans_eq A.total)

private lemma prod_loss {α : Type} (s : Finset α) (g : α → ℝ)
    (h : ∀ i, 0 ≤ g i ∧ g i ≤ 1) :
    1 - ∏ i ∈ s, g i ≤ ∑ i ∈ s, (1-g i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    have hprod := prod_le_one₀ (s := s) (f := g) (fun j _ => (h j).1) (fun j _ => (h j).2)
    nlinarith [mul_nonneg (sub_nonneg.mpr (h i).2) (sub_nonneg.mpr hprod)]

lemma drop_bound (hc : Q.ac A) (T : Finset (Finset I)) :
    dropMass (cut Q A T) ≤ ∑ S ∈ T, tv A Q S := by
  have he : dropMass (cut Q A T) =
      A.avg (fun x => 1 - ∏ S ∈ T, gate Q A S x) := by
    rw [Prob.avg_sub,Prob.avg_one]
    rfl
  rw [he]
  calc
    _ ≤ A.avg (fun x => ∑ S ∈ T, (1 - gate Q A S x)) :=
      A.avg_mono fun _ => prod_loss T _ fun S => gate_mask _ _ _ _
    _ = ∑ S ∈ T, A.avg (fun x => 1 - gate Q A S x) := A.avg_sum _ _
    _ ≤ _ := by
      apply sum_le_sum
      intro S _
      have hsup : Supported A S Q.w := by
        intro x hx
        exact A.within_pos _ (Prob.ac_pos hc ((Q.nn _).lt_of_ne (Ne.symm hx)))
      calc
        _ ≤ A.avg (fun x => |dens A S Q.w x - 1|) := by
          apply A.avg_mono
          intro x
          rw [dens,slice_prob,gate]
          generalize Q.within S x / A.within S x = z
          by_cases h : 1 ≤ z
          · rw [min_eq_left h,sub_self];exact abs_nonneg _
          rw [min_eq_right (le_of_not_ge h)]
          linarith [neg_le_abs (z-1)]
        _ = tv A Q S := by
          rw [abs_dens_err hsup,cell_prob]
          exact sum_congr rfl fun _ _ => abs_sub_comm _ _

lemma SubMarg.cell_le [Nonempty V] {B : (I → V) → ℝ}
    (h : SubMarg Q B S) (z : ↥S → V) :
    cell S B z ≤ (Q.res S).w z := by
  have hh := h (pick S z)
  rw [Prob.within_res] at hh
  change cell S B (proj S (pick S z)) ≤ (Q.res S).w (proj S (pick S z)) at hh
  rwa [proj_pick] at hh

lemma cell_eval [Nonempty V] (μ : (I → V) → ℝ) {f : (I → V) → ℝ}
    (hf : Depends S f) : W μ f = W (cell S μ) (fun z => f (pick S z)) := by
  rw [← cell_prod]
  exact W_congr fun x _ => dep_proj hf (proj_pick S (proj S x)).symm

lemma sub_loss [Nonempty V] {B : (I → V) → ℝ} (h : SubMarg Q B S)
    {f : (I → V) → ℝ} (hf : Depends S f) {a : ℝ} (ha : ∀ x, f x ≤ a) :
    Q.avg f - W B f ≤ dropMass B * a := by
  change W Q.w f - W B f ≤ _
  rw [cell_eval _ hf,cell_eval _ hf]
  calc
    _ = ∑ z, (cell S Q.w z - cell S B z) * f (pick S z) := by
      simp only [W,sub_mul,sum_sub_distrib]
    _ ≤ ∑ z, (cell S Q.w z - cell S B z) * a := by
      apply sum_le_sum
      intro z _
      rw [cell_prob]
      exact mul_le_mul_of_nonneg_left (ha _) (sub_nonneg.mpr (h.cell_le _))
    _ = _ := by rw [← sum_mul,sum_sub_distrib,cell_sum,cell_sum,Q.total];rfl

lemma sub_signed [Nonempty V] {B : (I → V) → ℝ} (h : SubMarg Q B S)
    {f : (I → V) → ℝ} (hf : Depends S f) {a : ℝ} (ha : ∀ x, |f x| ≤ a) :
    W B f - Q.avg f ≤ dropMass B * a := by
  have hx := sub_loss h (dep_fun hf (fun t => -t)) (fun x => (neg_le_abs _).trans (ha x))
  simpa only [W,Prob.avg,mul_neg,sum_neg_distrib,neg_sub_neg] using hx

lemma sub_nonneg_fn [Nonempty V] {B : (I → V) → ℝ} (h : SubMarg Q B S)
    (hn : ∀ x, 0 ≤ B x) {f : (I → V) → ℝ} (hf : Depends S f)
    (hp : ∀ x, 0 < Q.w x → 0 < f x) {x : I → V} (hx : 0 < B x) : 0 < f x := by
  have hh : 0 < Q.within S x :=
    (show B x ≤ slice S B x from by
      unfold slice cell
      simpa only [ite_true] using single_le_sum
        (f := fun y => if proj S y = proj S x then B y else 0)
        (fun y _ => by split;exact hn _;exact le_rfl) (mem_univ x)).trans_lt' hx |>.trans_le (h x)
  rw [Prob.within_res] at hh
  by_contra hf'
  have hz : (Q.res S).w (proj S x) = 0 := by
    rw [Prob.res,Prob.map_w,Prob.mass_eq_sum]
    apply sum_eq_zero
    intro y hy
    have he := dep_proj hf (show proj S y = proj S x from (mem_filter.mp hy).2)
    exact (Q.nn y).eq_or_lt.resolve_right (fun h => hf' (he ▸ hp y h)) |>.symm
  exact hh.ne' hz

private lemma atom_log {x y d r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hr : 0 < r) (hd : 0 ≤ d) (hd' : d ≤ 2*x) :
    -d * Real.log (x/y) ≤ d/r + 2*r*y := by
  rcases hx.eq_or_lt with hx|hx
  · have : d = 0 := by linarith
    rw [this]
    simpa using mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hr.le) hy
  rcases hy.eq_or_lt with hy|hy
  · rw [← hy,div_zero,Real.log_zero,mul_zero,mul_zero,add_zero]
    exact div_nonneg hd hr.le
  have h1 := Real.log_le_sub_one_of_pos (show 0 < r*y/x by positivity)
  rw [Real.log_div (by positivity) hx.ne',Real.log_mul hr.ne' hy.ne'] at h1
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
  rw [Real.log_inv] at h2
  rw [Real.log_div hx.ne' hy.ne']
  have he : d*(r*y/x) ≤ 2*r*y := by
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hx).mpr
      ((mul_le_mul_of_nonneg_right hd' (by positivity : 0 ≤ r*y)).trans_eq (by ring))
  rw [div_eq_mul_inv]
  linarith [mul_le_mul_of_nonneg_left h1 hd,mul_le_mul_of_nonneg_left h2 hd]

def ratio (Q P : Prob (I → V)) (S : Finset I) (x : I → V) :=
  Real.log (Q.within S x / P.within S x)

lemma ratio_dep (Q P : Prob (I → V)) (S : Finset I) : Depends S (ratio Q P S) := by
  intro x y h
  rw [ratio,within_dep Q S x y h,within_dep P S x y h]
  rfl

lemma sub_log [Nonempty V] {B : (I → V) → ℝ} (h : SubMarg Q B S)
    (hn : ∀ x, 0 ≤ B x) {Qr : Prob (I → V)}
    (hd : ∀ x, Q.within S x ≤ 2*Qr.within S x)
    {r : ℝ} (hr : 0 < r) (hm : dropMass B ≤ r^2) (P : Prob (I → V)) :
    W B (ratio Qr P S) - Q.avg (ratio Qr P S) ≤ 3*r := by
  have hrat (z : ↥S → V) : ratio Qr P S (pick S z) =
      Real.log ((Qr.res S).w z / (P.res S).w z) := by
    rw [ratio,Prob.within_res,Prob.within_res]
    change Real.log ((Qr.res S).w (proj S (pick S z)) / (P.res S).w (proj S (pick S z))) = _
    rw [proj_pick]
  have hlim (z : ↥S → V) : (Q.res S).w z ≤ 2*(Qr.res S).w z := by
    have hx := hd (pick S z)
    rw [Prob.within_res,Prob.within_res] at hx
    change (Q.res S).w (proj S (pick S z)) ≤ 2*(Qr.res S).w (proj S (pick S z)) at hx
    rwa [proj_pick] at hx
  change W B (ratio Qr P S) - W Q.w (ratio Qr P S) ≤ _
  rw [cell_eval _ (ratio_dep Qr P S),cell_eval _ (ratio_dep Qr P S),cell_prob]
  calc
    _ ≤ ∑ z, (((Q.res S).w z - cell S B z)/r + 2*r*(P.res S).w z) := by
      unfold W
      rw [← sum_sub_distrib]
      apply sum_le_sum
      intro z _
      dsimp only
      rw [hrat,← sub_mul,← neg_sub ((Q.res S).w z) (cell S B z)]
      exact atom_log ((Qr.res S).nn _) ((P.res S).nn _) hr (sub_nonneg.mpr (h.cell_le z))
        ((sub_le_self _ (cell_nonneg S hn _)).trans (hlim z))
    _ = dropMass B/r + 2*r := by
      rw [sum_add_distrib,← Finset.sum_div,sum_sub_distrib,cell_sum,
        (Q.res S).total,← mul_sum,(P.res S).total,mul_one]
      rfl
    _ ≤ 3*r := by
      have hle : dropMass B / r ≤ r := (div_le_iff₀ hr).mpr (by rwa [← sq])
      linarith

lemma log_of_cap {c x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) (h : x ≤ Real.exp c) :
    Real.log x ≤ c := by
  rcases hx.eq_or_lt with he|he
  · rwa [← he,Real.log_zero]
  exact (Real.log_le_iff_le_exp he).mpr h

lemma sub_sum [Nonempty V] {B : (I → V) → ℝ} (hn : ∀ x, 0 ≤ B x)
    (hm : ∀ S ∈ T, SubMarg Q B S) {Qr : Prob (I → V)}
    (hd : ∀ S ∈ T, ∀ x, Q.within S x ≤ 2*Qr.within S x)
    {r : ℝ} (hr : 0 < r) (hsmall : dropMass B ≤ r^2)
    (P : Finset I → Prob (I → V)) {H v : Fac I V} {b : Finset I → ℝ} {L ε : ℝ}
    (hL : 0 ≤ L) (hc : BoundedFac H T L)
    (hv : ∀ S ∈ T, Depends S (v S) ∧ 0 ≤ b S ∧ ∀ x, |v S x| ≤ b S)
    (hb : (∑ S ∈ T, b S) ≤ ε) :
    let D := fun x => ∑ S ∈ T, (ratio Qr (P S) S x + v S x - Real.log (H S x))
    W B D - Q.avg D ≤ (T.card:ℝ)*(3*r+r^2*L) + r^2*ε := by
  intro D
  have each (S : Finset I) (hs : S ∈ T) :
      W B (fun x => ratio Qr (P S) S x + v S x - Real.log (H S x)) -
      Q.avg (fun x => ratio Qr (P S) S x + v S x - Real.log (H S x)) ≤
      3*r+r^2*L+r^2*b S := by
    rw [W_sub,W_add,Q.avg_sub,Q.avg_add]
    have h1 := sub_log (hm _ hs) hn (hd _ hs) hr hsmall (P S)
    have h2 := (sub_signed (hm _ hs) (hv _ hs).1 (hv _ hs).2.2).trans
      (mul_le_mul_of_nonneg_right hsmall (hv _ hs).2.1)
    have h3 := (sub_loss (hm _ hs) (dep_fun (hc _ hs).1 Real.log)
      (fun x => log_of_cap hL ((hc _ hs).2 x).1 ((hc _ hs).2 x).2)).trans
        (mul_le_mul_of_nonneg_right hsmall hL)
    linarith
  unfold D
  rw [W_sum,Prob.avg_sum,← sum_sub_distrib]
  refine (sum_le_sum each).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  gcongr

end R3.Fitting

end

noncomputable section
open scoped Classical
open Finset Filter
namespace R3
open Params

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] {A : OptProblem I V}

def optFitIndex (A : OptProblem I V) : ℕ := if A.ω = 0 then 175 else 95
def optTol (p : ℕ) (A : OptProblem I V) : ℝ := (sc p (optFitIndex A + 5))⁻¹
def optSlack (p : ℕ) (A : OptProblem I V) : ℝ := (sc p (optFitIndex A - 1))⁻¹
def optInitial (p k : ℕ) : ℝ := energy p k + 10 + (t p:ℝ)^2 * oldCap p
def optShiftCost (p k : ℕ) : ℝ :=
  10*((t p:ℝ)+1)^2*(cap p + sc p 700 / alphaTwo p k + 10)

structure OptBudget (p k : ℕ) (Z : OptResult A) : Prop where
  hP : 1 ≤ p
  dpos : 2 ≤ energy p k
  old_big : mixedCap p ≤ oldCap p
  init : optInitial p k ≤ sc p 700
  cap_margin : optInitial p k + 10 * A.β ≤ A.β * cap p
  eta_small : ∀ i, A.η ≤ A.α i
  ref_small : ∀ i, A.α i * (-Real.log A.γ) ≤ A.β
  omega : A.u₀ ≤ 1
  raw : A.u₀ + 2 * A.η + 2*(alphaPacket p + A.η)*(10*sc p 780+1) + 2/sc p 710 ≤
    A.β * optTol p A / 100
  tol_small : 0 < optTol p A ∧ optTol p A ≤ 1/10
  slack_small : 0 < optSlack p A ∧ optSlack p A ≤ 1/100
  prec_small : 0 < optPrec p A ∧ optPrec p A ≤ 1/10
  tol_prec : optTol p A ≤ optPrec p A
  shift : 1 / vbase p ^ 2 ≤ 1 / sc p 710
  tend : 5*((t p:ℝ)+1)^2*A.η ≤ 1
  fit_small : 20*(sc p (optFitIndex A))⁻¹ ≤ optSlack p A
  cal : A.η * (optShiftCost p k + 10*((t p:ℝ)+1)^2) ≤ Real.exp (-(4 * sc p 720))
  cal_small : 20 * Real.exp (-(sc p 720)) ≤ optSlack p A
  cal_large : 10 ≤ sc p 720
  credit : 100*((t p:ℝ)+1)^2*(optSlack p A + A.γ) ≤ optPrec p A
  old_floor : 2*((t p:ℝ)+1)^2*A.g + optPrec p A ≤ 1
  arm_loss : 10^4 * (t p:ℝ)^5 * (energy p k + 2) * (sc p 164)^2 ≤ A.β * sc p 165

def OptBudgetAt (p : ℕ) : Prop :=
  ∀ (I V : Type) [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
    (k : ℕ), 1 ≤ k → k ≤ p → ∀ (A : OptProblem I V) (Z : OptResult A),
      OptScaled p k Z → OptBudget p k Z

end R3

end

/-! Entropy estimates, written on the positive support of each finite law. -/
noncomputable section
open scoped Classical
open Finset
namespace R3
open Opt
namespace Opt

variable {α : Type} [Fintype α]

def restricted (Q : Prob α) (U : α → Prop) (hq : 0 < Q.mass U) : Prob α where
  w x := Q.w x * (if U x then 1 else 0) / Q.mass U
  nn x := div_nonneg (mul_nonneg (Q.nn _) (by split <;> norm_num)) hq.le
  total := by rw [← sum_div];exact div_self hq.ne'

theorem res_ac {Q : Prob α} {U : α → Prop} (hq : 0 < Q.mass U) :
    (restricted Q U hq).ac Q := by
  intro x hx
  simp [restricted,hx]

theorem res_pos {Q : Prob α} {U : α → Prop} {hq : 0 < Q.mass U}
    {x : α} (hx : 0 < (restricted Q U hq).w x) : U x := by
  by_contra hn
  simp [restricted,hn] at hx

theorem res_entropy {Q : Prob α} {U : α → Prop} (hq : 0 < Q.mass U) :
    KL (restricted Q U hq) Q = -Real.log (Q.mass U) := by
  refine Eq.trans (avg_eq ?_) ((restricted Q U hq).avg_const _)
  intro x hx
  have hp := Prob.ac_pos (res_ac hq) hx
  rw [show (restricted Q U hq).w x / Q.w x = (Q.mass U)⁻¹ by
    simp only [restricted,ite_eq_left (res_pos hx),mul_one];field_simp,
    Real.log_inv]

theorem event_cost {P Q : Prob α} (hp : P.ac Q) {U : α → Prop}
    (h : ∀ x, 0 < P.w x → U x) :
    0 < Q.mass U ∧ -Real.log (Q.mass U) ≤ KL P Q := by
  let f : α → ℝ := fun x => if U x then 1 else 0
  have hf (x) : 0 ≤ f x := by unfold f;split <;> norm_num
  have hs (x) (hx : 0 < P.w x) : f x = 1 := ite_eq_left (h _ hx)
  obtain ⟨x,hx⟩ := P.pos_some
  have hz : 0 < Q.avg f := sum_pos'
    (fun y _ => mul_nonneg (Q.nn y) (hf y))
    ⟨_,mem_univ x, by rw [hs x hx,mul_one]; exact Prob.ac_pos hp hx⟩
  have he := gibbs_log hp f hf (fun y hy => (hs _ hy).symm ▸ zero_lt_one)
  have he' : P.avg (fun x => Real.log (f x)) = 0 :=
    (avg_eq fun y hy => by rw [hs y hy,Real.log_one]).trans P.avg_zero
  rw [he',zero_sub] at he
  exact ⟨hz,he⟩

theorem mass_pos_of_ac {P Q : Prob α} (h : P.ac Q) {U : α → Prop} (hu : 0 < P.mass U) :
    0 < Q.mass U :=
  (event_cost (ac_trans (res_ac hu) h) (U:=U) (fun _ hx => res_pos hx)).1

theorem log_push_single {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
    {P : Prob (I → V)} (i : I) {f : V → ℝ} :
    (P.marg i).avg f = P.avg (fun x => f (x i)) := P.avg_map _ _

end Opt

namespace OptResult

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : OptProblem I V} (Z : OptResult A)

theorem W_kl {P : Prob (I → V)} (h : P.ac Z.Q) :
    KL P Z.W = KL P A.prior - P.avg (A.logH Z.H) + Real.log (A.norm Z.H) := by
  have he : P.avg (A.logH Z.H) = P.avg (fun x => Real.log (mulF Z.H A.scopes x)) :=
    avg_eq fun x hx => (Real.log_prod (fun i hi => (Z.adm.2.2 x (Prob.ac_pos h hx) i hi).ne')).symm
  rw [he,KL,KL,← P.avg_const (Real.log (A.norm Z.H)),← P.avg_sub,← P.avg_add]
  refine avg_eq fun x hx => ?_
  have hq := Prob.ac_pos h hx
  have ha := Prob.ac_pos Z.ac hq
  have hw := Prob.ac_pos Z.ac_W hq
  have hu : 0 < mulF Z.H A.scopes x := prod_pos (Z.adm.2.2 x hq)
  rw [Real.log_div hx.ne' hw.ne',Real.log_div hx.ne' ha.ne']
  change Real.log _ - Real.log (_ * _ / _) = _
  rw [Real.log_div (mul_pos ha hu).ne' Z.adm.2.1.ne',Real.log_mul ha.ne' hu.ne']
  ring

theorem kl_identity {P : Prob (I → V)} (h : P.ac Z.Q) :
    P.avg Z.grad + KL P Z.Q + P.avg (A.charge Z.M) =
      (1-A.β)*KL P Z.W + A.β*TC P +
      (∑ i, (A.α i * KL (P.marg i) (A.π i) +
        (A.β - A.α i) * KL (P.marg i) (Z.Q.marg i))) +
      (1-A.β)*A.η*Z.tau := by
  have he := Z.remainder h
  rw [OptProblem.value_identity (ac_trans h Z.ac)] at he
  rw [Z.W_kl h, sum_add_distrib,tau]
  unfold OptProblem.D₀ OptProblem.score at he
  linarith only [he]

theorem kl_control {P : Prob (I → V)} (h : P.ac Z.Q) :
    (1-A.β)*KL P Z.W +
      (∑ i, (A.α i * KL (P.marg i) (A.π i) +
        (A.β - A.α i) * KL (P.marg i) (Z.Q.marg i))) ≤
      KL P Z.Q + Z.E + A.maxCharge + 2 * (A.t:ℝ)^2 * A.ω := by
  have hw : 0 ≤ Z.tau := neg_nonneg.mpr (Real.log_nonpos Z.adm.2.1.le
    (A.prior.avg_le fun x => (OptProblem.weight_mask Z.adm.1 x).2))
  have hu : P.avg Z.grad ≤ Z.E + 2*(A.t:ℝ)^2*A.ω :=
    (P.avg_mono_w (g := fun _ => Z.E + 2*(A.t:ℝ)^2*A.ω)
      fun x hx => Z.grad_upper x (Prob.ac_pos h hx)).trans_eq (P.avg_const _)
  have hc : P.avg (A.charge Z.M) ≤ A.maxCharge := OptProblem.charge_le Z.good (Z.asTrial P h)
  have hb : 0 ≤ 1-A.β := by linarith [Z.good.beta.2]
  have ht : 0 ≤ TC P := KL_nonneg (ac_pi_marg _)
  linarith only [Z.kl_identity h,hu,hc,mul_nonneg Z.good.beta.1.le ht,
    mul_nonneg (mul_nonneg hb Z.good.eta.1.le) hw]

end OptResult
end R3

end

/-! Scope-wise change of base for the entropy comparison in §3 and §5
of the manuscript submitted by Ryan Alweiss, Hexagon 2612.02598v2. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Fitting
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {O S : Finset I} {E T : Finset (Finset I)}
  {Q Qr A P : Prob (I → V)} {B : (I → V) → ℝ}

def refs (Q P : Prob (I → V)) (E : Finset (Finset I)) (S : Finset I) :=
  if S ∈ E then Prob.pi Q.marg else P

def Carrier (O : Finset I) (E T : Finset (Finset I)) : Prop :=
  T = insert O (scopes O E) ∨ (O = ∅ ∧ T = scopes O E)

lemma Carrier.hasEdge (h : Carrier O E T) {e : Finset I} (he : e ∈ E) : e ∈ T := by
  rcases h with rfl | ⟨_,rfl⟩ <;> simp [scopes,he]

lemma Carrier.hasOne (h : Carrier O E T) {i : I} (hi : i ∉ O) : {i} ∈ T := by
  rcases h with rfl | ⟨_,rfl⟩ <;> simp [scopes,hi]

lemma Carrier.old (h : Carrier O E T) {x : I → V}
    (hh : ∀ S ∈ T, 0 < Q.within S x) : 0 < Q.within O x := by
  rcases h with rfl | ⟨rfl,_⟩
  · exact hh _ (mem_insert_self ..)
  rw [within_empty]
  exact one_pos

lemma Carrier.sub (h : Carrier O E T) : T ⊆ roots O E := by
  rcases h with rfl | ⟨_,rfl⟩
  · exact insert_subset_iff.mpr ⟨rt_old _ _,fun _ h => rt_scope h⟩
  exact fun _ h => rt_scope h

lemma within_base_empty (Q : Prob (I → V)) (x : I → V) :
    base Q ∅ x = (Prob.pi Q.marg).w x := by simp [base,within_empty,Prob.pi]

lemma pi_base (π : I → Prob V) (x : I → V) :
    (Prob.pi π).w x = base (Prob.pi π) ∅ x := by
  rw [within_base_empty]
  rw [show (Prob.pi π).marg = π from funext (Opt.marg_pi π)]

lemma kernel_positive (Q : Prob (I → V)) (e : Finset I) (x : I → V)
    (he : 0 < Q.within e x) : 0 < kernel Q e x := by
  refine div_pos he (prod_pos ?_)
  intro i hi
  rw [← within_singleton]
  exact he.trans_le (within_mono _ (singleton_subset_iff.mpr hi) _)

lemma Carrier.graph_pos (h : Carrier O E T) {x : I → V}
    (hh : ∀ S ∈ T, 0 < Q.within S x) : 0 < graph Q O E x := by
  refine mul_pos (mul_pos (h.old hh) (prod_pos ?_)) (prod_pos ?_)
  · intro i hi
    rw [← within_singleton]
    exact hh _ (h.hasOne (mem_sdiff.mp hi).2)
  · exact fun e he => kernel_positive _ _ _ (hh e (h.hasEdge he))

lemma Carrier.base_ac (h : Carrier O E T) (hp : ∀ x, P.w x = base P O x)
    (hdom : ∀ S ∈ T, ∀ x, 0 < Q.within S x → 0 < P.within S x)
    {x : I → V} (hx : ∀ S ∈ T, 0 < Q.within S x) : 0 < P.w x := by
  rw [hp]
  have h' (S : Finset I) (hs : S ∈ T) := hdom S hs x (hx S hs)
  refine mul_pos (h.old h') (prod_pos ?_)
  intro i hi
  rw [← within_singleton]
  exact h' _ (h.hasOne (mem_sdiff.mp hi).2)

omit [DecidableEq I] in
lemma Frame.not_singleton (G : Frame O E) (i : I) : {i} ∉ E := by
  intro h
  simpa using G.two h

omit [DecidableEq I] in
lemma Frame.no_old (G : Frame O E) : O ∉ E := fun h => G.free _ h Subset.rfl

lemma Frame.sep (G : Frame O E) :
    Disjoint E ((univ \ O).image fun i => ({i} : Finset I)) := by
  rw [Finset.disjoint_left]
  intro e he hs
  obtain ⟨i,_,rfl⟩ := mem_image.mp hs
  exact G.not_singleton i he

lemma Frame.ratio_prod (G : Frame O E) (h : Carrier O E T)
    (Q P : Prob (I → V)) (hp : ∀ x, P.w x = base P O x) (x : I → V) :
    (∏ S ∈ T, Q.within S x / (refs Q P E S).within S x) = graph Q O E x / P.w x := by
  let g (S : Finset I) := Q.within S x / (refs Q P E S).within S x
  let F := (univ \ O).image fun i => ({i} : Finset I)
  have hE : (∏ e ∈ E, g e) = mulF (kernel Q) E x := by
    apply prod_congr rfl
    intro e he
    simp only [g,refs,he,ite_true,kernel,Prob.within_pi]
  have hF : (∏ S ∈ F, g S) =
      (∏ i ∈ univ \ O, (Q.marg i).w (x i)) /
      (∏ i ∈ univ \ O, (P.marg i).w (x i)) := by
    unfold F
    rw [prod_image (by intro i _ j _ h;simpa using h), ← prod_div_distrib]
    apply prod_congr rfl
    intro i _
    simp [g,refs,G.not_singleton,within_singleton]
  have h0 : O ∉ E ∪ F := by
    intro ho
    rcases mem_union.mp ho with he|hf
    · exact G.no_old he
    obtain ⟨i,hi,he⟩ := mem_image.mp hf
    exact (mem_sdiff.mp hi).2 (by rw [← he];simp)
  have hO : g O = Q.within O x / P.within O x := by simp [g,refs,G.no_old]
  have ht : (∏ S ∈ T, g S) = (g O)*(∏ S ∈ E ∪ F, g S) := by
    have hh : insert O (scopes O E) = insert O (E ∪ F) := by
      unfold scopes
      split <;> ext <;> simp [F]
    rcases h with rfl | ⟨rfl,rfl⟩
    · rw [hh,prod_insert h0]
    · rw [show scopes (∅ : Finset I) E = E ∪ F by simp [scopes,F],hO]
      simp [within_empty]
  change (∏ S ∈ T, g S) = _
  rw [ht,prod_union G.sep,hE,hF,hO,hp]
  simp only [graph,base,div_eq_mul_inv,mul_inv_rev]
  ring


lemma graph_nn (Q : Prob (I → V)) (O : Finset I) (E : Finset (Finset I)) (x : I → V) :
    0 ≤ graph Q O E x :=
  mul_nonneg (mul_nonneg (within_nn _ _ _)
    (prod_nonneg fun _ _ => Prob.nn _ _)) (prod_nonneg fun _ _ => Opt.kernel_nn _ _ _)

lemma graph_positives (h : Carrier O E T)
    {x : I → V} (hx : 0 < graph Q O E x) :
    ∀ S ∈ T, 0 < Q.within S x := by
  have hb := left_ne_zero_of_mul hx.ne'
  have ho := left_ne_zero_of_mul hb
  have hf := prod_ne_zero_iff.mp (right_ne_zero_of_mul hb)
  have he := prod_ne_zero_iff.mp (right_ne_zero_of_mul hx.ne')
  intro S hS
  apply (within_nn _ _ _).lt_of_ne
  rcases rt_cases (h.sub hS) with h0|h₀|⟨i,hi⟩|hs
  · rw [h0,within_empty];norm_num
  · rw [h₀]
    exact Ne.symm ho
  · rw [hi]
    by_cases him : i ∈ O
    · exact (lt_of_lt_of_le ((within_nn Q O x).lt_of_ne (Ne.symm ho))
        (within_mono Q (singleton_subset_iff.mpr him) x)).ne
    rw [within_singleton]
    exact Ne.symm (hf i (by simp [him]))
  · intro hz
    exact he S hs (by rw [kernel,← hz,zero_div])

lemma Approx.ac_left {ε τ : ℝ}
    (ha : Approx Qr A (graph Qr O E) T ε τ) (h : Carrier O E T)
    (hq : ∀ S ∈ T, ∀ x, Q.within S x ≤ 2*Qr.within S x) : Q.ac A := by
  obtain ⟨_,v,_,_,_,hv⟩ := ha
  intro x hx
  by_contra hne
  have hp := (Q.nn x).lt_of_ne (Ne.symm hne)
  have hpos (S : Finset I) (hs : S ∈ T) : 0 < Qr.within S x := by
    linarith [Q.within_pos S hp,hq S hs x]
  exact (show 0 < A.w x by rw [hv];exact mul_pos (h.graph_pos hpos) (Real.exp_pos _)).ne hx.symm

lemma Approx.ac_right {ε τ : ℝ}
    (ha : Approx Qr A (graph Qr O E) T ε τ) (h : Carrier O E T)
    (hp : ∀ x, P.w x = base P O x)
    (hdom : ∀ S ∈ T, ∀ x, 0 < Qr.within S x → 0 < P.within S x) : A.ac P := by
  obtain ⟨_,v,_,_,_,hv⟩ := ha
  intro x hx
  by_contra hne
  have hp' : 0 < graph Qr O E x :=
    (graph_nn _ _ _ _).lt_of_ne (fun he => hne (by rw [hv,← he,zero_mul]))
  exact (h.base_ac hp hdom (graph_positives h hp')).ne hx.symm

lemma Approx.eq_log {ε τ : ℝ}
    (h : Carrier O E T) (G : Frame O E) (hp : ∀ x, P.w x = base P O x)
    (ha : Approx Qr A (graph Qr O E) T ε τ) :
    ∃ (v : Fac I V) (b : Finset I → ℝ),
    (∀ S ∈ T, Depends S (v S) ∧ 0 ≤ b S ∧ ∀ x, |v S x| ≤ b S) ∧
    (∑ S ∈ T, b S) ≤ ε ∧ ∀ x, 0 < A.w x → 0 < P.w x →
    Real.log (A.w x/P.w x) = ∑ S ∈ T, (ratio Qr (refs Qr P E S) S x + v S x) := by
  obtain ⟨_,v,b,hv,hb,he⟩ := ha
  refine ⟨v,b,hv,hb,?_⟩
  intro x hx hy
  have hgn := left_ne_zero_of_mul (show graph Qr O E x *
    Real.exp (∑ S ∈ T, v S x) ≠ 0 by rw [← he]; exact hx.ne')
  have hprod := G.ratio_prod h Qr P hp x
  have hn := prod_ne_zero_iff.mp (hprod.trans_ne (div_ne_zero hgn hy.ne'))
  rw [he,mul_div_right_comm,Real.log_mul (div_ne_zero hgn hy.ne') (Real.exp_pos _).ne',
    Real.log_exp,← hprod,Real.log_prod hn,sum_add_distrib]
  rfl

lemma compare_cut [Nonempty V] {ε τ r L : ℝ} (h : Carrier O E T) (G : Frame O E)
    (hp : ∀ x, P.w x = base P O x) (ha : Approx Qr A (graph Qr O E) T ε τ)
    (hd : ∀ S ∈ T, ∀ x, Q.within S x ≤ 2*Qr.within S x)
    (hqp : Q.ac P) (hn : ∀ x, 0 ≤ B x) (hle : ∀ x, B x ≤ A.w x)
    (hm : ∀ S ∈ T, SubMarg Q B S)
    (hbp : ∀ x, 0 < B x → 0 < P.w x)
    (hr : 0 < r) (hsmall : dropMass B ≤ r^2)
    (hL : 0 ≤ L) {H : Fac I V} (hc : BoundedFac H T L) :
    let D := fun x => Real.log (A.w x/P.w x) - ∑ S ∈ T, Real.log (H S x)
    W B D - Q.avg D ≤ (T.card:ℝ)*(3*r+r^2*L) + r^2*ε := by
  have hqa := ha.ac_left h hd
  obtain ⟨v,b,hv,hb,he⟩ := ha.eq_log h G hp
  intro D
  let F := fun x => ∑ S ∈ T, (ratio Qr (refs Qr P E S) S x + v S x - Real.log (H S x))
  have hd' (x : I → V) (hx : 0 < A.w x) (hy : 0 < P.w x) : D x = F x := by
    unfold D F
    rw [he x hx hy,sum_sub_distrib]
  have h1 : W B D = W B F := by
    apply W_congr
    intro x hx
    have hpos := (hn x).lt_of_ne (Ne.symm hx)
    exact hd' x (hpos.trans_le (hle x)) (hbp x hpos)
  have h2 : Q.avg D = Q.avg F := avg_congr Q fun x hx =>
    hd' x (Prob.ac_pos hqa hx) (Prob.ac_pos hqp hx)
  rw [h1,h2]
  exact sub_sum hn hm hd hr hsmall (refs Qr P E) hL hc hv hb

end R3.Fitting

end

/-! Pair powers under independent refreshment and a change of one
reference measure. The extra log-density term stays separate from
the sharp exponent in the test. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.OptResult
open Params
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : OptProblem I V} {p k : ℕ}

private lemma mix_side {x y r g : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hg : 0 ≤ g) (hg' : g ≤ 1) :
    (1-g)*x^r + g*y ≤ ((1-g)*x+g*y)^r := by
  have h := (Real.concaveOn_rpow hr hr').2 (show x ∈ Set.Ici (0:ℝ) from hx)
    (show y ∈ Set.Ici (0:ℝ) from hy) (sub_nonneg.mpr hg') hg (sub_add_cancel _ _)
  simp only [smul_eq_mul] at h
  exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (Real.self_le_rpow_of_le_one hy hy' hr') hg) _) h

private lemma mix_pair {x y u v r s g a c : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hx' : x ≤ 1) (hy' : y ≤ 1) (hu' : u ≤ 1) (hv' : v ≤ 1)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hg : 0 ≤ g) (hg' : g ≤ 1) (hc : 1 ≤ c) (ha : a ≤ c*x^r*y^s) :
    (1-g)^2*a + (1-g)*g*(x*v+u*y) + g^2*(u*v) ≤
      c * ((1-g)*x+g*u)^r * ((1-g)*y+g*v)^s := by
  have hrx := Real.rpow_nonneg hx r
  have hsy := Real.rpow_nonneg hy s
  have hg0 := sub_nonneg.mpr hg'
  have h0 := zero_le_one.trans hc
  have h₁ := mix_side hx hu hu' hr hr' hg hg'
  have h₂ := mix_side hy hv hv' hs hs' hg hg'
  have h₃ : x*v+u*y ≤ c*(x^r*v+u*y^s) :=
    (add_le_add
      (mul_le_mul_of_nonneg_right (Real.self_le_rpow_of_le_one hx hx' hr') hv)
      (mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_le_one hy hy' hs') hu)).trans
      (le_mul_of_one_le_left (by positivity) hc)
  calc
    _ ≤ (1-g)^2*(c*x^r*y^s) + (1-g)*g*(c*(x^r*v+u*y^s)) + g^2*(c*(u*v)) :=
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left ha (sq_nonneg _))
        (mul_le_mul_of_nonneg_left h₃ (by positivity)))
        (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hc) (sq_nonneg _)))
    _ = c*((1-g)*x^r+g*u)*((1-g)*y^s+g*v) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left h₁ h0) h₂ (by positivity)
      (mul_nonneg h0 (Real.rpow_nonneg (by positivity) r))

private lemma nu_mass (Z : OptResult A) (i : I) (S : V → Prop) :
    (Z.ν i).mass S = (1-A.γ)*(Z.Q.marg i).mass S + A.γ*(A.π i).mass S := by
  simp only [Prob.mass,Prob.avg,ν,add_mul,mul_assoc,sum_add_distrib,← mul_sum]

private lemma refresh_power (Z : OptResult A) {e : Finset I} {d : I → ℝ} {c : ℝ}
    (hc : 1 ≤ c) (hd : ∀ i, 0 ≤ d i ∧ d i ≤ 1/2) (hr : PairPower Z.Q e d c) :
    PairPower Z.Qtilde e d c := by
  intro i j hij he S T
  rw [Z.smooth_rect i j hij S T, Z.Qtilde_marg, Z.Qtilde_marg, nu_mass, nu_mass]
  obtain ⟨hi,hi'⟩ := hd i
  obtain ⟨hj,hj'⟩ := hd j
  exact mix_pair ((Z.Q.marg i).mass_nonneg _) ((Z.Q.marg j).mass_nonneg _)
    ((A.π i).mass_nonneg _) ((A.π j).mass_nonneg _)
    ((Z.Q.marg i).mass_le_one _) ((Z.Q.marg j).mass_le_one _)
    ((A.π i).mass_le_one _) ((A.π j).mass_le_one _)
    (by linarith) (by linarith) (by linarith) (by linarith)
    Z.good.refresh_rate.1.le (by linarith [Z.good.refresh_rate.2]) hc (hr i j hij he S T)

private lemma relax_power {P : Prob (I → V)} {e : Finset I} {d : I → ℝ} {c c' : ℝ}
    (h : PairPower P e d c) (hc : c ≤ c') : PairPower P e d c' := by
  intro i j hij he S T
  exact (h i j hij he S T).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg ((P.marg i).mass_nonneg _) _))
    (Real.rpow_nonneg ((P.marg j).mass_nonneg _) _))

private lemma small_exp {x δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/10)
    (hx : x ≤ δ/100) : Real.exp x ≤ 1+δ := by
  have H : 1 ≤ (1+δ) * Real.exp (-x) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _)
      (by positivity : 0 ≤ 1+δ))
    have hu := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 1+δ)
    nlinarith
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),one_mul] at H
  exact H

namespace ShiftCost
variable (Z : OptResult A) (h : OptScaled p k Z) (b : OptBudget p k Z)

def fee (A : OptProblem I V) : ℝ := (A.u₀+2*A.η)/A.β

include Z in
lemma fee_nonneg : 0 ≤ fee A := by
  exact div_nonneg (add_nonneg (mul_nonneg (by positivity) Z.good.omega)
    (mul_nonneg (by norm_num) Z.good.eta.1.le)) Z.good.beta.1.le

include b in
lemma total :
    fee A + 2*((alphaPacket p + A.η)/A.β)*(10*sc p 780+1) +
      (2/sc p 710)/A.β ≤ optTol p A/100 := by
  have H := b.raw
  have hβ := Z.good.beta.1
  unfold fee
  field_simp
  linarith


lemma pkt_nonneg (p : ℕ) : 0 ≤ alphaPacket p := by
  have : 0 < vbase p := sc_pos p 800
  unfold alphaPacket
  positivity

include Z in
lemma max_nonneg (p : ℕ) : 0 ≤ (alphaPacket p + A.η)/A.β :=
  div_nonneg (add_nonneg (pkt_nonneg _) Z.good.eta.1.le) Z.good.beta.1.le

include h in
lemma deficit (i : I) :
    0 ≤ A.deficit i ∧ A.deficit i ≤ (alphaPacket p + A.η)/A.β := by
  exact ⟨div_nonneg (add_nonneg (Z.good.small i).1.le Z.good.eta.1.le) Z.good.beta.1.le,
    div_le_div_of_nonneg_right (add_le_add_left (h.hi i) _) Z.good.beta.1.le⟩

include b in
lemma fee_small : Real.exp (fee A) ≤ 1 + optTol p A := by
  have h1 := total Z b
  have h2 := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (max_nonneg Z p))
    (show 0 ≤ 10*sc p 780+1 by have := sc_pos p 780; positivity)
  have h3 := div_nonneg (div_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (sc_pos p 710).le) Z.good.beta.1.le
  exact small_exp b.tol_small.1 b.tol_small.2 (by linarith only [h1,h2,h3])

include Z in
lemma budget_zero : 0 ≤ (2/sc p 710)/A.β :=
  div_nonneg (div_nonneg (by norm_num) (sc_pos p 710).le) Z.good.beta.1.le

include h b in
lemma half (i : I) : 0 ≤ A.deficit i ∧ A.deficit i ≤ 1/2 := by
  have h0 := max_nonneg Z p
  have h1 := mul_le_mul_of_nonneg_left
    (show 1 ≤ 10*sc p 780+1 by linarith only [sc_pos p 780])
    (show 0 ≤ 2*((alphaPacket p + A.η)/A.β) by positivity)
  exact ⟨(deficit Z h i).1, (deficit Z h i).2.trans
    (by linarith only [h1, total Z b, budget_zero (p:=p) Z, fee_nonneg Z, b.tol_small.2])⟩

include h b in
lemma ku {e : Finset I} (he : e.card = 2) {ν : I → Prob V} (r : ℝ)
    (hr : r ≤ (2/sc p 710)/A.β) (J : ℝ) (hJ : 1 ≤ J) (hJ' : J ≤ sc p 780)
    (hp : RectPower ν Z.K e A.deficit (Real.exp (fee A + r))) :
    KU ν Z.K e (1+optTol p A) J := by
  have hd := sum_nonneg (s:=e) (fun i _ => (deficit Z h i).1)
  have hu : (∑ i ∈ e, A.deficit i) ≤ 2*((alphaPacket p + A.η)/A.β) := by
    have H := sum_le_sum (s:=e) (fun i _ => (deficit Z h i).2)
    simpa only [sum_const,he,nsmul_eq_mul,Nat.cast_ofNat] using H
  have hl : (∑ i ∈ e, A.deficit i) * (2*J+10) ≤
      2*((alphaPacket p + A.η)/A.β)*(10*sc p 780+1) := by
    have := max_nonneg Z p
    exact mul_le_mul hu (by linarith only [hJ',sc_two b.hP 780])
      (by linarith) (by positivity)
  have hm : Real.exp (fee A+r) * Real.exp ((∑ i ∈ e, A.deficit i) * (2*J+10)) ≤
      1+optTol p A := by
    rw [← Real.exp_add]
    exact small_exp b.tol_small.1 b.tol_small.2 (by linarith only [total Z b,hr,hl])
  have hc : Real.exp (fee A+r) ≤ 10 := by
    have h2 := Real.one_le_exp (mul_nonneg hd (show 0 ≤ 2*J+10 by linarith))
    have h3 := (le_mul_of_one_le_right (Real.exp_pos (fee A+r)).le h2).trans hm
    linarith only [h3,b.tol_small.2]
  exact power_to_ku he (Real.exp_pos _).le hc hJ (fun i _ => half Z h b i) hm hp

include b in
lemma displacement (i : I) {L : ℝ} (hL : 0 ≤ L) (hl : A.α i * L ≤ 1 / vbase p ^ 2) :
    A.deficit i * L ≤ (2/sc p 710)/A.β := by
  have ha := (mul_le_mul_of_nonneg_right (b.eta_small i) hL).trans (hl.trans b.shift)
  rw [OptProblem.deficit,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ Z.good.beta.1.le
  rw [show (2:ℝ)/sc p 710 = 2*(1/sc p 710) by ring]
  linarith only [ha,hl.trans b.shift]

end ShiftCost

theorem rect_strong (Z : OptResult A) (h : OptScaled p k Z) (b : OptBudget p k Z)
    (e : Finset I) (he : e ∈ A.edges)
    (hr : PairPower Z.Q e A.deficit (Real.exp ((A.u₀+2*A.η)/A.β))) :
    RectPower Z.ν Z.K e A.deficit (Real.exp ((A.u₀+2*A.η)/A.β)) ∧
    ∀ (i : I) (L : ℝ), 0 ≤ L → A.α i * L ≤ 1 / vbase p ^ 2 →
      ∀ ξ : Prob V, ξ.dom L (Z.ν i) →
        KU (Function.update Z.ν i ξ) Z.K e (1 + optTol p A) (sc p 780) := by
  have hcard : e.card = 2 := (mem_powersetCard.mp (mem_filter.mp he).1).2
  have hν : Z.Qtilde.marg = Z.ν := funext Z.Qtilde_marg
  let r := ShiftCost.fee A
  have h1 : 1 ≤ Real.exp r := Real.one_le_exp (ShiftCost.fee_nonneg Z)
  have h₀ : RectPower Z.ν Z.K e A.deficit (Real.exp r) := by
    have hP := pair_to_rect (K:=Z.K) hcard (refresh_power Z h1 (ShiftCost.half Z h b) hr)
      (fun x => by rw [K,ite_eq_left he,kernel,Prob.within_pi])
    rw [hν] at hP
    exact hP
  refine ⟨h₀,?_⟩
  · intro i L hL hl ξ hξ
    let u := fun j => if j = i then L else 0
    have hv (j) (_ : j ∈ e) : (Function.update Z.ν i ξ j).dom (u j) (Z.ν j) := by
      by_cases H : j = i
      · subst j
        simpa [u] using hξ
      intro x
      simp [u,H]
    have hK : Depends e (Z.K e) := by
      intro x y heq
      simp only [K,ite_eq_left he,Opt.kernel_dep _ _ x y heq]
    have hpow := power_shift hcard hK (Real.exp_pos r).le (fun j _ => ShiftCost.half Z h b j)
      hv h₀
    rw [← Real.exp_add] at hpow
    have hs : (∑ j ∈ e, A.deficit j*u j) ≤ (2/sc p 710)/A.β := by
      simp only [u, mul_ite, mul_zero, Finset.sum_ite_eq']
      split
      · exact ShiftCost.displacement Z b i hL hl
      · exact ShiftCost.budget_zero (p:=p) Z
    exact ShiftCost.ku Z h b hcard _ hs _ (sc_one p 780) le_rfl hpow

theorem rect_bounds (Z : OptResult A) (h : OptScaled p k Z) (b : OptBudget p k Z)
    (e : Finset I) (he : e ∈ A.edges)
    (hr : PairPower Z.Q e A.deficit (Real.exp ((A.u₀+2*A.η)/A.β))) :
    PairPower Z.Q e A.deficit (1 + optPrec p A) ∧
    RectPower Z.ν Z.K e A.deficit (1 + optPrec p A) ∧
    KU Z.ν Z.K e (1 + optTol p A) (sc p 780) ∧
    ∀ (i : I) (L : ℝ), 0 ≤ L → A.α i * L ≤ 1 / vbase p ^ 2 →
      ∀ ξ : Prob V, ξ.dom L (Z.ν i) →
        KU (Function.update Z.ν i ξ) Z.K e (1 + optPrec p A) (sharp p) := by
  have hcard : e.card = 2 := (mem_powersetCard.mp (mem_filter.mp he).1).2
  have h2 := (ShiftCost.fee_small Z b).trans (add_le_add_right b.tol_prec _)
  obtain ⟨h₀,hshift⟩ := Z.rect_strong h b e he hr
  refine ⟨relax_power hr h2,?_,?_,?_⟩
  · intro i j hij hpair S T
    exact (h₀ i j hij hpair S T).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2
        (Real.rpow_nonneg ((Z.ν i).mass_nonneg _) _))
        (Real.rpow_nonneg ((Z.ν j).mass_nonneg _) _))
  · exact ShiftCost.ku Z h b hcard 0 (ShiftCost.budget_zero (p:=p) Z) _ (sc_one _ _) le_rfl
      (by rw [add_zero]; exact h₀)
  · intro i L hL hl ξ hξ f hf
    apply (hshift i L hL hl ξ hξ f hf).trans
    exact add_le_add (mul_le_mul_of_nonneg_right (add_le_add_right b.tol_prec _)
      (prod_nonneg fun j hj => Prob.avg_nonneg _ (fun x => (hf j hj x).1)))
      (Real.exp_le_exp.mpr (neg_le_neg (sc_mono b.hP (by decide : 710 ≤ 780))))

end R3.OptResult

end

/-! Explicit numerical room for the two calibrations of a block.
The ordinary and penalized multiplier thresholds are kept separate. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3
open Params
namespace OptScale

variable {p k : ℕ}

structure Space (p : ℕ) : Prop where
  big : 901 ≤ p
  large : 100 ≤ sc p 3
  score : ∀ k ≤ p, ScoreScale p k
  alpha : ∀ k ≤ p, AlphaScale p k
  tol : 3 * sc p 100 ^ 2 ≤ sc p 120
  raw0 : 4000 * sc p 100 ^ 4 ≤ sc p 120
  raw1 : 20000 * sc p 180 ^ 2 ≤ sc p 710
  fit0 : 20 * sc p 94 ≤ sc p 95
  fit1 : 20 * sc p 174 ≤ sc p 175
  fit2 : 20 * sc p 174 ≤ sc p 720
  credit0 : 800 * sc p 90 ^ 3 ≤ sc p 94
  credit1 : 800 * sc p 170 ^ 3 ≤ sc p 174
  init0 : 12 * sc p 280 ^ 3 ≤ sc p 700
  init1 : 22 * sc p 280 ^ 4 ≤ sc p 400
  old : 16 * sc p 3 ^ 2 ≤ sc p 260
  arm : 30000 * sc p 164 ^ 9 ≤ sc p 165
  cal0 : 8 * sc p 2 ≤ sc p 740
  cal1 : 12 * sc p 720 ≤ sc p 740
  cal2 : 520 * sc p 700 ^ 3 ≤ sc p 720

lemma space_at : ∀ᶠ p : ℕ in atTop, Space p := by
  filter_upwards [eventually_ge_atTop 901, sc_large (by decide : 1 ≤ 3) 100,
    score_scale, alpha_scale, sc_absorb (by decide : 100 < 120) 3 2,
    sc_absorb (by decide : 100 < 120) 4000 4, sc_absorb (by decide : 180 < 710) 20000 2,
    sc_absorb_one (by decide : 94 < 95) 20, sc_absorb_one (by decide : 174 < 175) 20,
    sc_absorb_one (by decide : 174 < 720) 20, sc_absorb (by decide : 90 < 94) 800 3,
    sc_absorb (by decide : 170 < 174) 800 3, sc_absorb (by decide : 280 < 700) 12 3,
    sc_absorb (by decide : 280 < 400) 22 4, sc_absorb (by decide : 3 < 260) 16 2,
    sc_absorb (by decide : 164 < 165) 30000 9, sc_absorb_one (by decide : 2 < 740) 8,
    sc_absorb_one (by decide : 720 < 740) 12, sc_absorb (by decide : 700 < 720) 520 3]
    with p a b c d e f g h i j l m n o r s u v w
  exact ⟨a,b,c,d,e,f,g,h,i,j,l,m,n,o,r,s,u,v,w⟩

namespace Space

variable (s : Space p)
include s

lemma hp : 1 ≤ p := by have := s.big; omega

lemma hi {i : ℕ} (hi : 3 ≤ i) : 100 ≤ sc p i :=
  s.large.trans (sc_mono s.hp hi)

lemma vhigh : 100 ≤ vbase p := s.hi (by decide : 3 ≤ 800)

lemma vt : (t p:ℝ) ≤ vbase p := sc_mono s.hp (by decide : 3 ≤ 800)

lemma init_bound (hk : k ≤ p) :
    optInitial p k ≤ 12 * sc p 280 ^ 3 := by
  have hb := sc_one p 280
  have hd := (s.score k hk).energy_le.trans (sc_mono s.hp (by decide : 8 ≤ 280))
  have ht := pow_le_pow_left₀ (sc_pos p 3).le (sc_mono s.hp (by decide : 3 ≤ 280)) 2
  have hx := mul_le_mul_of_nonneg_right ht (sc_pos p 280).le
  have hy := pow_le_pow_right₀ hb (by decide : 1 ≤ 3)
  rw [pow_one] at hy
  unfold optInitial oldCap
  rw [t_cast]
  linarith only [hd,hx,hy,hb]

lemma cap_bound (hk : k ≤ p) :
    optInitial p k + 10 * beta p ≤ beta p * cap p := by
  have hb : beta p ≤ 1 := inv_le_one_of_one_le₀ (sc_one p 80)
  have hm : optInitial p k + 10 * beta p ≤ 22 * sc p 280 ^ 3 := by
    linarith only [s.init_bound hk, hb, one_le_pow₀ (n:=3) (sc_one p 280)]
  have hu := sc_mono s.hp (by decide : 80 ≤ 280)
  apply hm.trans
  rw [beta, cap, inv_mul_eq_div, le_div_iff₀ (sc_pos p 80)]
  exact (mul_le_mul_of_nonneg_left hu (by have := sc_pos p 280; positivity)).trans
    (by linarith only [s.init1])

lemma eta_lower (hk : k ≤ p) : eta p ≤ alphaTwo p k := by
  have ht : 1 ≤ (t p:ℝ)^2 := one_le_pow₀ (sc_one p 3)
  have hα := (s.alpha k hk).two.1
  apply le_trans _ hα
  apply le_trans _ (le_mul_of_one_le_left (Real.exp_pos _).le ht)
  exact Real.exp_le_exp.mpr (neg_le_neg (sc_mono s.hp (by decide : 10 ≤ 740)))

lemma eta_v : eta p ≤ 1 / vbase p ^ 8 := by
  have hv := v_pos p
  have hu := sc_log_small s.hp (by have := s.big; omega : 800 ≤ p)
  have he : vbase p ^ 8 ≤ Real.exp (sc p 740) := by
    rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
    norm_num
    unfold vbase
    linarith only [s.cal0,hu]
  rw [eta, Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) he

lemma packet_v : alphaPacket p ≤ 1 / vbase p ^ 8 := by
  have hv := v_pos p
  have ht : 10*(t p:ℝ) ≤ vbase p ^ 2 := by nlinarith only [s.vhigh,s.vt]
  rw [alphaPacket, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ vbase p ^ 8)).trans
    (by rw [← pow_add])

end Space

private lemma small_v {v : ℝ} (hv : 100 ≤ v) :
    100 * v^2 ≤ v^8 := by
  have h : 1 ≤ v := by linarith
  calc
    _ ≤ v * v^2 := mul_le_mul_of_nonneg_right hv (sq_nonneg _)
    _ ≤ _ := by rw [← pow_succ']; exact pow_le_pow_right₀ h (by decide)

namespace Space
variable (s : Space p)
include s

lemma eta_small : eta p ≤ (vbase p)⁻¹ := by
  rw [← one_div]
  exact s.eta_v.trans (one_div_le_one_div_of_le (v_pos p)
    (by simpa using pow_le_pow_right₀ (v_one p) (by decide : 1 ≤ 8)))

lemma ref_small {a : ℝ} (ha : a ≤ alphaPacket p) :
    a * (-Real.log (Params.refresh p)) ≤ beta p := by
  have hv := v_pos p
  have hs := sc_pos p 740
  rw [Params.refresh, eta, Real.log_pow, Real.log_exp]
  norm_num
  calc
    _ ≤ (1/vbase p ^ 8) * (3 * vbase p) :=
      mul_le_mul (ha.trans s.packet_v) (mul_le_mul_of_nonneg_left
        (sc_mono s.hp (by decide : 740 ≤ 800)) (by norm_num)) (by positivity) (by positivity)
    _ ≤ 1/vbase p := by
      field_simp
      nlinarith only [s.vhigh, small_v s.vhigh,
        pow_le_pow_right₀ (v_one p) (by decide : 2 ≤ 7)]
    _ ≤ _ := by
      rw [beta, ← one_div]
      exact one_div_le_one_div_of_le (sc_pos p 80) (sc_mono s.hp (by decide : 80 ≤ 800))

end Space

private lemma raw_aux {x a e v q : ℝ} (hv : 1 ≤ v) (hq : 0 < q) (hqv : q ≤ v)
    (hx : x ≤ v) (hx0 : 0 ≤ x) (ha : a ≤ 1/v^8) (he : e ≤ 1/v^8) :
    2*e + 2*(a+e)*(10*x+1) + 2/q ≤ 100/q := by
  have hv0 := zero_lt_one.trans_le hv
  have h₁ : 2 * (a+e) ≤ 4 / v^8 := by simp only [div_eq_mul_inv] at ha he ⊢; linarith
  have h₂ := mul_le_mul h₁ (show 10*x+1 ≤ 11*v by linarith) (by linarith) (by positivity)
  have h₃ : 2*(1/v^8) + 4/v^8*(11*v) ≤ 46/v := by
    field_simp
    linarith only [hv,pow_le_pow_right₀ hv (by decide : 1 ≤ 7)]
  have h₄ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 46) hq hqv
  have h₅ : 0 ≤ 1/q := by positivity
  simp only [div_eq_mul_inv] at *
  linarith

namespace Space

variable (s : Space p)
include s

lemma sharp_raw :
    2*eta p + 2*(alphaPacket p + eta p)*(10*sc p 780+1) + 2/sc p 710 ≤
      beta p * (sc p 180)⁻¹ / 200 := by
  apply (raw_aux (v_one p) (sc_pos p 710) (sc_mono s.hp (by decide : 710 ≤ 800))
    (sc_mono s.hp (by decide : 780 ≤ 800)) (sc_pos p _).le s.packet_v s.eta_v).trans
  have h80 := sc_pos p 80
  have h180 := sc_pos p 180
  have h710 := sc_pos p 710
  have hh := mul_le_mul_of_nonneg_right (sc_mono s.hp (by decide : 80 ≤ 180)) h180.le
  unfold beta
  field_simp
  linarith only [s.raw1,hh]

lemma omega_raw {w : ℝ} (hw : w ≤ omegaPrice p) :
    20*(t p:ℝ)^2*w ≤ beta p * (sc p 100)⁻¹ / 200 := by
  have h80 := sc_pos p 80
  have h100 := sc_pos p 100
  have h120 := sc_pos p 120
  have h : (t p:ℝ)^2 * sc p 80 * sc p 100 ≤ sc p 100 ^ 4 := by
    calc
      _ ≤ sc p 100 ^ 2 * sc p 100 * sc p 100 := mul_le_mul_of_nonneg_right
        (mul_le_mul (pow_le_pow_left₀ (sc_pos p 3).le
          (sc_mono s.hp (by decide : 3 ≤ 100)) 2)
          (sc_mono s.hp (by decide : 80 ≤ 100)) h80.le (sq_nonneg _)) h100.le
      _ = _ := by ring
  apply (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 20*(t p:ℝ)^2)).trans
  unfold beta omegaPrice
  field_simp
  linarith only [h,s.raw0]

lemma cal (hk : k ≤ p) :
    eta p * (optShiftCost p k + 10*((t p:ℝ)+1)^2) ≤ Real.exp (-(4 * sc p 720)) := by
  have hv := sc_pos p 700
  have he := Real.one_le_exp (sc_pos p 10).le
  have ht : (t p:ℝ) + 1 ≤ 2*sc p 700 := by
    have ht' : (t p:ℝ) ≤ sc p 700 := sc_mono s.hp (by decide : 3 ≤ 700)
    linarith only [ht',sc_one p 700]
  have hp : Real.exp (-sc p 10) ≤ alphaTwo p k :=
    (le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ (n:=2) (sc_one p 3))).trans
      (s.alpha k hk).two.1
  have hdiv : sc p 700 / alphaTwo p k ≤ sc p 700 * Real.exp (sc p 10) := by
    apply (div_le_div_of_nonneg_left hv.le (Real.exp_pos _) hp).trans
    rw [Real.exp_neg, div_inv_eq_mul]
  have hb : cap p + sc p 700 / alphaTwo p k + 11 ≤ 13 * sc p 700 * Real.exp (sc p 10) := by
    have hm := le_mul_of_one_le_right hv.le he
    have hcap : cap p ≤ sc p 700 := sc_mono s.hp (by decide : 400 ≤ 700)
    linarith only [hcap,hm,hdiv,sc_one p 700]
  have hd : optShiftCost p k + 10*((t p:ℝ)+1)^2 ≤ Real.exp (sc p 720 + sc p 10) := by
    unfold optShiftCost
    calc
      _ = 10*((t p:ℝ)+1)^2 * (cap p + sc p 700 / alphaTwo p k + 11) := by ring
      _ ≤ 10*(2*sc p 700)^2 * (13 * sc p 700 * Real.exp (sc p 10)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht 2)
          (by norm_num)) hb (by have ha := (Real.exp_pos _).trans_le hp
                                have hc : 0 < cap p := sc_pos _ _
                                positivity) (by positivity)
      _ = 520*sc p 700^3 * Real.exp (sc p 10) := by ring
      _ ≤ _ := by
        rw [Real.exp_add]
        exact mul_le_mul_of_nonneg_right (s.cal2.trans
          ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))) (Real.exp_pos _).le
  apply (mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le).trans
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [s.cal1, sc_mono s.hp (by decide : 10 ≤ 720),sc_pos p 720]

lemma old_small : 2*((t p:ℝ)+1)^2 * gap p ≤ 1/2 := by
  have ht : 1 ≤ (t p:ℝ) := sc_one p 3
  have hu := pow_le_pow_left₀ (show 0 ≤ (t p:ℝ)+1 by positivity)
    (show (t p:ℝ)+1 ≤ 2*(t p:ℝ) by linarith) 2
  have hb := sc_pos p 260
  unfold gap
  rw [t_cast] at *
  field_simp
  linarith only [s.old,hu]

lemma arm_loss (hk : k ≤ p) :
    10^4 * (t p:ℝ)^5 * (energy p k + 2) * (sc p 164)^2 ≤ beta p * sc p 165 := by
  have h := sc_one p 164
  have h0 := sc_pos p 164
  have he := (s.score k hk).energy_le.trans (sc_mono s.hp (by decide : 8 ≤ 164))
  have hd : 0 ≤ energy p k := mul_nonneg (pow_nonneg (sc_pos _ _).le _) (d_pos _ _).le
  have ht : (t p:ℝ)^5 ≤ sc p 164^5 :=
    pow_le_pow_left₀ (sc_pos p 3).le (sc_mono s.hp (by decide : 3 ≤ 164)) 5
  rw [beta, inv_mul_eq_div, le_div_iff₀ (sc_pos p 80)]
  calc
    _ ≤ 10^4 * (sc p 164)^5 * (3*sc p 164) * (sc p 164)^2 * sc p 164 :=
      mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num))
          (by linarith only [he,h]) (by positivity) (by positivity)) (sq_nonneg _))
        (sc_mono s.hp (by decide : 80 ≤ 164)) (sc_pos p _).le (by positivity)
    _ = 30000 * (sc p 164)^9 := by ring
    _ ≤ _ := s.arm

end Space

private lemma credit_aux {t u v r : ℝ} (ht : 1 ≤ t) (hu : t ≤ u) (hv : 0 < v)
    (hr : r ≤ v⁻¹) (hs : 800*u^3 ≤ v) :
    100*(t+1)^2*(v⁻¹+r) ≤ u⁻¹ := by
  have h₁ : 0 < u := zero_lt_one.trans_le (ht.trans hu)
  have h₂ := pow_le_pow_left₀ (show 0 ≤ t+1 by linarith) (show t+1 ≤ 2*u by linarith) 2
  apply (mul_le_mul_of_nonneg_left (show v⁻¹+r ≤ 2*v⁻¹ by linarith)
    (by positivity : 0 ≤ 100*(t+1)^2)).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂
    (by norm_num : (0:ℝ) ≤ 100)) (by positivity : 0 ≤ 2*v⁻¹)).trans
  field_simp
  linarith only [hs]

private lemma cost_inv {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : 20*y ≤ x) :
    20 * x⁻¹ ≤ y⁻¹ := by
  field_simp
  exact h

namespace Space
variable (s : Space p)
include s

lemma ref_inv : refresh p ≤ (sc p 174)⁻¹ := by
  have hh := s.eta_small
  have ha : 0 < eta p := Real.exp_pos _
  have hb := inv_le_one_of_one_le₀ (v_one p)
  apply le_trans _ (hh.trans (inv_anti₀ (sc_pos p 174) (sc_mono s.hp (by decide : 174 ≤ 800))))
  unfold refresh
  simpa using pow_le_pow_of_le_one ha.le (hh.trans hb) (by decide : 1 ≤ 3)

lemma tend : 5*((t p:ℝ)+1)^2*eta p ≤ 1 := by
  have ht := s.vt
  have hx := v_pos p
  have hv := v_one p
  apply (mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (show 0 ≤ (t p:ℝ)+1 by positivity)
      (show (t p:ℝ)+1 ≤ 2*vbase p by linarith) 2) (by norm_num : (0:ℝ) ≤ 5))
    s.eta_v (Real.exp_pos _).le (by positivity)).trans
  field_simp
  linarith only [s.vhigh,pow_le_pow_right₀ hv (by decide : 1 ≤ 6)]

lemma small_inv {i : ℕ} (hi : 3 ≤ i) :
    0 < (sc p i)⁻¹ ∧ (sc p i)⁻¹ ≤ 1/100 := by
  rw [← one_div]
  exact ⟨one_div_pos.mpr (sc_pos p i), one_div_le_one_div_of_le (by norm_num) (s.hi hi)⟩

lemma le_inv {i j : ℕ} (h : i ≤ j) : (sc p j)⁻¹ ≤ (sc p i)⁻¹ :=
  inv_anti₀ (sc_pos _ _) (sc_mono s.hp h)

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] {A : OptProblem I V}

lemma fit (A : OptProblem I V) :
    20*(sc p (optFitIndex A))⁻¹ ≤ optSlack p A := by
  unfold optSlack optFitIndex
  split
  · exact cost_inv (sc_pos _ _) (sc_pos _ _) s.fit1
  · exact cost_inv (sc_pos _ _) (sc_pos _ _) s.fit0

lemma cal_small (A : OptProblem I V) :
    20 * Real.exp (-(sc p 720)) ≤ optSlack p A := by
  rw [Real.exp_neg]
  have h := cost_inv (Real.exp_pos _) (sc_pos p 174)
    (s.fit2.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))
  apply h.trans
  unfold optSlack optFitIndex
  split
  · exact le_rfl
  · exact s.le_inv (by decide : 94 ≤ 174)

lemma credit (A : OptProblem I V) :
    100*((t p:ℝ)+1)^2*(optSlack p A + Params.refresh p) ≤ optPrec p A := by
  unfold optPrec optSlack optFitIndex
  split
  · exact credit_aux (sc_one p 3) (sc_mono s.hp (by decide : 3 ≤ 170))
      (sc_pos p 174) s.ref_inv s.credit1
  · exact credit_aux (sc_one p 3) (sc_mono s.hp (by decide : 3 ≤ 90))
      (sc_pos p 94) (s.ref_inv.trans (s.le_inv (by decide))) s.credit0

lemma raw (A : OptProblem I V) (hw : A.ω ≤ omegaPrice p) :
    20*(t p:ℝ)^2*A.ω + 2 * eta p + 2*(alphaPacket p + eta p)*(10*sc p 780+1) +
        2/sc p 710 ≤ beta p * optTol p A / 100 := by
  have hbe : 0 < beta p := inv_pos.mpr (sc_pos _ _)
  have hraw := s.sharp_raw
  unfold optTol optFitIndex
  split
  next h =>
    rw [h, mul_zero, zero_add]
    change _ ≤ beta p * (sc p 180)⁻¹ / 100
    linarith only [hraw, mul_pos hbe (inv_pos.mpr (sc_pos p 180))]
  next =>
    have h := mul_le_mul_of_nonneg_left (s.le_inv (by decide : 100 ≤ 180)) hbe.le
    change _ ≤ beta p * (sc p 100)⁻¹ / 100
    linarith only [s.omega_raw hw, hraw, h]

lemma omega (A : OptProblem I V) (hw : A.ω ≤ omegaPrice p) :
    20*(t p:ℝ)^2*A.ω ≤ 1 := by
  have h₁ := (mul_le_of_le_one_left (inv_pos.mpr (sc_pos p 100)).le
    (inv_le_one_of_one_le₀ (sc_one p 80))).trans (inv_le_one_of_one_le₀ (sc_one p 100))
  apply (s.omega_raw hw).trans
  unfold beta
  linarith only [h₁]

lemma to_budget (hk : k ≤ p) {Z : OptResult A} (h : OptScaled p k Z) : OptBudget p k Z := by
  have far : ∀ {i}, 3 ≤ i → (sc p i)⁻¹ ≤ 1/10 :=
    fun hi => (s.small_inv hi).2.trans (by norm_num)
  have hprec : 0 < optPrec p A ∧ optPrec p A ≤ 1/10 := by
    unfold optPrec
    split <;> exact ⟨inv_pos.mpr (sc_pos _ _), far (by decide)⟩
  have htl : 0 < optTol p A ∧ optTol p A ≤ 1/10 := by
    unfold optTol optFitIndex
    split <;> exact ⟨inv_pos.mpr (sc_pos _ _), far (by decide)⟩
  have hsl : 0 < optSlack p A ∧ optSlack p A ≤ 1/100 := by
    unfold optSlack optFitIndex
    split <;> exact s.small_inv (by decide)
  refine ⟨s.hp, ?_, sc_mono s.hp (by decide : 240 ≤ 280), (s.init_bound hk).trans s.init0,
    by rw [h.be]; exact s.cap_bound hk, ?_, ?_, ?_, ?_, htl,hsl,hprec,?_,?_,?_,s.fit A,?_,
    s.cal_small A, (by linarith only [s.hi (by decide : 3 ≤ 720)]), ?_,?_,?_⟩
  · exact (sc_two s.hp 4).trans <| (by
      simpa using pow_le_pow_right₀ (sc_one p 4) (by decide : 1 ≤ 10) : sc p 4 ≤ sc p 4 ^ 10).trans
      (le_mul_of_one_le_right (pow_nonneg (sc_pos _ _).le _) (d_one p k))
  · intro i
    rw [h.eta]
    exact (s.eta_lower hk).trans (h.lo i)
  · intro i
    rw [h.ref,h.be]
    exact s.ref_small (h.hi i)
  · rw [OptProblem.u₀,h.sz]
    exact s.omega _ h.penalty
  · rw [OptProblem.u₀,h.sz,h.eta,h.be]
    exact s.raw _ h.penalty
  · unfold optTol optPrec optFitIndex
    split <;> exact s.le_inv (by decide)
  · exact one_div_le_one_div_of_le (sc_pos p 710)
      ((sc_mono s.hp (by decide : 710 ≤ 800)).trans
        (by simpa [vbase] using pow_le_pow_right₀ (v_one p) (by decide : 1 ≤ 2)))
  · rw [h.eta]
    exact s.tend
  · rw [h.eta]
    exact s.cal hk
  · rw [h.ref]
    exact s.credit A
  · rw [h.gap]
    linarith only [s.old_small,hprec.2]
  · rw [h.be]
    exact s.arm_loss hk

end Space
end OptScale

theorem opt_budget_at : ∀ᶠ p : ℕ in atTop, OptBudgetAt p := by
  filter_upwards [OptScale.space_at] with p sp I V _ _ _ _ k _ hk A Z h
  exact sp.to_budget hk h

end R3

end

/-! A one-entry discount for the optimal field. -/
noncomputable section
open scoped Classical
open Finset
namespace R3.OptResult
open Opt

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : OptProblem I V} (Z : OptResult A)

private lemma discount_real {q w η : ℝ} (hq : 0 ≤ q) (hw : w ≤ 1)
    (hη : η < 1) (h : ∀ s : ℝ, 0 < s → s < 1 →
      q * Real.log (1-s) ≤ (1-η) * Real.log (1-s*w)) :
    (1-η)*w ≤ q := by
  by_contra! hn
  have ha := lt_of_le_of_lt hq hn
  let s := ((1-η)*w-q)/(2*((1-η)*w))
  have hs : 0 < s := div_pos (by linarith) (by linarith)
  have h1 : s < 1 := (div_lt_iff₀ (by linarith : 0 < 2*((1-η)*w))).mpr (by linarith)
  have hu : 0 < 1-s*w :=
    sub_pos.mpr (lt_of_le_of_lt (mul_le_of_le_one_right hs.le hw) h1)
  have hv : 0 < 1-s := sub_pos.mpr h1
  have t₁ : -s/(1-s) ≤ Real.log (1-s) := by
    have jt := Real.log_le_sub_one_of_pos (inv_pos.mpr hv)
    rw [Real.log_inv] at jt
    have hj : -s/(1-s) = 1-(1-s)⁻¹ := by field_simp; ring
    rw [hj]
    linarith
  have t₂ : Real.log (1-s*w) ≤ -s*w := by linarith [Real.log_le_sub_one_of_pos hu]
  have hl := ((mul_le_mul_of_nonneg_left t₁ hq).trans (h s hs h1)).trans
    (mul_le_mul_of_nonneg_left t₂ (by linarith : 0 ≤ 1-η))
  rw [← mul_div_assoc, div_le_iff₀ hv] at hl
  have he : s*(2*((1-η)*w)) = (1-η)*w-q := div_mul_cancel₀ _ (by linarith)
  linarith only [hl,mul_lt_mul_of_pos_left hn hs,congrArg (s * ·) he]

theorem dual_upper (S : Finset I) (hs : S ∈ A.scopes)
    (U : (I → V) → Prop) (hu : Depends S U) :
    (1-A.η) * Z.W.mass U ≤ Z.Q.mass U := by
  apply discount_real (Z.Q.mass_nonneg _) (Z.W.mass_le_one _) (by linarith [Z.good.eta.2])
  intro s h0 h1
  let b : (I → V) → ℝ := fun x => if U x then 1-s else 1
  let B : Fac I V := fun e x => if e=S then b x else 1
  have hb (x) : 0 < b x ∧ b x ≤ 1 := by unfold b; split <;> constructor <;> linarith
  have hf : A.field B := by
    intro e _
    constructor
    · intro x y hxy
      by_cases he : e=S
      · subst e
        simp [B,b,hu x y hxy]
      · simp [B,he]
    · intro x
      unfold B
      split
      · exact ⟨(hb x).1.le,(hb x).2⟩
      · exact ⟨zero_le_one,le_rfl⟩
  have hp : ∀ x, 0 < Z.Q.w x → ∀ e ∈ A.scopes, 0 < B e x := by
    intro x _ e _
    unfold B
    split
    · exact (hb x).1
    · exact zero_lt_one
  obtain ⟨H,hH,he⟩ := Z.field_comparison (ac_self _) hf hp
  have hcmp := OptProblem.score_le_G₀ Z.good Z.ac hH
  rw [Z.best,he] at hcmp
  have hl : Z.Q.avg (A.logH B) = Z.Q.mass U * Real.log (1-s) := by
    rw [Prob.mass,← Prob.avg_mul]
    apply avg_eq
    intro x _
    rw [OptProblem.logH,sum_eq_single_of_mem S hs (fun e _ h => by simp [B,h])]
    by_cases hx : U x <;> simp [B,b,hx]
  have hw : Z.W.avg (mulF B A.scopes) = 1-s*Z.W.mass U := by
    rw [Prob.mass,← Z.W.avg_const 1, ← Z.W.avg_const_mul, ← Z.W.avg_sub]
    apply avg_eq
    intro x _
    rw [mulF,prod_eq_single_of_mem S hs (fun e _ h => by simp [B,h])]
    by_cases hx : U x <;> simp [B,b,hx,Prob.avg_one]
  rw [hl,hw] at hcmp
  linarith only [hcmp]

theorem dual_within (S : Finset I) (hs : S ∈ A.scopes) (x : I → V) :
    (1-A.η) * Z.W.within S x ≤ Z.Q.within S x := by
  refine Z.dual_upper S hs (fun z => ∀ i ∈ S, z i = x i) ?_
  intro z y h
  exact propext ⟨fun hz i hi => (h i hi).symm.trans (hz i hi),
    fun hy i hi => (h i hi).trans (hy i hi)⟩

end R3.OptResult

end

/-! Entropy transport from a thinned fit. This is the one-sided
comparison needed in §4 of Hexagon 2612.02598v2. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Fitting
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {O : Finset I} {E T : Finset (Finset I)}
  {Q Qr A P D : Prob (I → V)} {B : (I → V) → ℝ} {H : Fac I V} {ε τ L r : ℝ}

lemma cut_field_pos [Nonempty V] (hc : ∀ S ∈ T, Depends S (H S))
    (hq : ∀ S ∈ T, ∀ x, 0 < Q.w x → 0 < H S x) {x : I → V}
    (hx : 0 < cut Q A T x) : ∀ S ∈ T, 0 < H S x :=
  fun S hs => sub_nonneg_fn (cut_marg Q A hs) (cut_nn _ _ _) (hc _ hs) (hq S hs) hx

lemma cut_upper [Nonempty V] (h : Carrier O E T) (G : Frame O E)
    (hp : ∀ x, P.w x = base P O x) (ha : Approx Qr A (graph Qr O E) T ε τ)
    (hd : ∀ S ∈ T, ∀ x, Q.within S x ≤ 2*Qr.within S x)
    (hqp : Q.ac P) (hbp : ∀ x, 0 < cut Q A T x → 0 < P.w x)
    (hr : 0 < r) (hsmall : dropMass (cut Q A T) ≤ r^2)
    (hL : 0 ≤ L) (hc : BoundedFac H T L)
    (hq : ∀ S ∈ T, ∀ x, 0 < Q.w x → 0 < H S x) :
    W (cut Q A T) (fun x => Real.log (cut Q A T x / (P.w x * mulF H T x))) ≤
      Q.avg (fun x => Real.log (A.w x/P.w x)) -
        Q.avg (fun x => ∑ S ∈ T, Real.log (H S x)) +
        (T.card:ℝ)*(3*r+r^2*L) + r^2*ε := by
  have hcomp := compare_cut h G hp ha hd hqp (cut_nn Q A T) (cut_le Q A T)
    (fun _ hs => cut_marg Q A hs) hbp hr hsmall hL hc
  dsimp only at hcomp
  rw [Prob.avg_sub] at hcomp
  refine le_trans (W_mono (cut_nn Q A T) (g := fun x =>
    Real.log (A.w x/P.w x) - ∑ S ∈ T, Real.log (H S x)) ?_) (by linarith)
  intro x hx
  have hh := cut_field_pos (fun S hs => (hc S hs).1) hq hx
  have h1 : 0 < mulF H T x := prod_pos hh
  have h2 := hbp x hx
  have h3 := hx.trans_le (cut_le Q A T x)
  rw [Real.log_div hx.ne' (mul_pos h2 h1).ne', Real.log_mul h2.ne' h1.ne',
    Real.log_div h3.ne' h2.ne', mulF,Real.log_prod (fun S hs => (hh S hs).ne')]
  linarith [Real.log_le_log hx (cut_le Q A T x)]

lemma drop_from_tv (hc : Q.ac A) (T : Finset (Finset I))
    (h1 : ∀ S ∈ T, tv A Qr S ≤ τ) (h2 : ∀ S ∈ T, tv Q Qr S ≤ ε) :
    dropMass (cut Q A T) ≤ T.card * (τ+ε) := by
  refine (drop_bound hc T).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro S hs
  refine le_trans ?_ (add_le_add (h1 S hs) (h2 S hs))
  unfold tv
  rw [← sum_add_distrib]
  exact sum_le_sum fun x _ => by
    rw [abs_sub_comm ((Q.res S).w x)]
    exact abs_sub_le _ _ _

section General
variable {α : Type} [Fintype α]
lemma transport_id (P D : Prob α) (B H : α → ℝ)
    (hn : ∀ x, 0 ≤ B x) (hm : 0 < ∑ x, B x) {Z : ℝ} (hz : 0 < Z)
    (hw : ∀ x, D.w x = P.w x * H x / Z) (hb : ∀ x, 0 < B x → 0 < P.w x * H x) :
    let m := ∑ x, B x
    m * KL (normalized B hn hm) D =
      W B (fun x => Real.log (B x / (P.w x * H x))) + m*Real.log Z - m*Real.log m := by
  intro m
  have hmul (f : α → ℝ) : m * (normalized B hn hm).avg f = W B f := by
    rw [Prob.avg,mul_sum]
    apply sum_congr rfl
    intro x _
    change m*(B x/m*f x) = _
    have : 0 < m := hm
    field_simp
  rw [KL,hmul]
  have hc (c : ℝ) : W B (fun _ => c) = m*c := by rw [W,← sum_mul]
  rw [← hc (Real.log Z),← hc (Real.log m),← W_add,← W_sub]
  apply W_congr
  intro x hx
  have hp := hb _ ((hn x).lt_of_ne (Ne.symm hx))
  rw [hw]
  change Real.log (B x/m/(P.w x*H x/Z)) = _
  have hm' : 0 < m := hm
  rw [Real.log_div (div_ne_zero hx hm'.ne') (div_ne_zero hp.ne' hz.ne'),
    Real.log_div hx hm'.ne',Real.log_div hp.ne' hz.ne',Real.log_div hx hp.ne']
  ring

lemma shave_pinsker (P D : Prob α) (B : α → ℝ)
    (hn : ∀ x, 0 ≤ B x) (hm : 0 < ∑ x, B x) (hl : ∀ x, B x ≤ P.w x)
    (hac : (normalized B hn hm).ac D) :
    (∑ x, |P.w x-D.w x|)^2 ≤
    8*(1-∑ x, B x)^2 + 4*KL (normalized B hn hm) D := by
  let m := ∑ x, B x
  let A := normalized B hn hm
  have hm1 : m ≤ 1 := (sum_le_sum (fun x _ => hl x)).trans_eq P.total
  have ht : ∑ x, |P.w x-A.w x| ≤ 2*(1-m) := by
    calc
      _ ≤ ∑ x, (P.w x - B x + (A.w x - B x)) := by
        apply sum_le_sum
        intro x _
        have hba : B x ≤ A.w x := (le_div_iff₀ hm).mpr
          (mul_le_of_le_one_right (hn x) hm1)
        apply (abs_sub_le (P.w x) (B x) (A.w x)).trans
        rw [abs_of_nonneg (sub_nonneg.mpr (hl x)),abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr hba)]
      _ = _ := by rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,P.total,A.total];unfold m;ring
  let d := ∑ x, |A.w x-D.w x|
  have htri : (∑ x, |P.w x-D.w x|) ≤ 2*(1-m)+d := by
    refine le_trans ?_ (add_le_add ht (le_refl d))
    unfold d
    rw [← sum_add_distrib]
    exact sum_le_sum fun _ _ => abs_sub_le .. 
  have hk : d^2 ≤ 2*KL A D := pinsker hac
  refine (pow_le_pow_left₀ (by positivity) htri 2).trans ?_
  change (2 * (1-m)+d)^2 ≤ 8*(1-m)^2 + 4*KL A D
  nlinarith [sq_nonneg (2*(1-m)-d)]

end General

omit [DecidableEq I] in
lemma empty_frame (hE : E ⊆ pairs univ) : Frame ∅ E := by
  refine ⟨hE,fun e he h => ?_⟩
  have hl := card_le_card h
  rw [(mem_powersetCard.mp (hE he)).2,card_empty] at hl
  omega

private lemma entropy_loss {x : ℝ} (h : 0 < x) : -(x * Real.log x) ≤ 1-x := by
  have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at hi
  have he : x * x⁻¹ = 1 := mul_inv_cancel₀ h.ne'
  linarith [mul_le_mul_of_nonneg_left hi h.le]

private lemma calibrate_est {q u η ε m Z KL f g W : ℝ}
    (hu : 1 ≤ u) (_hq0 : 0 ≤ q) (hq : q ≤ u)
    (hη : 0 < η) (hη' : 5*u*η ≤ 1) (_he : 0 ≤ ε) (he' : ε ≤ 1)
    (hz : Z ≤ 0) (hd0 : 0 ≤ 1-m) (hd : 1-m ≤ η^2)
    (hkl : 0 ≤ KL) (hcomp : m*KL ≤ f-g+q*(3*η+η^2*0)+η^2*ε + m*Z + (1-m))
    (htv : W ≤ 8*(1-m)^2 + 4*KL) :
    let D := f-(g-(1-η)*Z)+5*u*η
    0 ≤ D ∧ W ≤ 8*η^4+8*D := by
  intro D
  have hm : (1:ℝ)/2 ≤ m := by
    have hsmall : η ≤ 1/5 := by nlinarith
    nlinarith
  have hsm : η^2 ≤ η := by
    have hsmall : η ≤ 1/5 := by nlinarith
    nlinarith
  have hp : m*Z ≤ (1-η)*Z := mul_le_mul_of_nonpos_right (by linarith) hz
  have hb : m*KL ≤ D := by
    unfold D
    nlinarith [mul_le_mul_of_nonneg_left he' (sq_nonneg η),
      mul_le_mul_of_nonneg_right hq hη.le,le_mul_of_one_le_left hη.le hu]
  have hm' : KL/2 ≤ D := by nlinarith
  refine ⟨by linarith,htv.trans ?_⟩
  have hh : (1-m)^2 ≤ η^4 := by
    rw [show η^4=(η^2)^2 by ring]
    exact pow_le_pow_left₀ hd0 hd 2
  linarith

theorem thin4_aux [Nonempty I] [Nonempty V] (E : Finset (Finset I))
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
  intro g d
  let T := scopes (∅ : Finset I) E
  let P := Prob.pi π
  let b := cut Q A T
  let m := ∑ x, b x
  have hf := empty_frame hE
  have hs : Carrier (∅ : Finset I) E T := Or.inr ⟨rfl,rfl⟩
  have hap : Approx Qr A (graph Qr ∅ E) T ε (η^3) := ha
  have hd (S : Finset I) (hS : S ∈ T) := (hq S hS).1
  have hQA : Q.ac A := hap.ac_left hs hd
  have hAP : A.ac P := by
    refine hap.ac_right hs (pi_base π) ?_
    intro S _ x hx
    rw [Prob.within_pi]
    apply prod_pos
    intro i hi
    apply Prob.ac_pos (hπr i)
    rw [← within_singleton]
    exact hx.trans_le (within_mono Qr (singleton_subset_iff.mpr hi) x)
  have hu : 1 ≤ (t+1)^2 := by nlinarith
  have ht' : (T.card:ℝ) ≤ (t+1)^2 := by
    have h : (T.card:ℝ) ≤ ((Fintype.card I : ℝ)+1)^2 := by
      exact_mod_cast hf.card_scopes
    exact h.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
  have hηs : η ≤ 1/5 := by nlinarith
  have hdrop : dropMass b ≤ η^2 := by
    refine (drop_from_tv hQA T ha.1 (fun S hS => (hq S hS).2)).trans ?_
    calc
      _ ≤ (t+1)^2*(η^3+4*η^3) := by gcongr
      _ = (5*(t+1)^2*η)*η^2 := by ring
      _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _) hη'
  have hm : 0 < m := by
    change 1-m ≤ η^2 at hdrop
    nlinarith
  have hb (x : I → V) (hx : 0 < b x) : 0 < P.w x :=
    Prob.ac_pos hAP (hx.trans_le (cut_le _ _ _ _))
  have hprod (x : I → V) (hx : 0 < b x) : 0 < P.w x * mulF H T x := by
    refine mul_pos (hb _ hx) (prod_pos ?_)
    exact cut_field_pos (fun S hS => (hh S hS).1) (fun S hS => (hh S hS).2.2) hx
  have hbw : (normalized b (cut_nn Q A T) hm).ac W := by
    intro x hx
    by_cases he : b x = 0
    · simp [normalized,he]
    have hbp : 0 < b x := (cut_nn Q A T x).lt_of_ne (Ne.symm he)
    exact ((div_pos (hprod x hbp) hz).ne' ((hw x).symm.trans hx)).elim
  have hcap : BoundedFac H T 0 := by
    intro S hS
    rw [Real.exp_zero]
    exact ⟨(hh _ hS).1,(hh _ hS).2.1⟩
  have heZ : Real.log Z ≤ 0 := by
    apply Real.log_nonpos hz.le
    rw [hz']
    exact Prob.avg_le _ fun x => prod_le_one₀ (fun i hi => ((hh i hi).2.1 x).1)
      (fun i hi => ((hh i hi).2.1 x).2)
  have hbnd := cut_upper hs hf (pi_base π) hap hd hπ hb hη hdrop le_rfl hcap
    (fun S hS => (hh S hS).2.2)
  have hcost := (transport_id P W b (mulF H T) (cut_nn Q A T) hm hz hw hprod).trans_le
    (show _ ≤ _ from add_le_add (add_le_add hbnd (le_refl (m*Real.log Z))) (entropy_loss hm))
  have hv := shave_pinsker A W b (cut_nn Q A T) hm (cut_le Q A T) hbw
  refine ⟨hQA,hAP,?_⟩
  exact calibrate_est hu (Nat.cast_nonneg _) ht' hη hη' he he' heZ
    (drop_nn Q A T) hdrop (KL_nonneg hbw) hcost hv

end R3.Fitting

end

/-! Projection bounds from pointwise optimality. The entropy form avoids
products of fractional powers at points outside the original support. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3
open Params Opt

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : OptProblem I V} {p k : ℕ}

theorem Opt.edge_card (A : OptProblem I V) (h : A.Good) :
    (A.edges.card : ℝ) ≤ (A.t:ℝ)^2 := by
  have he : A.edges ⊆ (univ ×ˢ univ : Finset (I × I)).image (fun z => {z.1,z.2}) := by
    intro e hx
    have hk := (mem_powersetCard.mp (mem_filter.mp hx).1).2
    obtain ⟨i,j,_,rfl⟩ := Finset.card_eq_two.mp hk
    exact mem_image.mpr ⟨(i,j), by simp,rfl⟩
  have hc := (card_le_card he).trans card_image_le
  rw [card_product,card_univ] at hc
  have hs : Fintype.card I ≤ A.t := Nat.le_of_lt h.size
  rw [sq]
  exact_mod_cast hc.trans (Nat.mul_le_mul hs hs)

theorem Opt.edge_cases (A : OptProblem I V) {e : Finset I} (he : e ∈ A.edges) :
    e ∈ pairs A.old ∨ ∃ i ∈ A.old, ∃ j ∈ A.future, e = {i,j} := by
  obtain ⟨h₁,h₂⟩ := mem_filter.mp he
  have hh := (mem_powersetCard.mp h₁).2
  obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hh
  by_cases hi : i ∈ A.future
  · have hj : j ∉ A.future := by
      intro hj
      have hs : ({i,j} : Finset I) ⊆ A.future := insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩
      unfold OptProblem.allowed at h₂
      rw [inter_eq_left.mpr hs] at h₂
      simp [hij] at h₂
    exact Or.inr ⟨j,by simp [OptProblem.old,hj],i,hi,pair_comm _ _⟩
  by_cases hj : j ∈ A.future
  · exact Or.inr ⟨i,by simp [OptProblem.old,hi],j,hj,rfl⟩
  exact Or.inl (mem_powersetCard.mpr ⟨by simp [insert_subset_iff,OptProblem.old,hi,hj],by simp [hij]⟩)

theorem Opt.log_near {a : ℝ} (ha : 0 ≤ a) (hb : a < 1/10) :
    -Real.log (1-a) ≤ 2*a := by
  have ht : 0 < 1-a := by linarith
  have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
  rw [Real.log_inv] at hh
  refine hh.trans ?_
  rw [sub_le_iff_le_add,inv_eq_one_div,div_le_iff₀ ht]
  nlinarith

private theorem proj_kl {P : Prob (I → V)} (x : I → V)
    (S : Finset I) (hx : P.ac (Prob.pi A.π)) (Q : Prob (I → V)) (hQ : P.ac Q)
    (hc : ∀ y, 0 < P.w y → ∀ i ∈ S, y i = x i) (i : I) (hi : i ∈ S) :
    -Real.log ((A.π i).w (x i)) ≤ KL (P.marg i) (A.π i) ∧
    -Real.log ((Q.marg i).w (x i)) ≤ KL (P.marg i) (Q.marg i) := by
  have hk (a : V) (ha : 0 < (P.marg i).w a) : a = x i := by
    by_contra hn
    rw [Prob.marg,Prob.map_w,Prob.mass,Prob.avg] at ha
    apply ha.ne'
    apply sum_eq_zero
    intro y _
    rcases (P.nn y).eq_or_lt with hy|hy
    · rw [← hy,zero_mul]
    · simp [hc y hy i hi,Ne.symm hn]
  have hm (R : Prob V) : R.mass (fun a => a = x i) = R.w (x i) := by
    simp [Prob.mass, Prob.avg,mul_ite]
  exact ⟨by simpa only [hm] using (event_cost (ac_marg hx i) hk).2,
    by simpa only [hm,Prob.marg] using (event_cost (Prob.ac_map hQ (fun y => y i)) hk).2⟩

namespace OptResult
variable (Z : OptResult A)

theorem bound_cost (hs : OptScaled p k Z) (b : OptBudget p k Z) :
    Z.E + A.maxCharge + 2*(A.t:ℝ)^2*A.ω + 2*A.η ≤ optInitial p k := by
  have hm (e : Finset I) (he : e ∈ A.edges) : A.L e ≤ oldCap p := by
    rcases edge_cases A he with ho|⟨i,hi,j,hj,rfl⟩
    · exact (hs.old _ ho).le
    · exact (hs.arm _ hi _ hj).trans b.old_big
  have hu : A.maxCharge ≤ (A.t:ℝ)^2 * oldCap p := by
    calc
      _ ≤ ∑ _e ∈ A.edges, oldCap p := by
        apply sum_le_sum
        intro e he
        exact (mul_le_of_le_one_left (Z.good.caps e he)
          ((Z.good.c_le e).trans (by linarith [Z.good.beta.2]))).trans (hm e he)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (edge_card A Z.good) (sc_pos _ _).le
  have hω := b.omega
  unfold OptProblem.u₀ at hω
  unfold optInitial
  rw [← hs.sz]
  linarith only [hu,hω,Z.good.eta.2,hs.cost]

private theorem side_nn {P : Prob (I → V)} (h : P.ac Z.Q) (i : I) :
    0 ≤ A.α i * KL (P.marg i) (A.π i) +
      (A.β-A.α i)*KL (P.marg i) (Z.Q.marg i) :=
  by exact add_nonneg (mul_nonneg (Z.good.small i).1.le (KL_nonneg (ac_marg (ac_trans h Z.ac) i)))
       (mul_nonneg (by linarith [Z.good.beta.1,(Z.good.small i).2]) (KL_nonneg (Prob.ac_map h _)))

theorem event_upper (hs : OptScaled p k Z) (b : OptBudget p k Z)
    (U : (I → V) → Prop) :
    Z.Q.mass U ≤ Real.exp (sc p 400)*(Z.W.mass U)^(1-A.β) := by
  have hb : 0 ≤ 1-A.β := by linarith [Z.good.beta.2]
  rcases (Z.Q.mass_nonneg U).eq_or_lt with hz|hq
  · rw [← hz]
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (Z.W.mass_nonneg _) _)
  have hw := event_cost (ac_trans (res_ac hq) Z.ac_W) (U:=U) (fun x hx => res_pos hx)
  have hkl := Z.kl_control (res_ac hq)
  rw [res_entropy] at hkl
  have hu : optInitial p k ≤ sc p 400 := by
    have : A.β * cap p ≤ cap p :=
      mul_le_of_le_one_left (sc_pos _ _).le (by linarith [Z.good.beta.2])
    change optInitial p k ≤ cap p
    linarith only [this,b.cap_margin,Z.good.beta.1]
  rw [← Real.log_le_log_iff hq (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hw.1 _)),
    Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hw.1 _).ne', Real.log_exp,
    Real.log_rpow hw.1]
  have ht := (le_add_of_nonneg_right (sum_nonneg fun i _ => Z.side_nn (res_ac hq) i)).trans hkl
  linarith only [mul_le_mul_of_nonneg_left hw.2 hb,ht,Z.bound_cost hs b,hu,Z.good.eta.1]

theorem density (hs : OptScaled p k Z) (b : OptBudget p k Z)
    (S : Finset I) (hS : S ∈ A.scopes) (x : I → V) (hx : 0 < Z.Q.within S x) :
    A.β * Real.log (Z.Q.within S x) -
      ∑ i ∈ S, (A.α i * Real.log ((A.π i).w (x i)) +
        (A.β-A.α i)*Real.log ((Z.Q.marg i).w (x i))) ≤ optInitial p k := by
  let U := fun y : I → V => ∀ i ∈ S, y i = x i
  have hq : 0 < Z.Q.mass U := hx
  let P := restricted Z.Q U hq
  have hp : P.ac Z.Q := res_ac hq
  have hb : 0 ≤ 1-A.β := by linarith [Z.good.beta.2]
  have hw := event_cost (ac_trans hp Z.ac_W) (U:=U) (fun _ hz => res_pos hz)
  have h₁ : Real.log (Z.W.mass U) ≤ Real.log (Z.Q.mass U) + 2*A.η := by
    have hr : 0 < 1-A.η := by linarith [Z.good.eta.2]
    have ht := Real.log_le_log (mul_pos hr hw.1) (Z.dual_within S hS x)
    rw [Real.log_mul hr.ne' hw.1.ne'] at ht
    change _ ≤ Real.log (Z.Q.mass U) at ht
    linarith [log_near Z.good.eta.1.le Z.good.eta.2]
  have hh : -(∑ i ∈ S, (A.α i * Real.log ((A.π i).w (x i)) +
      (A.β-A.α i)*Real.log ((Z.Q.marg i).w (x i)))) ≤
      ∑ i, (A.α i * KL (P.marg i) (A.π i) +
      (A.β-A.α i)*KL (P.marg i) (Z.Q.marg i)) := by
    rw [← sum_neg_distrib]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun i _ _ => Z.side_nn hp i))
    apply sum_le_sum
    intro i hi
    have ht := proj_kl (A:=A) x S (ac_trans hp Z.ac) Z.Q hp (fun _ hy => res_pos hy) i hi
    rw [neg_add,← mul_neg,← mul_neg]
    exact add_le_add (mul_le_mul_of_nonneg_left ht.1 (Z.good.small i).1.le)
      (mul_le_mul_of_nonneg_left ht.2 (by linarith [Z.good.beta.1,(Z.good.small i).2]))
  have hkl := Z.kl_control hp
  change _ ≤ KL (restricted Z.Q U hq) Z.Q + _ + _ + _ at hkl
  rw [res_entropy] at hkl
  change A.β * Real.log (Z.Q.mass U) - _ ≤ _
  have hv : 0 ≤ A.β*A.η := mul_nonneg Z.good.beta.1.le Z.good.eta.1.le
  linarith only [hh,hkl,hv,mul_le_mul_of_nonneg_left h₁ hb,
    mul_le_mul_of_nonneg_left hw.2 hb,Z.bound_cost hs b]

end OptResult
end R3

end

/-! A direct entropy bound for one path, specializing §§3 and 5 of
the manuscript submitted by Ryan Alweiss, Hexagon 2612.02598v2.
The prior ratios stay in the reference measure, not the fitted field. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Fitting
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {O : Finset I} {E T : Finset (Finset I)}
  {Q A P P₀ : Prob (I → V)} {G : Fac I V} {ε τ L w r : ℝ}
  {F u : (I → V) → ℝ}

lemma path_pos (hw : 0 < w) (hd : ∀ x, w * Q.w x ≤ u x * P.w x)
    (hf : ∀ x, 0 < P.w x → 0 < F x)
    (hc : BoundedFac G T L)
    (he : ∀ x, F x * u x = P₀.w x * mulF G T x)
    (x : I → V) (hx : 0 < Q.w x) :
    0 < P.w x ∧ 0 < u x ∧ 0 < F x ∧ 0 < P₀.w x ∧ ∀ S ∈ T, 0 < G S x := by
  have h := (mul_pos hw hx).trans_le (hd x)
  have hu := pos_of_mul_pos_left h (P.nn x)
  have hp := pos_of_mul_pos_right h hu.le
  have ht := hf x hp
  have hgp := (mul_pos ht hu).trans_eq (he x)
  refine ⟨hp,hu,ht,(P₀.nn x).lt_of_ne (Ne.symm (left_ne_zero_of_mul hgp.ne')),?_⟩
  intro S hs
  have hn : mulF G T x ≠ 0 := right_ne_zero_of_mul hgp.ne'
  exact ((hc S hs).2 x).1.lt_of_ne (Ne.symm (prod_ne_zero_iff.mp hn S hs))

lemma path_low {α : Type} [Fintype α] (B H : α → ℝ)
    (hb : ∀ x, 0 ≤ B x) (hh : ∀ x, 0 ≤ H x)
    (hp : ∀ x, 0 < B x → 0 < H x) (hw : 0 < w) :
    (∑ x, B x) - (∑ x, H x)/w ≤
      W B (fun x => Real.log (B x / H x)) + (∑ x, B x)*Real.log w := by
  rw [W,Finset.sum_div,← sum_sub_distrib,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rcases (hb x).eq_or_lt with hz|hx
  · rw [← hz,zero_mul,zero_mul,zero_add,zero_sub]
    exact neg_nonpos.mpr (div_nonneg (hh _) hw.le)
  have hhx := hp x hx
  have ht := Real.log_le_sub_one_of_pos (show 0 < H x / w / B x by positivity)
  rw [Real.log_div (by positivity) hx.ne',Real.log_div hhx.ne' hw.ne'] at ht
  have h := mul_le_mul_of_nonneg_right ht hx.le
  rw [sub_mul (H x / w / B x),div_mul_cancel₀ _ hx.ne',one_mul] at h
  rw [Real.log_div hx.ne' hhx.ne']
  linarith

lemma path_scalar {q t a b p u w : ℝ}
    (hq : 0 < q) (ht : 0 < t) (ha : 0 < a) (hb : 0 < b) (hp : 0 < p)
    (hu : 0 < u) (hw : 0 < w)
    (hd : w*q ≤ u*p) (hV : a ≤ t*Real.exp ε) :
    Real.log (q/t) ≤ Real.log (p/b)-Real.log w+ε-Real.log (a/(b*u)) := by
  have h1 := Real.log_le_log (mul_pos hw hq) hd
  rw [Real.log_mul hw.ne' hq.ne',Real.log_mul hu.ne' hp.ne'] at h1
  have h2 := Real.log_le_log ha hV
  rw [Real.log_mul ht.ne' (Real.exp_pos _).ne',Real.log_exp] at h2
  rw [Real.log_div hq.ne' ht.ne',Real.log_div hp.ne' hb.ne',
    Real.log_div ha.ne' (mul_pos hb hu).ne',Real.log_mul hb.ne' hu.ne']
  linarith

lemma path_high (hs : Carrier O E T)
    (ha : Approx Q A (graph Q O E) T ε τ)
    (hw : 0 < w) (hd : ∀ x, w * Q.w x ≤ u x * P.w x)
    (hf : ∀ x, 0 < P.w x → 0 < F x) (hc : BoundedFac G T L)
    (he : ∀ x, F x * u x = P₀.w x * mulF G T x) :
    Q.avg (fun x => Real.log (Q.w x / graph Q O E x)) ≤
      Q.avg (fun x => Real.log (P.w x / F x)) - Real.log w + ε -
      (Q.avg (fun x => Real.log (A.w x / P₀.w x)) -
        Q.avg (fun x => ∑ S ∈ T, Real.log (G S x))) := by
  obtain ⟨_,v,b,hv,hb,hA⟩ := ha
  rw [← Q.avg_const (Real.log w),← Q.avg_const ε,← Prob.avg_sub,
    ← Prob.avg_add,← Prob.avg_sub,← Prob.avg_sub]
  apply Q.avg_mono_w
  intro x hx
  obtain ⟨hp,hu,hF,hp₀,hG⟩ := path_pos hw hd hf hc he x hx
  have hval := hs.graph_pos (fun S _ => Q.within_pos S hx)
  have hpos : 0 < A.w x := (hA x).symm ▸ mul_pos hval (Real.exp_pos _)
  have hbd : A.w x ≤ graph Q O E x * Real.exp ε := by
    rw [hA]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      ((sum_le_sum (fun S hS => (le_abs_self _).trans ((hv S hS).2.2 x))).trans hb)) hval.le
  have hgprod : 0 < mulF G T x := prod_pos hG
  have hlog : Real.log (A.w x/P₀.w x) - (∑ S ∈ T, Real.log (G S x)) =
      Real.log (A.w x/(F x*u x)) := by
    rw [he,Real.log_div hpos.ne' (mul_pos hp₀ hgprod).ne',
      Real.log_mul hp₀.ne' hgprod.ne',Real.log_div hpos.ne' hp₀.ne',mulF,
      Real.log_prod (fun S hS => (hG S hS).ne')]
    ring
  rw [hlog]
  exact path_scalar hx hval hpos hF hp hu hw (hd x) hbd

lemma path_compare [Nonempty V] (h : Carrier O E T) (Gf : Frame O E)
    (ha : Approx Q A (graph Q O E) T ε τ)
    (hbase : ∀ x, P₀.w x = base P₀ O x)
    (hw : 0 < w) (hw' : w ≤ 1) (hd : ∀ x, w * Q.w x ≤ u x * P.w x)
    (hf : ∀ x, 0 < P.w x → 0 < F x) (hL : 0 ≤ L) (hc : BoundedFac G T L)
    (he : ∀ x, F x * u x = P₀.w x * mulF G T x)
    (hr : 0 < r) (hsmall : (T.card:ℝ) * τ ≤ r^2) :
    Q.avg (fun x => Real.log (Q.w x / graph Q O E x)) ≤
      Q.avg (fun x => Real.log (P.w x / F x)) +
      (∑ x, F x * u x)/w - 1 +
      (ε + r^2*(1+Real.log (1/w)) + (T.card:ℝ)*(3*r+r^2*L) + r^2*ε) := by
  have hpos := path_pos hw hd hf hc he
  have hqp : Q.ac P₀ := by
    intro x h0
    exact (Q.nn x).eq_or_lt.resolve_right (fun hx => (hpos x hx).2.2.2.1.ne' h0) |>.symm
  have hac := ha.ac_right h hbase (fun S _ x hx => by
    rw [Prob.within_res] at hx ⊢
    exact Prob.ac_pos (Prob.ac_res hqp _) hx)
  have hdup (S : Finset I) (_ : S ∈ T) (x : I → V) :
      Q.within S x ≤ 2*Q.within S x := by linarith [within_nn Q S x]
  have hqa := ha.ac_left h hdup
  let b := cut Q A T
  have hb (x : I → V) (hx : 0 < b x) : 0 < P₀.w x :=
    Prob.ac_pos hac (hx.trans_le (cut_le _ _ _ _))
  have hd' : dropMass b ≤ r^2 := by
    refine (drop_from_tv hqa T ha.1 (ε := 0) ?_).trans ?_
    · intro S _
      simp [tv]
    · simpa using hsmall
  have hgh (S : Finset I) (hs : S ∈ T) (x : I → V) (hx : 0 < Q.w x) :
      0 < G S x := (hpos x hx).2.2.2.2 S hs
  have hc' := cut_upper h Gf hbase ha hdup hqp hb hr hd' hL hc hgh
  have hl := path_low b (fun x => P₀.w x * mulF G T x) (cut_nn Q A T)
    (fun x => mul_nonneg (P₀.nn _) (prod_nonneg (fun S hs => ((hc S hs).2 x).1)))
    (fun x hx => mul_pos (hb x hx) (prod_pos
      (cut_field_pos (fun S hs => (hc S hs).1) hgh hx))) hw
  have hh := path_high h ha hw hd hf hc he
  have hlog := Real.log_nonpos hw.le hw'
  have hmul := mul_le_mul_of_nonneg_right hd' (by linarith : 0 ≤ 1 - Real.log w)
  rw [one_div,Real.log_inv]
  rw [show (∑ x, F x*u x) = ∑ x, P₀.w x * mulF G T x from sum_congr rfl fun x _ => he x]
  unfold dropMass at hmul
  unfold b at hl hmul
  linarith

end R3.Fitting

end

/-! A two-parameter budget for fitting. Multiplier tolerances involve
only the small parameter m. The large parameter M absorbs the log caps
and the requested precision of the marginals. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Fitting
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]

structure Scale (m M : ℝ) : Prop where
  big : 100 ≤ m
  far : m^500 ≤ M

structure Setup (Q : Prob (I → V)) (O : Finset I) (E : Finset (Finset I))
    (m M : ℝ) : Prop extends Scale m M, Frame O E where
  size : (Fintype.card I : ℝ) ≤ m
  kind : O = ∅ ∨ (univ \ O).card = 1
  kc : BoundedFac (kernel Q) (insert O (E ∪ pairs O)) M
  ku : ∀ e ∈ E ∪ pairs O, KU Q.marg (kernel Q) e (1+(m^200)⁻¹) (M^200)

abbrev Ready (Q : Prob (I → V)) (O : Finset I) (E : Finset (Finset I)) (m M : ℝ) :=
  Flat Q (graph Q O E) (roots O E) ((m^24)⁻¹) (Real.exp (-(M^6))) (Real.exp (M^4))

variable {O : Finset I} {E : Finset (Finset I)} {Q : Prob (I → V)}
  {m M : ℝ}

lemma Scale.mp (s : Scale m M) : 0 < m := by linarith [s.big]
lemma Scale.mo (s : Scale m M) : 1 ≤ m := by linarith [s.big]
lemma Scale.mM (s : Scale m M) : m ≤ M := by
  exact (le_self_pow₀ s.mo (by decide : (500 : ℕ) ≠ 0)).trans s.far
lemma Scale.Mp (s : Scale m M) : 0 < M := s.mp.trans_le s.mM
lemma Scale.Mo (s : Scale m M) : 1 ≤ M := s.mo.trans s.mM
lemma Scale.pw {i : ℕ} (s : Scale m M) (hi : i ≤ 500) : m^i ≤ M :=
  (pow_le_pow_right₀ s.mo hi).trans s.far

lemma Scale.small_pow (s : Scale m M) {i j : ℕ} (hij : i < j) {c : ℝ}
    (hc : c ≤ 100) : c*m^i ≤ m^j := by
  calc
    _ ≤ m*m^i := mul_le_mul_of_nonneg_right (hc.trans s.big) (pow_nonneg s.mp.le _)
    _ = m^(i+1) := (pow_succ' _ _).symm
    _ ≤ _ := pow_le_pow_right₀ s.mo hij

lemma Scale.large_pow (s : Scale m M) {i j : ℕ} (hij : i < j) {c : ℝ}
    (hc : c ≤ 100) : c*M^i ≤ M^j := by
  calc
    _ ≤ M*M^i := mul_le_mul_of_nonneg_right ((hc.trans s.big).trans s.mM)
      (pow_nonneg s.Mp.le _)
    _ = M^(i+1) := (pow_succ' _ _).symm
    _ ≤ _ := pow_le_pow_right₀ s.Mo hij

lemma Setup.edge_count (h : Setup Q O E m M) : (E.card:ℝ) ≤ m^2 := by
  have h' : (E.card:ℝ) ≤ (Fintype.card I:ℝ)^2 := by exact_mod_cast h.toFrame.card_edge
  exact h'.trans (pow_le_pow_left₀ (by positivity) h.size _)

lemma Setup.root_count (h : Setup Q O E m M) : ((roots O E).card:ℝ) ≤ m^3 := by
  have h' : ((roots O E).card:ℝ) ≤ 2 + (Fintype.card I:ℝ)+(Fintype.card I:ℝ)^2 :=
    by exact_mod_cast h.toFrame.card_roots
  have h2 := pow_le_pow_left₀ (by positivity) h.size 2
  have hm := h.toScale.small_pow (by decide : 2 < 3) (by norm_num : (4:ℝ) ≤ 100)
  nlinarith [h.size,h.big]

lemma Setup.budget_count (h : Setup Q O E m M) :
    1 + 2 * (Fintype.card I:ℝ) + 4 * (E.card:ℝ) ≤ m^3 := by
  have hm := h.toScale.small_pow (by decide : 2 < 3) (by norm_num : (10:ℝ) ≤ 100)
  nlinarith [h.size,h.big,h.edge_count]

lemma Scale.coeff (s : Scale m M) :
    (m^3+1)*(m^24)⁻¹ + 2*(m^3*(m^15)⁻¹)^2 ≤ (m^15)⁻¹/(20*m^3) := by
  have hp := s.mp
  have ha := s.small_pow (by decide : 3 < 6) (by norm_num : (80:ℝ) ≤ 100)
  have hb := one_le_pow₀ s.mo (n := 3)
  calc
    _ = (m^3+3)/m^24 := by field_simp;ring
    _ ≤ _ := by
      rw [show (m^15)⁻¹/(20*m^3) = m^6 / (20*m^24) by field_simp]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      exact le_trans (le_of_eq (show (m^3+3)*(20*m^24) = 20*(m^3+3)*m^24 by ring))
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

lemma Setup.precision (h : Setup Q O E m M) :
    Precision (roots O E) ((m^15)⁻¹) (m^3) ((m^24)⁻¹)
      (Real.exp (-(M^6))) (Real.exp (M^4)) := by
  have hm := h.toScale.mo
  have hp := h.toScale.mp
  exact ⟨one_le_pow₀ hm, h.root_count, by positivity,
    by rw [← div_eq_mul_inv];exact (div_le_one (by positivity)).mpr
          (pow_le_pow_right₀ hm (by decide)),
    by positivity,inv_le_one_of_one_le₀ (one_le_pow₀ hm),by positivity,
    Real.one_le_exp_iff.mpr (by positivity),h.toScale.coeff⟩

lemma Scale.norm_error (s : Scale m M) :
    2*(18*m^3*(m^3+2)*Real.exp (-(M^6))/(m^15)⁻¹) ≤ Real.exp (-(8*M)) := by
  have hp := s.mp
  have h1 : 36*m^3*(m^3+2)*m^15 ≤ M := by
    have h2 : m^3+2 ≤ 2*m^3 := by linarith [s.big,le_self_pow₀ s.mo (by decide : (3:ℕ) ≠ 0)]
    calc
      _ ≤ 36*m^3*(2*m^3)*m^15 := by gcongr
      _ = 72*m^21 := by ring
      _ ≤ _ := (s.small_pow (by decide : 21 < 500) (by norm_num : (72:ℝ) ≤ 100)).trans s.far
  have h2 : 9*M ≤ M^6 := by
    simpa using s.large_pow (by decide : 1 < 6) (by norm_num : (9:ℝ) ≤ 100)
  calc
    _ = (36*m^3*(m^3+2)*m^15)*Real.exp (-(M^6)) := by rw [div_inv_eq_mul];ring
    _ ≤ Real.exp M * Real.exp (-(M^6)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact h1.trans (by linarith [Real.add_one_le_exp M])
    _ ≤ _ := by rw [← Real.exp_add];exact Real.exp_le_exp.mpr (by linarith)

lemma Scale.exp_small (s : Scale m M) :
    Real.exp (-(8*M)) ≤ 1/(2*m) := by
  have hp := s.mp
  rw [Real.exp_neg,← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  linarith [s.mM,Real.add_one_le_exp (8*M)]

lemma Setup.output [Nonempty V] (h : Setup Q O E m M) (hf : Ready Q O E m M) :
    ∃ A, Approx Q A (graph Q O E) (roots O E) m⁻¹ (Real.exp (-(8*M))) := by
  have hp := h.toScale.mp
  have he := h.toScale.norm_error
  have hb := h.toScale.exp_small
  have ha : 1/(2*m) ≤ 1 := by rw [div_le_one (by positivity)];linarith [h.big]
  have hs : m^3*(m^15)⁻¹ ≤ 1/(2*m) := by
    rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [h.toScale.small_pow (by decide : 4 < 15) (by norm_num : (2:ℝ) ≤ 100)]
  refine hf.normalize h.toFrame h.precision h.budget_count (by linarith) ?_ he
  have heq : m⁻¹ = 2*(1/(2*m)) := by field_simp
  linarith

end R3.Fitting

end
