import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part36AbsoluteEntry
import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part35Reach
-- SPDX-License-Identifier: Apache-2.0

-- ResidueLabels
namespace ShiftFactor.Palette
open Polynomial Finset Box
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] {T : Palette K}
  {A B D E G : Finset T.P} {L M : Finset T.Color} {p q : T.P} {i j : T.Color} {k l : ℕ}

open scoped BigOperators
variable [DecidableEq K]

lemma insert_random (hp : p ∉ D) (hd : T.deg (insert p D) ≤ k) (z : Point K) (a : T.Labels) :
    (𝔼 b ∈ slideSpace K k, 𝔼 x, flag (insert p D) a (T.draw (z+b) x)) =
    chance T.Line p * 𝔼 b ∈ slideSpace K k, 𝔼 x, flag D a (T.draw (z+b) x) := by
  choose W hw hc using local_moves hp hd
  let M (b : Point K) (x : T.Labels) := flag (insert p D) a (T.draw (z+b) x)
  have he (v) : (𝔼 b ∈ slideSpace K k, 𝔼 x, 𝔼 r, M (b+W v) (Function.update x p r)) =
      𝔼 b ∈ slideSpace K k, 𝔼 x, M b x := by
    simp only [←resample p]
    exact space_shift (hw v) (fun b => 𝔼 x, M b x)
  have ht := expect_congr (s:=univ) rfl (fun v _ => he v)
  rw [Fintype.expect_const,expect_comm] at ht
  refine ht.symm.trans ?_
  rw [mul_expect]
  refine expect_congr rfl fun b _ => ?_
  rw [expect_comm,mul_expect]
  refine expect_congr rfl fun x _ => ?_
  simp only [M,←add_assoc]
  exact averaged_move hp (z+b) x a W hc

lemma flag_uniform (hd : T.deg D ≤ k) (z : Point K) (a : T.Labels) :
    (𝔼 b ∈ slideSpace K k, 𝔼 x, flag D a (T.draw (z+b) x))=prob T.Line D := by
  induction D using Finset.induction_on with
  | empty =>
    have h : (slideSpace K k).Nonempty := ⟨_,space_zero K k⟩
    simp [prob,h]
  | @insert p D hp ih =>
    have hb : T.deg D ≤ k := by
      rw [deg_eq,sum_insert hp] at hd
      rw [deg_eq]
      omega
    rw [insert_random hp hd,ih hb]
    exact (prod_insert hp).symm

lemma draw_uniform (hk : l*T.high ≤ k) {f : T.Labels → ℝ} (hf : Sparse ∅ l f)
    (z : Point K) :
    (𝔼 b ∈ slideSpace K k, 𝔼 x, f (T.draw (z+b) x))=𝔼 x, f x := by
  induction hf with
  | atom D a _ hd =>
    rw [avg_flag]
    exact flag_uniform ((T.deg_le D).trans ((Nat.mul_le_mul_right _ hd).trans hk)) z a
  | add _ _ ih jh => simp only [expect_add_distrib,ih,jh]
  | scale c _ ih => simp only [←mul_expect,ih]
  | const c =>
    have h : (slideSpace K k).Nonempty := ⟨_,space_zero K k⟩
    simp [h]

end
end ShiftFactor.Palette

-- Pressure
namespace ShiftFactor.Arena
open Polynomial Finset Box
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {T : Palette K}
  {a : Arena T} {f : Frame K} {x y z : T.Node} {G D A B E : Finset T.P} {p : T.P}

def pressure (a : Arena T) (f : Frame K) (x : T.Node) (θ : T.Labels) :=
  ∑ y ∈ a.base f, |a.entry x y| * gates x.2 y.2 (T.label x.1) (T.label y.1) θ

def fault (a : Arena T) (f : Frame K) (G : Finset T.P) (θ : T.Labels) :=
  weigh (¬a.good f (rooted G)) 1 * a.pressure f (rooted G) θ

def survival (a : Arena T) (f : Frame K) (G : Finset T.P) :=
  (a.board f).column (rooted G) a.steps

lemma pressure_nonneg (a : Arena T) (f : Frame K) (x : T.Node) (θ : T.Labels) :
    0 ≤ a.pressure f x θ :=
  sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _)
    (mul_nonneg (flag_nonneg ..) (flag_nonneg ..))

lemma fault_nonneg (a : Arena T) (f : Frame K) (G : Finset T.P) (θ : T.Labels) :
    0 ≤ a.fault f G θ :=
  mul_nonneg (weigh_nonneg _ zero_le_one) (a.pressure_nonneg ..)

lemma survival_nonneg (a : Arena T) (f : Frame K) (G : Finset T.P) (θ : T.Labels) :
    0 ≤ a.survival f G θ := Board.column_nonneg ..

lemma pressure_mean (hx : a.basic f x) :
    𝔼 θ, a.pressure f x θ ≤ a.cold * T.fuel x.2 := by
  unfold pressure
  rw [expect_sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (hx.cold_bound (S:=a.base f) (fun _ h => mem_base.mp h)) (T.fuel_pos _).le)
  rw [sum_mul]
  refine sum_le_sum fun y _ => ?_
  rw [←mul_expect,gate_avg,mul_assoc,mul_comm (T.fuel _)]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (mul_le_of_le_one_left (mul_nonneg (prob_pos _ _).le (prob_pos _ _).le)
    (flag_le_one ..)).trans ?_
  exact mul_le_mul (T.prob_le _) (T.prob_le _) (prob_pos _ _).le (T.fuel_pos _).le

lemma fault_mean (hg : a.outer G) (f : Frame K) :
    𝔼 θ, a.fault f G θ ≤ weigh (¬a.good f (rooted G)) 1*(a.cold * T.fuel G) := by
  unfold fault
  rw [←mul_expect]
  exact mul_le_mul_of_nonneg_left (pressure_mean (base_root f hg)) (weigh_nonneg _ zero_le_one)

end
end ShiftFactor.Arena

-- Observable
namespace ShiftFactor.Arena
open Polynomial Finset Box
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {T : Palette K}
  {a : Arena T} {f : Frame K} {x y z : T.Node} {G D A B E : Finset T.P} {p : T.P}

structure Observable (a : Arena T) (F : Frame K → T.Labels → ℝ) : Prop where
  sparse : ∀ f, Sparse ∅ a.columnSize (F f)
  same : ∀ {f g : Frame K}, f.Nearby g a.reach → F f=F g

lemma observable_survival (hw : a.Window) (G : Finset T.P) :
    a.Observable (fun f => a.survival f G) := by
  refine ⟨fun f => a.column_sparse f _ _,fun h => ?_⟩
  rw [survival,survival,hw.stable_board h]

omit [DecidableEq K] in
lemma Window.num_small (hw : a.Window) : a.num+a.num ≤ a.columnSize := by
  have h1 : a.num ≤ a.reach := Nat.le_mul_of_pos_right _ hw.upper
  have h2 : a.steps ≤ T.u*a.steps := Nat.le_mul_of_pos_left _ hw.count
  have h3 := a.steps_lower
  rw [columnSize]
  omega

lemma sparse_pressure (hw : a.Window) (hx : a.outer x.2) (f : Frame K) :
    Sparse ∅ a.columnSize (a.pressure f x) := by
  refine Sparse.mono (G:=∅) ?_ (Subset.refl ∅) hw.num_small
  unfold pressure
  refine Sparse.sum fun y hy => .scale _ ?_
  have he := (mem_base.mp hy).2.1
  exact Sparse.mul (.atom x.2 (T.label x.1) (disjoint_empty_right _) hx.card.le)
    (.atom y.2 (T.label y.1) (disjoint_empty_right _) he.card.le)

lemma observable_fault (hw : a.Window) (hg : a.outer G) :
    a.Observable (fun f => a.fault f G) := by
  refine ⟨fun f => .scale _ (sparse_pressure (x:=rooted G) hw hg f),?_⟩
  intro f g h
  have he := hw.stable_test h (base_root f hg)
  funext θ
  simp only [fault,he,pressure,hw.stable_base h]

end
end ShiftFactor.Arena

-- Tiles
namespace ShiftFactor
open Polynomial Finset Palette
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {u v : Point K}
  {m j l : ℕ} {g : K[X]}

def tiles (K : Type) [Field K] [Fintype K] [DecidableEq K] (m : ℕ) :=
  monics K m ×ˢ ball K m

lemma tiles_card (K : Type) [Field K] [Fintype K] [DecidableEq K] (m : ℕ) :
    (tiles K m).card=Fintype.card K^(m+m) := by
  rw [tiles,card_product,monics_card,ball_card,pow_add]

lemma tiles_nonempty (K : Type) [Field K] [Fintype K] [DecidableEq K] (m : ℕ) :
    (tiles K m).Nonempty := card_pos.mp (by rw [tiles_card];positivity)

lemma tiles_move (hu : u ∈ tiles K m) (hv : v ∈ slideSpace K j) (hj : j ≤ m) :
    u+v ∈ tiles K m := by
  obtain ⟨h1,h2⟩ := mem_product.mp hu
  obtain ⟨h3,h4⟩ := mem_product.mp hv
  exact mem_product.mpr ⟨monic_ball h1 (ball_mono h3 hj),ball_add h2 (ball_mono h4 hj)⟩

lemma tiles_expect (hv : v ∈ slideSpace K j) (hj : j ≤ m) (F : Point K → ℝ) :
    (𝔼 u ∈ tiles K m, F (u+v))=𝔼 u ∈ tiles K m, F u := by
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card]
  congr 1
  refine sum_bij (fun u _ => u+v) (fun _ h => tiles_move h hv hj)
    (fun _ _ _ _ he => add_right_cancel he) ?_ (fun _ _ => rfl)
  intro u hu
  obtain ⟨h1,h2⟩ := mem_product.mp hv
  exact ⟨u + -v,tiles_move hu (v:=-v) (mem_product.mpr ⟨ball_neg h1,ball_neg h2⟩) hj,
    by abel⟩

lemma tiles_slide (hj : j ≤ m) (F : Point K → ℝ) :
    (𝔼 u ∈ tiles K m, 𝔼 v ∈ slideSpace K j, F (u+v))=𝔼 u ∈ tiles K m, F u := by
  rw [expect_comm]
  exact (expect_congr rfl fun _ hv => tiles_expect hv hj F).trans
    (expect_const ⟨_,space_zero K j⟩ _)

lemma tiles_near (hg : g.Monic) (hu : u ∈ tiles K m) (hv : v ∈ slideSpace K j)
    (hj : 4*l+j ≤ m) :
    (chart g u.1 u.2).Nearby (chart g (u+v).1 (u+v).2) l := by
  obtain ⟨h1,h2⟩ := mem_product.mp (tiles_move hu hv (by omega))
  obtain ⟨h3,h4⟩ := mem_product.mp hu
  obtain ⟨h5,h6⟩ := mem_product.mp hv
  obtain ⟨hn,he⟩ := mem_monics.mp h1
  obtain ⟨hm,hd⟩ := mem_monics.mp h3
  constructor
  · rw [chart_height hg hm,chart_height hg hn,he,hd]
  · rw [chart_height hg hm,hd];omega
  · rw [chart_height hg hm,chart_num hg hm,hd];exact mul_ball h4 le_rfl
  · rw [chart_height hg hn,chart_num hg hn,he];exact mul_ball h2 le_rfl
  · rw [chart_height hg hm,chart_den hg hm,chart_den hg hn,hd,Prod.fst_add,mul_add, add_sub_cancel_left]
    exact mul_ball h5 (by omega)
  rw [chart_height hg hm,chart_num hg hm,chart_num hg hn,hd,Prod.snd_add,mul_add, add_sub_cancel_left]
  exact mul_ball h6 (by omega)

end
end ShiftFactor

-- MeanTransfer
namespace ShiftFactor.Arena
open Polynomial Finset Box
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {T : Palette K}
  {a : Arena T} {f : Frame K} {x y z : T.Node} {G D A B E : Finset T.P} {p : T.P}

variable {F : Frame K → T.Labels → ℝ} {g : K[X]} {m n : ℕ} {Z : ℝ}

def measured (F : Frame K → T.Labels → ℝ) (g : K[X]) (z : Point K) :=
  𝔼 θ, F (chart g z.1 z.2) (T.draw z θ)

def pool (F : Frame K → T.Labels → ℝ) (g : K[X]) (m : ℕ) :=
  𝔼 z ∈ tiles K m, measured F g z

lemma Observable.shifted_mean (ho : a.Observable F) (hg : g.Monic) {z : Point K}
    (hz : z ∈ tiles K m) (he : 4*a.reach+a.columnSize*T.high ≤ m) :
    (𝔼 b ∈ Palette.slideSpace K (a.columnSize*T.high), measured F g (z+b)) =
    𝔼 θ, F (chart g z.1 z.2) θ := by
  have ht := Palette.draw_uniform (k:=a.columnSize*T.high) le_rfl (ho.sparse (chart g z.1 z.2)) z
  refine Eq.trans (expect_congr rfl fun b hb => ?_) ht
  exact congrArg (fun φ : T.Labels → ℝ => 𝔼 θ, φ (T.draw (z+b) θ))
    (ho.same (tiles_near hg hz hb he)).symm

theorem Observable.transfer (ho : a.Observable F) (hw : a.Window) (hg : g.Monic)
    (hm : 10*a.reach^2 ≤ m) :
    pool F g m=𝔼 z ∈ tiles K m, 𝔼 θ, F (chart g z.1 z.2) θ := by
  have he := hw.sizes.trans hm
  refine Eq.trans (tiles_slide (j:=a.columnSize*T.high) (m:=m) (by omega)
    (measured F g)).symm ?_
  exact expect_congr rfl fun z hz => ho.shifted_mean hg hz he

def strength (a : Arena T) (Z : ℝ) := ((a.J/Z^16)^2)^a.steps

theorem pool_survival (hw : a.Window) (h : a.Extent n Z) (hg : g.Monic)
    (hm : 10*a.reach^2 ≤ m) (hn : T.u*a.steps ≤ n) (G : Finset T.P) :
    pool (fun f => a.survival f G) g m ≤ a.strength Z*T.fuel G := by
  rw [(observable_survival hw G).transfer hw hg hm]
  exact expect_le (tiles_nonempty K m) fun z _ =>
    (h.contract (chart g z.1 z.2) hn (rooted G)).trans
      (mul_le_mul_of_nonneg_left (T.prob_le G) (pow_nonneg (sq_nonneg _) _))

theorem pool_fault (hw : a.Window) (h : a.Extent n Z) (hg : g.Monic)
    (hm : 10*a.reach^2 ≤ m) (hl : a.outer G) :
    pool (fun f => a.fault f G) g m ≤ (1/Z^1000)*(a.cold*T.fuel G) := by
  rw [(observable_fault hw hl).transfer hw hg hm,tiles,expect_product]
  have h1 : (monics K m).Nonempty := card_pos.mp (by rw [monics_card];positivity)
  refine expect_le h1 fun R hr => ?_
  obtain ⟨hr,he⟩ := mem_monics.mp hr
  refine (expect_le_expect fun c _ => fault_mean hl (chart g R c)).trans ?_
  rw [←expect_mul]
  have hb := bad_chance hw hl h hg hr (by have := hw.sizes;omega)
  rw [he] at hb
  exact mul_le_mul_of_nonneg_right hb (mul_nonneg a.cold_nonneg (T.fuel_pos _).le)

end
end ShiftFactor.Arena

-- PoolBound
namespace ShiftFactor.Arena
open Polynomial Finset Box
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {T : Palette K}
  {a : Arena T} {f : Frame K} {x y z : T.Node} {G D A B E : Finset T.P} {p : T.P}

variable {n : ℕ} {Z : ℝ}

lemma pressure_crude (hw : a.Window) (f : Frame K) (x : T.Node) (θ : T.Labels) :
    a.pressure f x θ ≤ (Fintype.card K:ℝ)^(18*a.reach^2) := by
  have hc : ((a.base f).card:ℝ) ≤ (Fintype.card K:ℝ)^(a.s+a.s) := by
    exact_mod_cast a.base_card f
  unfold pressure
  refine (sum_card_bound ?_ (Nat.cast_nonneg (α:=ℝ) (Fintype.card K)) hc).trans ?_
  · intro y _
    exact (mul_le_of_le_one_right (abs_nonneg _) ((mul_le_of_le_one_right
      (flag_nonneg ..) (flag_le_one ..)).trans (flag_le_one ..))).trans
      ((a.entry_le x y).trans (field_two K))
  rw [←pow_succ]
  have := hw.room
  have := hw.positive
  have := Nat.le_self_pow (by decide : 2≠0) a.reach
  exact pow_le_pow_right₀ (field_one _) (by omega)

structure Rated (a : Arena T) (G : Finset T.P) (F : Frame K → T.Labels → ℝ) (A : ℝ) : Prop where
  large : 1 ≤ A
  crude : ∀ f θ, F f θ ≤ (Fintype.card K:ℝ)^(18*a.reach^2)
  positive : ∀ f θ, 0 ≤ F f θ
  mean : ∀ {g : K[X]} {m : ℕ}, g.Monic → 10*a.reach^2 ≤ m → pool F g m ≤ A*T.fuel G

lemma Extent.fee (h : a.Extent n Z) {i : ℕ} (hi : i ≤ 200) : 1 ≤ a.J/Z^i := by
  rw [le_div_iff₀ (pow_pos h.pos _),one_mul]
  exact (pow_le_pow_right₀ h.one hi).trans h.mult

lemma rate_survival (hw : a.Window) (h : a.Extent n Z) (hn : T.u*a.steps ≤ n)
    (G : Finset T.P) : a.Rated G (fun f => a.survival f G) (a.strength Z) :=
  ⟨one_le_pow₀ (one_le_pow₀ (h.fee (by decide))),
    fun f θ => column_crude hw f (rooted G) θ,fun _ _ => a.survival_nonneg ..,
    fun hg hm => pool_survival hw h hg hm hn G⟩

lemma rate_fault (hw : a.Window) (h : a.Extent n Z) (hl : a.outer G) :
    a.Rated G (fun f => a.fault f G) (a.J/Z^40) := by
  refine ⟨h.fee (by decide),fun f θ => ?_,fun _ _ => a.fault_nonneg ..,fun hg hm => ?_⟩
  · exact (mul_le_of_le_one_left (a.pressure_nonneg ..) (weigh_le _ zero_le_one)).trans
      (pressure_crude hw f _ θ)
  refine (pool_fault hw h hg hm hl).trans ?_
  rw [←mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (T.fuel_pos _).le
  rw [one_div,inv_mul_eq_div,div_le_div_iff₀ (pow_pos h.pos _) (pow_pos h.pos _)]
  refine (mul_le_mul_of_nonneg_right h.cold (pow_nonneg h.pos.le 40)).trans ?_
  rw [mul_assoc,←pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.one (by decide)) a.J_pos.le

end
end ShiftFactor.Arena

-- DeepPool
namespace ShiftFactor.Arena
open Polynomial Finset Box
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {T : Palette K}
  {a : Arena T} {f : Frame K} {x y z : T.Node} {G D A B E : Finset T.P} {p : T.P}

variable {U : ℕ} {g : K[X]} {F : Frame K → T.Labels → ℝ} {R : ℝ}

def deep (a : Arena T) (U : ℕ) : ℝ :=
  (Fintype.card K:ℝ)^(30*a.reach^2)/(Fintype.card K:ℝ)^U

omit [DecidableEq K] in
lemma deep_pos (a : Arena T) (U : ℕ) : 0 < a.deep U := by unfold deep;positivity

omit [DecidableEq K] in
lemma outer.fuel_eq (hg : a.outer G) :
    T.fuel G=1/(Fintype.card K:ℝ)^a.s := by
  rw [Palette.fuel,normP,←hg.2];rfl

lemma Rated.pos (h : a.Rated G F R) : 0 < R := zero_lt_one.trans_le h.large

lemma Rated.light (h : a.Rated G F R) (g : K[X]) (u : Point K) :
    0 ≤ measured F g u := expect_nonneg (fun _ _ => h.positive _ _)

lemma Rated.pool_pos (h : a.Rated G F R) (g : K[X]) (m : ℕ) :
    0 ≤ pool F g m := expect_nonneg fun u _ => h.light g u

lemma Rated.crude_mean (h : a.Rated G F R) (g : K[X]) (m : ℕ) :
    pool F g m ≤ (Fintype.card K:ℝ)^(18*a.reach^2) :=
  expect_le (tiles_nonempty ..) fun _ _ => expect_le univ_nonempty fun _ _ => h.crude _ _

omit [DecidableEq K] in
lemma deep_lower (hg : a.outer G) (hm : U-g.natDegree < 10*a.reach^2) :
    (Fintype.card K:ℝ)^(18*a.reach^2)/normP g ≤ a.deep U*T.fuel G := by
  rw [hg.fuel_eq,deep,div_mul_div_comm,mul_one,normP,
    div_le_div_iff₀ (by positivity) (by positivity),←pow_add,←pow_add,←pow_add]
  have := hg.fits
  have := Nat.le_self_pow (by decide : 2≠0) a.reach
  exact pow_le_pow_right₀ (field_one K) (by omega)

lemma Rated.single (h : a.Rated G F R) (hg : a.outer G) (hn : g.Monic) (U : ℕ) :
    pool F g (U-g.natDegree)/normP g ≤ (1/normP g + a.deep U)*(R*T.fuel G) := by
  have hp := h.pos
  have hq : 0<normP g := by unfold normP;positivity
  have hf := T.fuel_pos G
  have hd := a.deep_pos U
  rw [add_mul]
  by_cases hm : 10*a.reach^2 ≤ U-g.natDegree
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [one_div,inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (h.mean hn hm) hq.le
  refine le_add_of_nonneg_of_le (by positivity) ?_
  exact (div_le_div_of_nonneg_right (h.crude_mean g _) hq.le).trans
    ((deep_lower hg (lt_of_not_ge hm)).trans
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hf.le h.large) hd.le))

end
end ShiftFactor.Arena

-- DivisorTail
namespace ShiftFactor
open Finset Polynomial
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {H : K[X]} {n k : ℕ}

lemma div_mass (hh : H.natDegree ≤ n) : ∑ g ∈ divs H, 1/normP g ≤ (n:ℝ)+1 := by
  have h := Moment.mass (K:=K) (k:=0) (moments K 0) n
  simp only [pow_zero,divCost,tsub_self,mul_one] at h
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_) h
  · exact fun g hg => mem_upto.mpr (And.imp_right (fun h => h.trans hh)
      (mem_upto.mp (mem_filter.mp hg).1))
  exact fun _ _ _ => by unfold normP;positivity

lemma tau_moment (hne : H ≠ 0) (hh : H.natDegree ≤ n) (k : ℕ) :
    tau H^k ≤ (Fintype.card K:ℝ)^n * divCost k n := by
  have hd : divs H=divs (normalize H) := by
    ext D
    simp only [divs,mem_filter,natDegree_normalize,dvd_normalize_iff]
  have hm : normalize H ∈ monics K H.natDegree :=
    mem_monics.mpr ⟨monic_normalize hne,natDegree_normalize⟩
  rw [show tau H=tau (normalize H) by rw [tau,tau,hd]]
  exact (single_le_sum (f:=fun A => tau A^k) (fun _ _ => pow_nonneg (tau_pos _) k) hm).trans
    ((moments K k (monics_law K H.natDegree k)).trans
      (mul_le_mul (pow_le_pow_right₀ (Arena.field_one _) hh) (divCost_mono _ hh)
        (divCost_pos ..) (by positivity)))

lemma tau_room {m U : ℕ} (hne : H ≠ 0) (hh : H.natDegree ≤ n) (hk : 0<k)
    (hc : divCost k n ≤ (Fintype.card K:ℝ)^n)
    (hu : n+n+30*m^2*k ≤ U*k) :
    tau H * (Fintype.card K:ℝ)^(30*m^2) ≤ (Fintype.card K:ℝ)^U := by
  refine le_of_pow_le_pow_left₀ hk.ne' (by positivity) ?_
  rw [mul_pow,←pow_mul,←pow_mul]
  refine (mul_le_mul_of_nonneg_right ((tau_moment hne hh k).trans
    (mul_le_mul_of_nonneg_left hc (by positivity))) (by positivity)).trans ?_
  rw [←pow_add,←pow_add]
  exact pow_le_pow_right₀ (Arena.field_one _) hu

end
end ShiftFactor
