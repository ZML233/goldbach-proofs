import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part28Sparse
import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part39Averages
-- SPDX-License-Identifier: Apache-2.0

-- MatrixPower
namespace ShiftFactor.Power
open Finset
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {I J : Type} {S : Finset I} {U : Finset J} {M : I → I → ℝ} {N : J → J → ℝ}
  {x y : I} {v w : I → ℝ} {t r : ℕ} {B L : ℝ}

def run (S : Finset I) (M : I → I → ℝ) (v : I → ℝ) : ℕ → I → ℝ
| 0 => v
| t+1 => fun x => ∑ y ∈ S, M x y*run S M v t y

def spike (x y : I) : ℝ := if y=x then 1 else 0

def energy (S : Finset I) (v : I → ℝ) := ∑ y ∈ S, (v y)^2

def column (S : Finset I) (M : I → I → ℝ) (t : ℕ) (x : I) :=
  energy S (run S M (spike x) t)

def form (S : Finset I) (M : I → I → ℝ) (v : I → ℝ) :=
  ∑ x ∈ S, ∑ y ∈ S, v x*(M x y*v y)

lemma energy_nonneg (S : Finset I) (v : I → ℝ) : 0 ≤ energy S v :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma run_map {e : I → J} (he : ∀ x ∈ S, e x ∈ U) (hi : Function.Injective e)
    (hs : ∀ y ∈ U, ∃ x, ∃ _ : x ∈ S, e x=y) (hm : ∀ x y, N (e x) (e y)=M x y)
    (x : I) (t : ℕ) (y : I) :
    run S M (spike x) t y=run U N (spike (e x)) t (e y) := by
  induction t generalizing y with
  | zero =>
    by_cases hy : y=x
    · simp [run,spike,hy]
    simp [run,spike,hy,hi.ne hy]
  | succ t ih =>
    rw [run,run]
    exact sum_bij (fun z _ => e z) he (fun _ _ _ _ h => hi h) hs
      (fun z _ => by rw [ih,hm])

lemma column_map {e : I → J} (he : ∀ x ∈ S, e x ∈ U) (hi : Function.Injective e)
    (hs : ∀ y ∈ U, ∃ x, ∃ _ : x ∈ S, e x=y) (hm : ∀ x y, N (e x) (e y)=M x y)
    (x : I) (t : ℕ) :
    column S M t x=column U N t (e x) := by
  unfold column energy
  exact sum_bij (fun z _ => e z) he (fun _ _ _ _ h => hi h) hs
    (fun z _ => by rw [run_map he hi hs hm x t z])

end
end ShiftFactor.Power

-- LiveMatrix
namespace ShiftFactor.Box.Board
open Finset
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {P I : Type} [DecidableEq P] [Fintype P] {V : P → Type}
  [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] {r R C : ℝ} {u n : ℕ}
  {d : Board I V} {i j : I} {E : Finset P} {U W : I → Finset P → Env V → ℝ}
  {f g : I → Env V → ℝ}

omit [Fintype P] [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]

def allowed (d : Board I V) (θ : Env V) :=
  d.S.filter fun x => Agree (d.G x) (d.label x) θ

variable {θ : Env V}

omit [DecidableEq P] in
lemma mem_allowed : j ∈ d.allowed θ ↔ j ∈ d.S ∧ Agree (d.G j) (d.label j) θ := mem_filter

lemma walk_run (i : I) (t : ℕ) (hj : j ∈ d.allowed θ) :
    d.walk i t j θ=Power.run (d.allowed θ) d.M (Power.spike i) t j := by
  induction t generalizing j with
  | zero => rw [walk,Power.run];rfl
  | succ t ih =>
    obtain ⟨hj,ha⟩ := mem_allowed.mp hj
    rw [walk,move_on hj ha,feed,Power.run]
    refine Eq.trans ?_ (sum_filter (s:=d.S) (fun k => Agree (d.G k) (d.label k) θ) _).symm
    refine sum_congr rfl fun k hk => ?_
    by_cases hv : Agree (d.G k) (d.label k) θ
    · rw [ite_eq_left hv,flag_on hv,one_mul,ih (mem_allowed.mpr ⟨hk,hv⟩)]
    rw [ite_eq_right hv,flag_off hv,zero_mul,mul_zero]

lemma column_run (d : Board I V) (θ : Env V) (i : I) (t : ℕ) :
    d.column i t θ=Power.column (d.allowed θ) d.M t i := by
  rw [column,Power.column,Power.energy]
  refine Eq.trans ?_ (sum_filter (s:=d.S) (fun k => Agree (d.G k) (d.label k) θ) _).symm
  refine sum_congr rfl fun k hk => ?_
  by_cases hv : Agree (d.G k) (d.label k) θ
  · rw [ite_eq_left hv,flag_on hv,one_mul,walk_run i t (mem_allowed.mpr ⟨hk,hv⟩)]
  rw [ite_eq_right hv,flag_off hv,zero_mul]

end
end ShiftFactor.Box.Board

-- Sites
namespace ShiftFactor.Arena.Scene
open Polynomial Finset Box
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {T : Palette K}
  {a : Arena T} {n : ℕ} {Z R : ℝ} {b : a.Scene n Z} {f : Frame K} {P Q L w v u : Point K}
  {x y z : T.Node} {G D A B E : Finset T.P} {p : T.P} {g : K[X]} {F : Frame K → T.Labels → ℝ}

def sites (b : a.Scene n Z) (P : Point K) :=
  (a.board (b.frame P)).allowed (b.theta P)

def sound (b : a.Scene n Z) (x : T.Node) :=
  a.good (b.frame x.1) (rooted x.2)

lemma mem_sites : x ∈ b.sites P ↔ x ∈ a.nodes (b.frame P) ∧
    Box.Agree x.2 (T.label x.1) (b.theta P) := Board.mem_allowed

lemma Pair.maps (h : b.Pair P Q) (hx : x ∈ b.sites P) : b.spin P Q x ∈ b.sites Q := by
  obtain ⟨h1,h2⟩ := mem_sites.mp hx
  exact mem_sites.mpr ⟨h.spin_node h1,(h.reorient_gate ((a.mem_nodes _).mp h1).prim _).mpr h2⟩

lemma Pair.allowed (h : b.Pair P x.1) (hx : b.resident x) (ht : b.sound x) :
    b.nodeAt P x ∈ b.sites P := by
  have he : a.good (b.frame P) (b.nodeAt P x) := by
    refine (h.spin_good (x:=b.nodeAt P x) hx.list).mpr ?_
    rw [nodeAt,h.spin_root]
    exact ht
  refine mem_sites.mpr ⟨(a.mem_nodes _).mpr ⟨h.deck,hx.list,h.prim,he⟩,?_⟩
  exact (h.left.gate h.prim x.2).mpr (by rw [h.lift];exact hx.dvd)

lemma Pair.column (h : b.Pair P x.1) :
    Power.column (b.sites P) a.entry a.steps (b.nodeAt P x)=b.power x := by
  have he := Power.column_map (S:=b.sites P) (U:=b.sites x.1)
    (fun _ hx => h.maps hx) h.spin_inj
    (fun y hy => ⟨_,h.symm.maps hy,h.symm.spin_inv _⟩)
    h.spin_entry (b.nodeAt P x) a.steps
  rw [nodeAt,h.spin_root] at he
  rw [power,survival,Board.column_run]
  exact he

end
end ShiftFactor.Arena.Scene

-- ResidentLink
namespace ShiftFactor.Arena.Scene
open Polynomial Finset Box
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {T : Palette K}
  {a : Arena T} {n : ℕ} {Z R : ℝ} {b : a.Scene n Z} {f : Frame K} {P Q L w v u : Point K}
  {x y z : T.Node} {G D A B E : Finset T.P} {p : T.P} {g : K[X]} {F : Frame K → T.Labels → ℝ}

def link (b : a.Scene n Z) (x y : T.Node) :=
  weigh (b.together x.1 y.1) (a.entry (rooted x.2) (b.nodeAt x.1 y))

lemma link_off (h : ¬b.together x.1 y.1) : b.link x y=0 := weigh_false h _

lemma Pair.link_eq (hx : b.Pair P x.1) (hy : b.Pair P y.1) :
    b.link x y = a.entry (b.nodeAt P x) (b.nodeAt P y) := by
  rw [link,weigh_true (hx.symm.trans hy).same,←hx.spin_entry (b.nodeAt P x),
    hx.spin_local _ hy.same]
  change a.entry (rooted x.2) (b.nodeAt x.1 y)=a.entry (b.spin P x.1 (b.locate P x.1,x.2)) (b.nodeAt x.1 y)
  rw [hx.spin_root]

lemma link_symm (hx : b.resident x) (hy : b.resident y) : b.link x y=b.link y x := by
  by_cases he : b.together x.1 y.1
  · have h₁ : b.Pair x.1 x.1 := ⟨hx.pt,hx.pt,together.rfl ..⟩
    have h₂ : b.Pair x.1 y.1 := ⟨hx.pt,hy.pt,he⟩
    rw [h₁.link_eq h₂,h₂.link_eq h₁,a.entry_symm]
  rw [link_off he,link_off (fun h => he h.symm)]

lemma node_inj {S : Finset T.Node} (hs : ∀ x ∈ S, b.Pair P x.1) :
    Set.InjOn (b.nodeAt P) ↑S := by
  intro x hx y hy he
  have he' : b.locate P x.1=b.locate P y.1 := congrArg Prod.fst he
  have ht := congrArg (b.lift P) he'
  rw [(hs x hx).lift,(hs y hy).lift] at ht
  have hw := congrArg Prod.snd he
  exact Prod.ext ht hw

def widthCost (a : Arena T) := (Fintype.card K:ℝ)^(a.s+a.s)

lemma block_card {S : Finset T.Node} (hs : ∀ x ∈ S, b.Pair P x.1)
    (hr : ∀ x ∈ S, b.resident x) : (S.card:ℝ) ≤ widthCost a := by
  have hc : S.card ≤ (a.base (b.frame P)).card := by
    refine card_le_card_of_injOn (b.nodeAt P) ?_ (node_inj hs)
    exact fun _ hx => mem_base.mpr ⟨(hs _ hx).deck,(hr _ hx).list,(hs _ hx).prim⟩
  unfold widthCost
  exact_mod_cast hc.trans (a.base_card _)

end
end ShiftFactor.Arena.Scene

-- PowerCauchy
namespace ShiftFactor.Power
open Finset
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {I J : Type} {S : Finset I} {U : Finset J} {M : I → I → ℝ} {N : J → J → ℝ}
  {x y : I} {v w : I → ℝ} {t r : ℕ} {B L : ℝ}

lemma run_pair (hm : ∀ x y, M x y=M y x) (S : Finset I) (v w : I → ℝ) (t : ℕ) :
    ∑ x ∈ S, run S M v t x * w x=∑ y ∈ S, v y*run S M w t y := by
  have hs (u z : I → ℝ) :
      (∑ x ∈ S, run S M u 1 x*z x)=∑ y ∈ S, u y*run S M z 1 y := by
    simp only [run,mul_sum,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
    rw [hm x y]
    ring
  induction t generalizing w with
  | zero => simp only [run]
  | succ t ih =>
    refine (hs (run S M v t) w).trans ((ih _).trans ?_)
    have he (k : ℕ) : run S M (run S M w 1) k=run S M w (k+1) := by
      induction k with
      | zero => rw [run]
      | succ k ihk =>
        rw [run,ihk]
        rfl
    rw [he]

lemma run_add (S : Finset I) (M : I → I → ℝ) (v : I → ℝ) (s t : ℕ) :
    run S M (run S M v t) s=run S M v (t+s) := by
  induction s with
  | zero => rw [run,Nat.add_zero]
  | succ s ih => rw [run,ih,Nat.add_succ];rfl

lemma energy_step (hm : ∀ x y, M x y=M y x) (S : Finset I) (v : I → ℝ) (t : ℕ) :
    energy S (run S M v t)^2 ≤ energy S v*energy S (run S M v (t*2)) := by
  have h : energy S (run S M v t)=∑ x ∈ S, v x*run S M v (t*2) x := by
    unfold energy
    simp only [sq]
    rw [run_pair hm,run_add,mul_two]
  rw [h]
  exact sum_mul_sq_le_sq_mul_sq ..

lemma form_step (S : Finset I) (M : I → I → ℝ) (v : I → ℝ) :
    |form S M v|^2 ≤ energy S v*energy S (run S M v 1) := by
  rw [sq_abs]
  simp only [form,←mul_sum]
  exact sum_mul_sq_le_sq_mul_sq S v (run S M v 1)

end
end ShiftFactor.Power

-- PowerThreshold
namespace ShiftFactor.Power
open Finset
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {I J : Type} {S : Finset I} {U : Finset J} {M : I → I → ℝ} {N : J → J → ℝ}
  {x y : I} {v w : I → ℝ} {t r : ℕ} {B L : ℝ}

lemma dyadic (hm : ∀ x y, M x y=M y x) (hb : 0 ≤ B) (hl : energy S v ≤ L)
    (ht : energy S (run S M v (2^r)) ≤ L*(B^2)^(2^r)) : |form S M v| ≤ L*B := by
  have hp := (energy_nonneg _ _).trans hl
  induction r with
  | zero =>
    rw [pow_zero,pow_one] at ht
    refine le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity) ?_
    exact (form_step S M v).trans ((mul_le_mul hl ht (energy_nonneg ..) hp).trans_eq (by ring))
  | succ r ih =>
    apply ih
    rw [pow_succ] at ht
    refine le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity) ?_
    refine (energy_step hm S v _).trans ((mul_le_mul hl ht (energy_nonneg ..) hp).trans_eq ?_)
    rw [pow_mul (B^2),mul_pow,sq L,mul_assoc]

lemma run_sum (U : Finset J) (e : J → I) (v : J → ℝ)
    (S : Finset I) (M : I → I → ℝ) (t : ℕ) (x : I) :
    run S M (fun y => ∑ j ∈ U, v j*spike (e j) y) t x =
    ∑ j ∈ U, v j*run S M (spike (e j)) t x := by
  induction t generalizing x with
  | zero => simp only [run]
  | succ t ih =>
    simp only [run,ih,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

lemma through_columns (U : Finset J) (e : J → I) (v : J → ℝ)
    (S : Finset I) (M : I → I → ℝ) (t : ℕ) :
    energy S (run S M (fun y => ∑ j ∈ U, v j*spike (e j) y) t) ≤
      energy U v * ∑ j ∈ U, column S M t (e j) := by
  unfold column energy
  rw [sum_comm (s:=U) (t:=S),mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [run_sum]
  exact sum_mul_sq_le_sq_mul_sq ..

lemma energy_unit (hv : ∀ x ∈ S, |v x| ≤ 1) : energy S v ≤ S.card := by
  have he (i) (hi : i ∈ S) : (v i)^2 ≤ 1 := by
    rw [←sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (hv i hi)
  simpa [energy] using sum_le_sum he

end
end ShiftFactor.Power

-- PowerEmbed
namespace ShiftFactor.Power
open Finset
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {I J : Type} {S : Finset I} {U : Finset J} {M : I → I → ℝ} {N : J → J → ℝ}
  {x y : I} {v w : I → ℝ} {t r : ℕ} {B L : ℝ}

def extend (U : Finset J) (e : J → I) (v : J → ℝ) (i : I) :=
  ∑ j ∈ U, v j*spike (e j) i

variable {e : J → I} {u : J → ℝ}

lemma extend_sum (hs : ∀ j ∈ U, e j ∈ S) (u : J → ℝ) (v : I → ℝ) :
    ∑ i ∈ S, extend U e u i * v i=∑ j ∈ U, u j*v (e j) := by
  simp only [extend,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_eq_single_of_mem (e j) (hs _ hj)]
  · simp [spike]
  exact fun i _ hn => by simp [spike,hn]

lemma extend_at (hi : Set.InjOn e ↑U) (u : J → ℝ) {j : J} (hj : j ∈ U) :
    extend U e u (e j)=u j := by
  rw [extend,sum_eq_single_of_mem j hj]
  · simp [spike]
  intro k hk hn
  have he : e j ≠ e k := fun ht => hn (hi hk hj ht.symm)
  simp [spike,he]

lemma extend_energy (hs : ∀ j ∈ U, e j ∈ S) (hi : Set.InjOn e ↑U) (u : J → ℝ) :
    energy S (extend U e u)=energy U u := by
  unfold energy
  simp only [sq]
  rw [extend_sum hs]
  exact sum_congr rfl fun _ hj => by rw [extend_at hi u hj]

lemma extend_form (hs : ∀ j ∈ U, e j ∈ S) (M : I → I → ℝ) (u : J → ℝ) :
    form S M (extend U e u)=form U (fun x y => M (e x) (e y)) u := by
  simp only [form,←mul_sum]
  rw [extend_sum hs]
  refine sum_congr rfl fun x _ => congrArg (u x * ·) ?_
  simp_rw [mul_comm (M (e x) _)]
  rw [extend_sum hs]

end
end ShiftFactor.Power

-- PowerBlock
namespace ShiftFactor.Power
open Finset
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {I J : Type} {S : Finset I} {U : Finset J} {M : I → I → ℝ} {N : J → J → ℝ}
  {x y : I} {v w : I → ℝ} {t r : ℕ} {B L : ℝ}

theorem restrict_bound {e : J → I} {u : J → ℝ}
    (hs : ∀ j ∈ U, e j ∈ S) (hi : Set.InjOn e ↑U) (hm : ∀ x y, M x y=M y x)
    (hu : ∀ j ∈ U, |u j| ≤ 1) (hb : 0 < B) (hl : (U.card:ℝ) ≤ L) (r : ℕ) :
    |form U (fun x y => M (e x) (e y)) u| ≤
      ((U.card:ℝ)+L/(B^2)^(2^r)*(∑ j ∈ U, column S M (2^r) (e j)))*B := by
  let C := ∑ j ∈ U, column S M (2^r) (e j)
  have hc : 0 ≤ C := sum_nonneg fun _ _ => energy_nonneg ..
  have hp : 0 ≤ L := (Nat.cast_nonneg _).trans hl
  rw [←extend_form hs]
  refine dyadic (r:=r) hm hb.le ?_ ?_
  · rw [extend_energy hs hi]
    exact (energy_unit hu).trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) hc))
  refine (through_columns U e u S M (2^r)).trans ?_
  rw [add_mul,mul_right_comm (L/_),div_mul_cancel₀ _ (by positivity)]
  exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_right
    ((energy_unit hu).trans hl) hc)

theorem groups (S : Finset I) (key : I → J) (M : I → I → ℝ) (v w : I → ℝ)
    (hz : ∀ x ∈ S, ∀ y ∈ S, key x≠key y → M x y=0)
    (h : ∀ x ∈ S, ∀ U ⊆ S, (∀ y ∈ U, key x=key y) → |form U M v| ≤ ∑ y ∈ U, w y) :
    |form S M v| ≤ ∑ y ∈ S, w y := by
  classical
  let C := S.image key
  have hm : ∀ x ∈ S, key x ∈ C := fun _ hx => mem_image_of_mem _ hx
  rw [form,←sum_fiberwise_of_maps_to hm,←sum_fiberwise_of_maps_to hm w]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c hc => ?_)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
  refine le_trans (b:=|form (S.filter (fun y => key y=key x)) M v|) ?_
    (h x hx _ (filter_subset _ _) fun _ hy => (mem_filter.mp hy).2.symm)
  refine le_of_eq (congrArg abs (sum_congr rfl fun y hy => ?_))
  symm
  refine sum_subset (filter_subset _ _) fun z hz' hn => ?_
  have he : key y ≠ key z := fun he => hn
    (mem_filter.mpr ⟨hz',he.symm.trans (mem_filter.mp hy).2⟩)
  rw [hz y (mem_filter.mp hy).1 z hz' he,zero_mul,mul_zero]

end
end ShiftFactor.Power
