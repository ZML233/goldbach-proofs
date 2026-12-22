import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Finset
noncomputable section

namespace Erased

abbrev Row := Finset ℕ
abbrev Vec := ℕ → ℝ
abbrev Family := Finset Row

def Valid (D : Row) (w : Vec) :=
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card

def value (D U : Row) (w : Vec) : ℝ :=
  ∑ x ∈ D, if x ∈ U then -w x else w x

def Robust (D : Row) (H : Family) :=
  ∀ E ∈ H, ∀ w v : Vec, Valid D w → Valid D v →
    (∀ U ∈ H.erase E, value D U w ^ 2 = value D U v ^ 2) → ∀ i ∈ D, w i = v i

def liftD (D : Row) (d : ↥D → ℝ) : Vec :=
  fun x => if h : x ∈ D then d ⟨x,h⟩ else 0

def mat (D : Row) (R : Family) : (↥D → ℝ) →ₗ[ℝ] (↥R → ℝ) where
  toFun d U := value D U.val (liftD D d)
  map_add' u v := by
    funext U
    simp only [Pi.add_apply, value, ← sum_add_distrib]
    refine sum_congr rfl ?_
    intro i hi
    simp only [liftD, dite_eq_left hi, Pi.add_apply]
    split <;> ring
  map_smul' c u := by
    funext U
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, value, mul_sum]
    refine sum_congr rfl ?_
    intro i hi
    simp only [liftD, dite_eq_left hi, Pi.smul_apply, smul_eq_mul]
    split <;> ring

theorem perturb (D U : Row) (h d : Vec) (t s : ℝ) :
    value D U (fun x => t * h x + s * d x) =
      t * value D U h + s * value D U d := by
  simp only [value, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro x _
  split <;> ring

theorem valid_pos {D : Row} (hn : 3 ≤ D.card) {v : Vec}
    (hp : ∀ x ∈ D, 0 < v x) : Valid D v := by
  exact ⟨fun x hx => (hp x hx).le, (filter_eq_self.mpr hp).symm ▸ hn⟩

theorem no_five {D : Row} {H K : Family} (hn : D.card = 171) (hm : H.card = 176)
    (ro : Robust D H) (sub : K ⊆ H) (hk : K.card = 5) (h : Vec)
    (hp : ∀ x ∈ D, 0 < h x) (hz : ∀ U ∈ K, value D U h = 0) : False := by
  have hc : (H \ K).card = 171 := by rw [card_sdiff_of_subset sub, hm, hk]
  obtain ⟨E,hE⟩ := card_pos.mp (show 0 < (H \ K).card by omega)
  let R := (H \ K).erase E
  have hR : R.card = 170 := by rw [show R = _ from rfl, card_erase_of_mem hE, hc]
  have hdim : Module.finrank ℝ (↥R → ℝ) < Module.finrank ℝ (↥D → ℝ) := by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hR, hn]
    decide
  obtain ⟨u,hu,hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := mat D R) hdim)
  let d := liftD D u
  have hd : ∀ U ∈ R, value D U d = 0 := fun U hU =>
    congrFun (LinearMap.mem_ker.mp hu) ⟨U,hU⟩
  let f := fun i => (|d i|+1)/h i
  obtain ⟨j,_,hj⟩ := D.exists_max_image f (card_pos.mp (by omega))
  let t := f j
  have ht (i : ℕ) (hi : i ∈ D) : |d i|+1 ≤ t * h i := (div_le_iff₀ (hp i hi)).mp (hj i hi)
  have hw : Valid D (fun i => t*h i + 1*d i) := by
    apply valid_pos (by omega)
    intro i hi
    linarith [ht i hi, neg_le_abs (d i)]
  have hv : Valid D (fun i => t*h i + (-1)*d i) := by
    apply valid_pos (by omega)
    intro i hi
    linarith [ht i hi, le_abs_self (d i)]
  have e := ro E (mem_sdiff.mp hE).1 _ _ hw hv (by
    intro U hu'
    rw [perturb, perturb]
    by_cases hU : U ∈ K
    · rw [hz U hU]
      ring
    · obtain ⟨hne,hm'⟩ := mem_erase.mp hu'
      rw [hd U (mem_erase.mpr ⟨hne, mem_sdiff.mpr ⟨hm',hU⟩⟩)]
      ring)
  apply hu0
  funext i
  have hdi : d i = u i := by simp [d,liftD,i.property]
  change u i = 0
  linarith [e i i.property]

def spike (i : ℕ) (t : ℝ) : Vec := fun j => if i = j then t else 0

theorem value_add (D U : Row) (u v : Vec) :
    value D U (u+v) = value D U u + value D U v := by
  simp only [value, Pi.add_apply, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro i _
  split <;> ring

theorem value_spike {D : Row} (U : Row) {x : ℕ} (hx : x ∈ D) (t : ℝ) :
    value D U (spike x t) = if x ∈ U then -t else t := by
  unfold value
  rw [sum_eq_single_of_mem x hx]
  · simp [spike]
  intro i _ hne
  simp [spike,Ne.symm hne]

def trio (x y z : ℕ) (a b : ℝ) := spike x a + spike y b + spike z 2

theorem valid_trio {D : Row} {x y z : ℕ} (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Valid D (trio x y z a b) := by
  constructor
  · intro i _
    simp only [trio, Pi.add_apply, spike]
    split_ifs <;> linarith
  · have hsub : ({x,y,z} : Row) ⊆ D.filter (fun i => 0 < trio x y z a b i) := by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      apply mem_filter.mpr
      rcases hi with rfl | rfl | rfl
      · exact ⟨hx,by simp [trio,spike,Ne.symm xy,Ne.symm xz,ha]⟩
      · exact ⟨hy,by simp [trio,spike,xy,Ne.symm yz,hb]⟩
      · exact ⟨hz,by norm_num [trio,spike,xz,yz]⟩
    have hc : ({x,y,z} : Row).card = 3 := by simp [xy,xz,yz]
    exact hc ▸ card_le_card hsub

def IsoX (x y z : ℕ) (U : Row) := (x ∈ U ∧ y ∉ U ∧ z ∉ U) ∨ (x ∉ U ∧ y ∈ U ∧ z ∈ U)

theorem force_split {D : Row} {H : Family} (ro : Robust D H)
    {x y z : ℕ} (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) {E : Row} (he : E ∈ H) :
    ∃ U ∈ H, U ≠ E ∧ IsoX x y z U := by
  by_contra! hh
  have heq := ro E he _ _
    (valid_trio hx hy hz xy xz yz (a:=1) (b:=5) (by norm_num) (by norm_num))
    (valid_trio hx hy hz xy xz yz (a:=3) (b:=3) (by norm_num) (by norm_num))
    (by
      intro U hu
      obtain ⟨hne,hm⟩ := mem_erase.mp hu
      have hn := hh U hm hne
      simp only [trio, value_add, value_spike U hx, value_spike U hy, value_spike U hz]
      by_cases bx : x ∈ U <;> by_cases by' : y ∈ U <;> by_cases bz : z ∈ U <;>
        norm_num [bx,by',bz] <;> simp [bx,by',bz,IsoX] at hn) x hx
  norm_num [trio,spike,Ne.symm xy,Ne.symm xz] at heq

def bit (U : Row) (i : ℕ) := decide (i ∈ U)
def side (S : Row) (x : ℕ) (U : Row) := S.filter fun i => bit U i = bit U x

theorem side_val {D U : Row} {x : ℕ} (hx : x ∈ D) (w : Vec)
    (hw : ∑ i ∈ side (D.erase x) x U, w i = 1000) :
    value D U (fun i => if i = x then (∑ j ∈ D.erase x, w j) - 2000 else w i) = 0 := by
  let S := D.erase x
  let k : ℝ := if x ∈ U then -1 else 1
  have h1 : ∑ i ∈ S, (if i ∈ U then -w i else w i) =
      k * (2 * (∑ i ∈ side S x U, w i) - ∑ i ∈ S, w i) := by
    simp only [side,sum_filter,mul_sub,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    by_cases hi' : i ∈ U <;> by_cases hx' : x ∈ U <;> simp [k,bit,hi',hx'] <;> ring
  change (∑ i ∈ side S x U, w i) = 1000 at hw
  rw [hw] at h1
  let v := fun i => if i = x then (∑ j ∈ S, w j) - 2000 else w i
  have h2 : value D U v = k * v x + (∑ i ∈ S, if i ∈ U then -w i else w i) := by
    unfold value
    rw [← add_sum_erase _ _ hx]
    congr 1
    · dsimp [k]
      split <;> ring
    · refine sum_congr rfl ?_
      intro i hi
      simp only [v, ite_eq_right (mem_erase.mp hi).1]
  change value D U v = 0
  rw [h2,h1]
  simp only [v, ite_eq_left rfl]
  ring

def Disj3 (P Q R : Row) := Disjoint P Q ∧ Disjoint P R ∧ Disjoint Q R
def Block (P Q R A B : Row) :=
  ∀ w : Vec, (∀ i, 0 < w i) →
    (∑ i ∈ P, w i) = 1000 → (∑ i ∈ Q, w i) = 1000 → (∑ i ∈ R, w i) = 1000 →
    (∑ i ∈ A, w i) = 1000 → (∑ i ∈ B, w i) = 1000 → False

theorem forbid {D : Row} {H : Family} (hn : D.card = 171) (hm : H.card = 176)
    (ro : Robust D H) {x : ℕ} (hx : x ∈ D) {U V W A B : Row}
    (sub : ({U,V,W,A,B} : Family) ⊆ H)
    (card : ({U,V,W,A,B} : Family).card = 5)
    (ds : Disj3 (side (D.erase x) x U) (side (D.erase x) x V) (side (D.erase x) x W)) :
    Block (side (D.erase x) x U) (side (D.erase x) x V) (side (D.erase x) x W)
      (side (D.erase x) x A) (side (D.erase x) x B) := by
  intro w hw e₁ e₂ e₃ e₄ e₅
  let S := D.erase x
  have hs (r : Row) : side S x r ⊆ S := filter_subset _ _
  have hu := union_subset (union_subset (hs U) (hs V)) (hs W)
  have ht := sum_le_sum_of_subset_of_nonneg hu (fun i _ _ => (hw i).le)
  rw [sum_union (disjoint_union_left.mpr ⟨ds.2.1,ds.2.2⟩),sum_union ds.1,e₁,e₂,e₃] at ht
  apply no_five hn hm ro sub card
    (fun i => if i = x then (∑ j ∈ S, w j) - 2000 else w i)
  · intro i _
    split
    · linarith
    · exact hw i
  intro r hr
  simp only [mem_insert,mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact side_val hx w e₁
  · exact side_val hx w e₂
  · exact side_val hx w e₃
  · exact side_val hx w e₄
  · exact side_val hx w e₅

def up (w : Vec) (x : ℕ) (t : ℝ) := w + spike x t
def ground : Vec := fun _ => 1
def gap (U : Row) := (1000 : ℝ) - U.card

theorem up_pos {w : Vec} {x : ℕ} {t : ℝ} (ht : 0 < t) (hw : ∀ i, 0 < w i) :
    ∀ i, 0 < up w x t i := by
  intro i
  simp only [up,Pi.add_apply,spike]
  split <;> linarith [hw i]

theorem up_sum (w : Vec) (x : ℕ) (t : ℝ) (U : Row) :
    (∑ i ∈ U, up w x t i) = (∑ i ∈ U, w i) + if x ∈ U then t else 0 := by
  simp [up,spike,sum_add_distrib]

theorem ground_sum (U : Row) : (∑ i ∈ U, ground i) = 1000 - gap U := by
  simp [ground,gap]

theorem ground_pos : ∀ i, 0 < ground i := fun _ => by norm_num [ground]

def Small (U : Row) := 829 ≤ gap U ∧ gap U ≤ 1000

theorem small_of_sub {S U : Row} (h : S.card ≤ 171) (hu : U ⊆ S) : Small U := by
  have hc : (U.card : ℝ) ≤ 171 := by exact_mod_cast (card_le_card hu).trans h
  exact ⟨by unfold gap; linarith, sub_le_self _ (Nat.cast_nonneg _)⟩

structure Fans (P Q R A B : Row) : Prop where
  dis : Disj3 P Q R
  p : Small P
  q : Small Q
  r : Small R
  a : Small A
  b : Small B
  block : Block P Q R A B

theorem banOne {P Q R A B : Row} (f : Fans P Q R A B)
    {t y z u v : ℕ} (tp : t ∉ P) (tq : t ∉ Q) (tr : t ∉ R)
    (ta : t ∈ A) (tb : t ∈ B)
    (yp : y ∈ P) (ya : y ∈ A) (yb : y ∉ B)
    (zp : z ∈ P) (za : z ∉ A) (zb : z ∈ B)
    (uq : u ∈ Q) (ua : u ∉ A) (ub : u ∉ B)
    (vr : v ∈ R) (va : v ∉ A) (vb : v ∉ B) : False := by
  obtain ⟨hpq,hpr,hqr⟩ := f.dis
  have yq := disjoint_left.mp hpq yp
  have yr := disjoint_left.mp hpr yp
  have zq := disjoint_left.mp hpq zp
  have zr := disjoint_left.mp hpr zp
  have upr := disjoint_left.mp hpq.symm uq
  have ur := disjoint_left.mp hqr uq
  have vp := disjoint_left.mp hpr.symm vr
  have vq := disjoint_left.mp hqr.symm vr
  let l := (gap P + gap A - gap B) / 2
  let m := (gap P + gap B - gap A) / 2
  let n := (gap A + gap B - gap P) / 2
  have hl : 0 < l := by unfold l; linarith [f.p.1,f.a.1,f.b.2]
  have hm : 0 < m := by unfold m; linarith [f.p.1,f.b.1,f.a.2]
  have hn : 0 < n := by unfold n; linarith [f.a.1,f.b.1,f.p.2]
  have hq : 0 < gap Q := by linarith [f.q.1]
  have hr : 0 < gap R := by linarith [f.r.1]
  apply f.block (up (up (up (up (up ground t n) y l) z m) u (gap Q)) v (gap R))
    (up_pos hr (up_pos hq (up_pos hm (up_pos hl (up_pos hn ground_pos)))))
  · simp only [up_sum, ground_sum, ite_eq_right tp, ite_eq_left yp, ite_eq_left zp, ite_eq_right upr, ite_eq_right vp]
    unfold l m
    ring
  · simp only [up_sum, ground_sum, ite_eq_right tq, ite_eq_right yq, ite_eq_right zq, ite_eq_left uq, ite_eq_right vq]
    ring
  · simp only [up_sum, ground_sum, ite_eq_right tr, ite_eq_right yr, ite_eq_right zr, ite_eq_right ur, ite_eq_left vr]
    ring
  · simp only [up_sum, ground_sum, ite_eq_left ta, ite_eq_left ya, ite_eq_right za, ite_eq_right ua, ite_eq_right va]
    unfold l n
    ring
  · simp only [up_sum, ground_sum, ite_eq_left tb, ite_eq_right yb, ite_eq_left zb, ite_eq_right ub, ite_eq_right vb]
    unfold m n
    ring

def remain (U : Row) (y z : ℕ) (l m : ℝ) :=
  gap U - (if y ∈ U then l else 0) - (if z ∈ U then m else 0)

theorem remain_pos {U : Row} {l m : ℝ} (h : Small U) (y z : ℕ)
    (hl : l ≤ 250) (hm : m ≤ 250) : 0 < remain U y z l m := by
  unfold remain
  split_ifs <;> linarith [h.1]

theorem banAll {P Q R A B : Row} (f : Fans P Q R A B)
    {t y z s u v : ℕ} (tp : t ∉ P) (tq : t ∉ Q) (tr : t ∉ R)
    (ta : t ∈ A) (tb : t ∈ B)
    (ya : y ∈ A) (yb : y ∉ B) (za : z ∉ A) (zb : z ∈ B)
    (sp : s ∈ P) (sa : s ∉ A) (sb : s ∉ B)
    (uq : u ∈ Q) (ua : u ∉ A) (ub : u ∉ B)
    (vr : v ∈ R) (va : v ∉ A) (vb : v ∉ B) : False := by
  obtain ⟨hpq,hpr,hqr⟩ := f.dis
  have sq := disjoint_left.mp hpq sp
  have sr := disjoint_left.mp hpr sp
  have upr := disjoint_left.mp hpq.symm uq
  have ur := disjoint_left.mp hqr uq
  have vp := disjoint_left.mp hpr.symm vr
  have vq := disjoint_left.mp hqr.symm vr
  let l := gap A - 750
  let m := gap B - 750
  have hl : 0 < l := by unfold l; linarith [f.a.1]
  have hm : 0 < m := by unfold m; linarith [f.b.1]
  have hl' : l ≤ 250 := by unfold l; linarith [f.a.2]
  have hm' : m ≤ 250 := by unfold m; linarith [f.b.2]
  have hp := remain_pos f.p y z hl' hm'
  have hq := remain_pos f.q y z hl' hm'
  have hr := remain_pos f.r y z hl' hm'
  apply f.block (up (up (up (up (up (up ground t 750) y l) z m)
    s (remain P y z l m)) u (remain Q y z l m)) v (remain R y z l m))
    (up_pos hr (up_pos hq (up_pos hp (up_pos hm (up_pos hl (up_pos (by norm_num) ground_pos))))))
  · simp only [up_sum, ground_sum, ite_eq_right tp, ite_eq_left sp, ite_eq_right upr, ite_eq_right vp]
    unfold remain
    ring
  · simp only [up_sum, ground_sum, ite_eq_right tq, ite_eq_right sq, ite_eq_left uq, ite_eq_right vq]
    unfold remain
    ring
  · simp only [up_sum, ground_sum, ite_eq_right tr, ite_eq_right sr, ite_eq_right ur, ite_eq_left vr]
    unfold remain
    ring
  · simp only [up_sum, ground_sum, ite_eq_left ta, ite_eq_left ya, ite_eq_right za, ite_eq_right sa, ite_eq_right ua, ite_eq_right va]
    unfold l
    ring
  · simp only [up_sum, ground_sum, ite_eq_left tb, ite_eq_right yb, ite_eq_left zb, ite_eq_right sb, ite_eq_right ub, ite_eq_right vb]
    unfold m
    ring

abbrev Ix := Fin 3
abbrev Table := ℕ → Ix → Row
abbrev Extra := Ix → Row
abbrev Word := Ix → Bool

abbrev tri (a b c : Ix) := a ≠ b ∧ a ≠ c ∧ b ≠ c

theorem tri.other {a b : Ix} (h : a ≠ b) : ∃ c, tri a b c := by
  exact (show ∀ a b : Ix, a ≠ b → ∃ c, tri a b c by decide) a b h

theorem tri.rest (a : Ix) : ∃ b c, tri a b c := by
  revert a
  decide

theorem tri.cases {a b c : Ix} (h : tri a b c) (i : Ix) :
    i = a ∨ i = b ∨ i = c := by
  exact (show ∀ a b c i : Ix, tri a b c → i = a ∨ i = b ∨ i = c by decide) a b c i h

theorem tri.rot {a b c : Ix} (h : tri a b c) : tri b c a :=
  ⟨h.2.2,h.1.symm,h.2.1.symm⟩
theorem tri.swap {a b c : Ix} (h : tri a b c) : tri a c b :=
  ⟨h.2.1,h.1,h.2.2.symm⟩

def pet (T : Table) (x : ℕ) (i : Ix) := (T x i).erase x
abbrev Adj (T : Table) (x y : ℕ) := ∃ i, y ∈ pet T x i
abbrev Double (P : Row) := ∃ y ∈ P, ∃ z ∈ P, y ≠ z
abbrev Local (T : Table) (x : ℕ) :=
  (∀ i, (pet T x i).Nonempty) ∧
  (∀ i j, i ≠ j → Double (pet T x i) ∨ Double (pet T x j)) ∧
  (∀ i j, i ≠ j → ∀ y ∈ pet T x i, ∀ z ∈ pet T x j, ¬ Adj T y z)

structure Geometry (D : Row) (B : Family) (T : Table) : Prop where
  sub : ∀ U ∈ B, U ⊆ D
  atPt : ∀ x ∈ D, ∀ i, T x i ∈ B ∧ x ∈ T x i
  cover : ∀ U ∈ B, ∀ x ∈ U, ∃ i, U = T x i
  sep : ∀ x ∈ D, ∀ i j, i ≠ j → Disjoint (pet T x i) (pet T x j)
  extendEdge : ∀ x ∈ D, ∀ y, Adj T x y → ∃ z, Adj T x z ∧ y ≠ z ∧ ¬ Adj T y z
  fork : ∀ x ∈ D, ∃ i, ∃ y ∈ pet T x i, ∃ z ∈ pet T x i, y ≠ z ∧
    ∃ w, Adj T x w ∧ y ≠ w ∧ z ≠ w ∧ ¬ Adj T y w ∧ ¬ Adj T z w

def code (C : Extra) (x : ℕ) : Word := fun i => bit (C i) x
def Flip (C : Extra) (x y : ℕ) (a : Ix) := code C y a ≠ code C x a
def Hit (C : Extra) (x y z : ℕ) := ∃ a, Flip C x y a ∧ Flip C x z a
def agree (D : Row) (C : Extra) (x : ℕ) (a : Ix) := side (D.erase x) x (C a)

structure Game (D : Row) (B : Family) (T : Table) (C : Extra) : Prop extends Geometry D B T where
  wedge : ∀ x ∈ D, ∀ y z, Adj T x y → Adj T x z → y ≠ z → ¬ Adj T y z → Hit C x y z
  fans : ∀ x ∈ D, ∀ i j k, tri i j k → ∀ a b, a ≠ b →
    Fans (pet T x i) (pet T x j) (pet T x k) (agree D C x a) (agree D C x b)

variable {D : Row} {B H : Family} {T : Table} {C : Extra} {x y z w : ℕ} {i j k a b c : Ix}

theorem Geometry.inD (g : Geometry D B T) (hx : x ∈ D) (hy : y ∈ pet T x i) : y ∈ D :=
  g.sub _ (g.atPt x hx i).1 (mem_erase.mp hy).2

theorem Geometry.adjD (g : Geometry D B T) (hx : x ∈ D) (hy : Adj T x y) : y ∈ D := by
  obtain ⟨_,hi⟩ := hy
  exact g.inD hx hi

theorem Geometry.next (g : Geometry D B T) {U : Row} (hu : U ∈ B)
    (hy : y ∈ U) (hz : z ∈ U) (hne : y ≠ z) : Adj T y z := by
  obtain ⟨i,rfl⟩ := g.cover U hu y hy
  exact ⟨i,mem_erase.mpr ⟨hne.symm,hz⟩⟩

theorem Geometry.inj (g : Geometry D B T) (hx : x ∈ D)
    (hi : (pet T x i).Nonempty) (hne : i ≠ j) : T x i ≠ T x j := by
  obtain ⟨u,hu⟩ := hi
  intro e
  exact disjoint_left.mp (g.sep x hx i j hne) hu (by unfold pet at *; rwa [← e])

theorem Geometry.sameSide (g : Geometry D B T) (hx : x ∈ D) (i : Ix) :
    side (D.erase x) x (T x i) = pet T x i := by
  have ht := g.atPt x hx i
  ext y
  simp only [side,pet,mem_filter,mem_erase,bit,decide_eq_true ht.2,decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,g.sub _ ht.1 h.2⟩,h.2⟩⟩

theorem extras (hc : B.card = 173) (hB : B ⊆ H) (hm : H.card = 176) :
    ∃ C : Extra, Function.Injective C ∧ (∀ a, C a ∈ H \ B) ∧ ∀ U ∈ H, U ∈ B ∨ ∃ a, U = C a := by
  have h : Fintype.card ↥(H \ B) = 3 := by
    rw [Fintype.card_coe, card_sdiff_of_subset hB, hm, hc]
  let e : Ix ≃ ↥(H \ B) := (Fintype.equivFinOfCardEq h).symm
  refine ⟨fun a => (e a).val,fun a b h' => e.injective (Subtype.ext h'),fun a => (e a).property,?_⟩
  intro U hu
  by_cases hb : U ∈ B
  · exact .inl hb
  let u : ↥(H \ B) := ⟨U,mem_sdiff.mpr ⟨hu,hb⟩⟩
  exact .inr ⟨e.symm u, by exact congrArg Subtype.val (e.apply_symm_apply u).symm⟩

theorem makeGame (g : Geometry D B T) (hc : B.card = 173) (hn : D.card = 171)
    (hB : B ⊆ H) (hm : H.card = 176) (ro : Robust D H)
    (pn : ∀ x ∈ D, ∀ i, (pet T x i).Nonempty) : ∃ C, Game D B T C := by
  obtain ⟨C,cinj,cf,all⟩ := extras hc hB hm
  refine ⟨C,g,?_,?_⟩
  · intro x hx y z hy hz yz na
    obtain ⟨i,hi⟩ := hy
    obtain ⟨j,hj⟩ := hz
    have hy' := g.inD hx hi
    have hz' := g.inD hx hj
    obtain ⟨yx,yi⟩ := mem_erase.mp hi
    obtain ⟨zx,zj⟩ := mem_erase.mp hj
    have ij : i ≠ j := by
      rintro rfl
      exact na (g.next (g.atPt _ hx _).1 yi zj yz)
    obtain ⟨k,ht⟩ := tri.other ij
    obtain ⟨U,hU,ne,iso⟩ := force_split ro hx hy' hz' yx.symm zx.symm yz (hB (g.atPt _ hx k).1)
    rcases all _ hU with hb | ⟨a,rfl⟩
    · exfalso
      rcases iso with ⟨xu,yu,zu⟩ | ⟨_,yu,zu⟩
      · obtain ⟨l,el⟩ := g.cover _ hb _ xu
        rcases ht.cases l with rfl|rfl|rfl
        · exact yu (el.symm ▸ yi)
        · exact zu (el.symm ▸ zj)
        · exact ne el
      · exact na (g.next hb yu zu yz)
    · refine ⟨a,?_⟩
      rcases iso with ⟨p,q,r⟩ | ⟨p,q,r⟩ <;> simp [Flip,code,bit,p,q,r]
  · intro x hx i j k ht a b ab
    have hi := g.atPt x hx i
    have hj := g.atPt x hx j
    have hk := g.atPt x hx k
    have se := g.sep x hx
    have ms (l : Ix) : Small (pet T x l) :=
      small_of_sub hn.le (fun y hy => g.inD hx hy)
    have ma (l : Ix) : Small (agree D C x l) :=
      small_of_sub hn.le ((filter_subset _ _).trans (erase_subset x D))
    refine ⟨⟨se i j ht.1,se i k ht.2.1,se j k ht.2.2⟩,ms i,ms j,ms k,ma a,ma b,?_⟩
    have nb (r : Ix) (U : Row) (hu : U ∈ B) : U ≠ C r := by
      intro e
      exact (mem_sdiff.mp (cf r)).2 (e ▸ hu)
    have sub : ({T x i,T x j,T x k,C a,C b} : Family) ⊆ H := by
      intro U hu
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl|rfl|rfl|rfl
      · exact hB hi.1
      · exact hB hj.1
      · exact hB hk.1
      · exact (mem_sdiff.mp (cf a)).1
      · exact (mem_sdiff.mp (cf b)).1
    have card : ({T x i,T x j,T x k,C a,C b} : Family).card = 5 := by
      simp [g.inj hx (pn x hx i) ht.1,g.inj hx (pn x hx i) ht.2.1,g.inj hx (pn x hx j) ht.2.2,
        nb a _ hi.1,nb b _ hi.1,nb a _ hj.1,nb b _ hj.1,nb a _ hk.1,nb b _ hk.1,cinj.ne ab]
    have ef := forbid hn hm ro hx sub card
    rw [g.sameSide hx i,g.sameSide hx j,g.sameSide hx k] at ef
    exact ef ⟨se i j ht.1,se i k ht.2.1,se j k ht.2.2⟩

def Twin (D : Row) (C : Extra) (x : ℕ) := ∃ t ∈ D, t ≠ x ∧ code C t = code C x
def Both (T : Table) (C : Extra) (x : ℕ) (i a b : Ix) :=
  ∃ u ∈ pet T x i, Flip C x u a ∧ Flip C x u b
def Only (T : Table) (C : Extra) (x : ℕ) (i a b : Ix) :=
  ∃ u ∈ pet T x i, Flip C x u a ∧ ¬ Flip C x u b
def Pure (D : Row) (T : Table) (C : Extra) (x : ℕ) :=
  x ∈ D ∧ Local T x ∧ Twin D C x ∧ (∀ i, Double (pet T x i)) ∧
  ∀ y, Adj T x y → Local T y ∧ Twin D C y

theorem bool_same {s t u : Bool} (h : s ≠ u) (k : t ≠ u) : s = t := by
  cases s <;> cases t <;> cases u <;> simp_all

theorem flip_eq (h : Flip C x y a) (k : Flip C x z a) : code C y a = code C z a :=
  bool_same h k

theorem someFlip (h : code C y ≠ code C x) : ∃ a, Flip C x y a := by
  by_contra! he
  exact h (funext fun a => by_contra (he a))

theorem Game.proper (g : Game D B T C) (hx : x ∈ D) (hy : Adj T x y) : code C y ≠ code C x := by
  obtain ⟨z,hz,yz,na⟩ := g.extendEdge x hx y hy
  obtain ⟨a,ha,_⟩ := g.wedge x hx y z hy hz yz na
  exact fun h => ha (congrFun h a)

theorem Game.inner (g : Game D B T C) (hx : x ∈ D) (hy : y ∈ pet T x i)
    (hz : z ∈ pet T x i) (yz : y ≠ z) : code C z ≠ code C y :=
  g.proper (g.toGeometry.inD hx hy)
    (g.toGeometry.next (g.atPt _ hx i).1 (mem_erase.mp hy).2 (mem_erase.mp hz).2 yz)

theorem Game.twinned (g : Game D B T C) (hx : x ∈ D) (tw : Twin D C x) :
    ∃ t, (∀ i, t ∉ pet T x i) ∧ (∀ a, t ∈ agree D C x a) := by
  obtain ⟨t,ht,tn,tc⟩ := tw
  exact ⟨t, fun i hi => g.proper hx ⟨i,hi⟩ tc, fun a =>
    mem_filter.mpr ⟨mem_erase.mpr ⟨tn,ht⟩, congrFun tc a⟩⟩

theorem notAgree (D : Row) (h : Flip C x y a) : y ∉ agree D C x a :=
  fun hh => h (mem_filter.mp hh).2

theorem doesAgree (hy : y ∈ D) (hne : y ≠ x) (h : ¬ Flip C x y a) : y ∈ agree D C x a :=
  mem_filter.mpr ⟨mem_erase.mpr ⟨hne,hy⟩, not_not.mp h⟩

theorem Game.deny (g : Game D B T C) (hx : x ∈ D) (tw : Twin D C x)
    (tr : tri i j k) (ab : a ≠ b)
    (h₁ : Only T C x i a b) (h₂ : Only T C x i b a)
    (h₃ : Both T C x j a b) (h₄ : Both T C x k a b) : False := by
  obtain ⟨t,ht,ts⟩ := g.twinned hx tw
  obtain ⟨y,hy,fy,ny⟩ := h₂
  obtain ⟨z,hz,fz,nz⟩ := h₁
  obtain ⟨u,hu,fu,gu⟩ := h₃
  obtain ⟨v,hv,fv,gv⟩ := h₄
  exact banOne (g.fans x hx i j k tr a b ab) (ht i) (ht j) (ht k) (ts a) (ts b)
    hy (doesAgree (g.toGeometry.inD hx hy) (mem_erase.mp hy).1 ny) (notAgree D fy)
    hz (notAgree D fz) (doesAgree (g.toGeometry.inD hx hz) (mem_erase.mp hz).1 nz)
    hu (notAgree D fu) (notAgree D gu) hv (notAgree D fv) (notAgree D gv)

theorem Game.implies (g : Game D B T C) (hx : x ∈ D) (tw : Twin D C x) (ab : a ≠ b)
    (hits : ∀ i, Both T C x i a b) (only : Only T C x 0 a b)
    (hy : y ∈ D) (fy : Flip C x y b) : Flip C x y a := by
  by_contra ny
  have yx : y ≠ x := by rintro rfl; exact fy rfl
  obtain ⟨t,ht,ts⟩ := g.twinned hx tw
  obtain ⟨z,hz,fz,nz⟩ := only
  obtain ⟨s,hs,fs,gs⟩ := hits 0
  obtain ⟨u,hu,fu,gu⟩ := hits 1
  obtain ⟨v,hv,fv,gv⟩ := hits 2
  exact banAll (g.fans x hx 0 1 2 (by decide) a b ab) (ht _) (ht _) (ht _) (ts a) (ts b)
    (doesAgree hy yx ny) (notAgree D fy)
    (notAgree D fz) (doesAgree (g.toGeometry.inD hx hz) (mem_erase.mp hz).1 nz)
    hs (notAgree D fs) (notAgree D gs) hu (notAgree D fu) (notAgree D gu)
    hv (notAgree D fv) (notAgree D gv)

theorem Game.across (g : Game D B T C) (hx : x ∈ D) (reg : Local T x)
    (ij : i ≠ j) (hy : y ∈ pet T x i) (hz : z ∈ pet T x j) : Hit C x y z := by
  have yz : y ≠ z := by
    rintro rfl
    exact disjoint_left.mp (g.sep x hx i j ij) hy hz
  exact g.wedge x hx y z ⟨i,hy⟩ ⟨j,hz⟩ yz (reg.2.2 i j ij y hy z hz)

theorem Game.two_spread (g : Game D B T C) (hx : x ∈ D) (db : Double (pet T x k))
    (allA : ∀ u ∈ pet T x k, Flip C x u a)
    (allZ : ∀ u ∈ pet T x k, Hit C x z u)
    (na : ¬ Flip C x z a) (fb : Flip C x z b) : Both T C x k a b := by
  have ab : a ≠ b := by rintro rfl; contradiction
  obtain ⟨c,ht⟩ := tri.other ab
  by_contra hh
  have notB (u) (hu : u ∈ pet T x k) : ¬ Flip C x u b :=
    fun h => hh ⟨u,hu,allA u hu,h⟩
  have atC (u) (hu : u ∈ pet T x k) : Flip C x u c := by
    obtain ⟨r,fr,fu⟩ := allZ u hu
    rcases ht.cases r with rfl|rfl|rfl
    · exact (na fr).elim
    · exact (notB u hu fu).elim
    · exact fu
  obtain ⟨u,hu,v,hv,uv⟩ := db
  apply g.inner hx hu hv uv
  funext r
  rcases ht.cases r with rfl|rfl|rfl
  · exact flip_eq (allA v hv) (allA u hu)
  · exact (not_not.mp (notB v hv)).trans (not_not.mp (notB u hu)).symm
  · exact flip_eq (atC v hv) (atC u hu)

theorem Game.single_ban (g : Game D B T C) (hx : x ∈ D) (reg : Local T x)
    (tw : Twin D C x) (hy : y ∈ pet T x i) (hz : z ∈ pet T x i)
    (fa : Flip C x y a) (na : ¬ Flip C x z a)
    (uni : ∀ r, Flip C x y r → r = a)
    (tr : tri i j k) (db : Double (pet T x k)) : False := by
  have allA (l : Ix) (il : i ≠ l) (u) (hu : u ∈ pet T x l) : Flip C x u a := by
    obtain ⟨r,fr,fu⟩ := g.across hx reg il hy hu
    rwa [uni r fr] at fu
  obtain ⟨u,hu⟩ := reg.1 j
  obtain ⟨b,fb,bu⟩ := g.across hx reg tr.1 hz hu
  have ab : a ≠ b := by rintro rfl; contradiction
  exact g.deny hx tw tr ab ⟨y,hy,fa,fun h => ab (uni b h).symm⟩ ⟨z,hz,fb,na⟩
    ⟨u,hu,allA j tr.1 u hu,bu⟩
    (g.two_spread hx db (allA k tr.2.1) (fun _ hv => g.across hx reg tr.2.1 hz hv) na fb)

theorem Game.isolate (g : Game D B T C) (hx : x ∈ D) (reg : Local T x)
    (tw : Twin D C x) (hy : y ∈ pet T x i) (hz : z ∈ pet T x i) : Hit C x y z := by
  obtain ⟨j,k,t⟩ := tri.rest i
  have db : ∃ l m, tri i l m ∧ Double (pet T x m) := by
    rcases reg.2.1 j k t.2.2 with hj|hk
    · exact ⟨k,j,t.swap,hj⟩
    · exact ⟨j,k,t,hk⟩
  obtain ⟨l,m,tr,dm⟩ := db
  obtain ⟨a,ha⟩ := someFlip (g.proper hx ⟨i,hy⟩)
  obtain ⟨b,hb⟩ := someFlip (g.proper hx ⟨i,hz⟩)
  by_contra hh
  have na : ¬ Flip C x z a := fun h => hh ⟨a,ha,h⟩
  have nb : ¬ Flip C x y b := fun h => hh ⟨b,h,hb⟩
  have ab : a ≠ b := by rintro rfl; contradiction
  obtain ⟨c,abc⟩ := tri.other ab
  by_cases fy : Flip C x y c
  · apply g.single_ban hx reg tw hz hy hb nb _ tr dm
    intro r fr
    rcases abc.cases r with rfl|rfl|rfl
    · exact (na fr).elim
    · rfl
    · exact (hh ⟨_,fy,fr⟩).elim
  · apply g.single_ban hx reg tw hy hz ha na _ tr dm
    intro r fr
    rcases abc.cases r with rfl|rfl|rfl
    · rfl
    · exact (nb fr).elim
    · exact (fy fr).elim

def Axis (T : Table) (C : Extra) (x : ℕ) (i a : Ix) :=
  (∀ b, a ≠ b → Both T C x i a b ∧ Only T C x i a b) ∧
  (∀ b c, tri a b c → Only T C x i b c ∧ Only T C x i c b)

theorem Both.symm (h : Both T C x i a b) : Both T C x i b a := by
  obtain ⟨u,hu,fu,gu⟩ := h
  exact ⟨u,hu,gu,fu⟩

theorem Game.adjHit (g : Game D B T C) (px : Pure D T C x)
    (hy : y ∈ pet T x i) (hz : z ∈ pet T x i) (yz : y ≠ z) : Hit C y x z := by
  have yd := g.toGeometry.inD px.1 hy
  obtain ⟨ry,ty⟩ := px.2.2.2.2 y ⟨i,hy⟩
  obtain ⟨yn,yi⟩ := mem_erase.mp hy
  have zi := (mem_erase.mp hz).2
  obtain ⟨hi,xi⟩ := g.atPt x px.1 i
  obtain ⟨l,el⟩ := g.cover _ hi _ yi
  exact g.isolate yd ry ty (i:=l)
    (mem_erase.mpr ⟨yn.symm,el ▸ xi⟩) (mem_erase.mpr ⟨yz.symm,el ▸ zi⟩)

theorem Game.axis_of (g : Game D B T C) (px : Pure D T C x)
    (hy : y ∈ pet T x i) (hz : z ∈ pet T x i) (yz : y ≠ z)
    (fy : Flip C x y a) (fz : Flip C x z a) : Axis T C x i a := by
  obtain ⟨b,bx,bz⟩ := g.adjHit px hy hz yz
  obtain ⟨c,cx,cy⟩ := g.adjHit px hz hy yz.symm
  have by' : Flip C x y b := Ne.symm bx
  have cz : Flip C x z c := Ne.symm cx
  have nby : ¬ Flip C x z b := fun h => h (flip_eq bz bx)
  have ncz : ¬ Flip C x y c := fun h => h (flip_eq cy cx)
  have t : tri a b c := by
    refine ⟨?_,?_,?_⟩
    · rintro rfl; contradiction
    · rintro rfl; contradiction
    · rintro rfl; contradiction
  constructor
  · intro l al
    rcases t.cases l with rfl|rfl|rfl
    · exact (al rfl).elim
    · exact ⟨⟨y,hy,fy,by'⟩,⟨z,hz,fz,nby⟩⟩
    · exact ⟨⟨z,hz,fz,cz⟩,⟨y,hy,fy,ncz⟩⟩
  · intro l m tl
    have en : (l = b ∧ m = c) ∨ (l = c ∧ m = b) := by
      exact (show ∀ a b c l m : Ix, tri a b c → tri a l m →
        (l = b ∧ m = c) ∨ (l = c ∧ m = b) by decide) a b c l m t tl
    rcases en with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨⟨y,hy,by',ncz⟩,⟨z,hz,cz,nby⟩⟩
    · exact ⟨⟨z,hz,cz,nby⟩,⟨y,hy,by',ncz⟩⟩

theorem Game.some_axis (g : Game D B T C) (px : Pure D T C x) (i : Ix) :
    ∃ a, Axis T C x i a := by
  obtain ⟨y,hy,z,hz,yz⟩ := px.2.2.2.1 i
  obtain ⟨a,fy,fz⟩ := g.isolate px.1 px.2.1 px.2.2.1 hy hz
  exact ⟨a,g.axis_of px hy hz yz fy fz⟩

theorem Game.no_lone (g : Game D B T C) (px : Pure D T C x)
    (tr : tri i j k) (hi : Axis T C x i a) (hj : Axis T C x j b)
    (hk : Axis T C x k c) (ab : a ≠ b) (ac : a ≠ c) : False := by
  obtain ⟨d,t⟩ := tri.other ab
  obtain ⟨s,r⟩ := hi.2 b d t
  apply g.deny px.1 px.2.2.1 tr t.2.2 s r (hj.1 d t.2.2).1
  rcases t.cases c with e|e|e
  · exact (ac e.symm).elim
  · subst c
    exact (hk.1 d t.2.2).1
  · subst c
    exact (hk.1 b t.2.2.symm).1.symm

theorem Game.all_axis (g : Game D B T C) (px : Pure D T C x)
    (hi : Axis T C x i a) (j : Ix) : Axis T C x j a := by
  by_cases ij : i = j
  · rwa [← ij]
  obtain ⟨k,t⟩ := tri.other ij
  obtain ⟨b,hj⟩ := g.some_axis px j
  obtain ⟨c,hk⟩ := g.some_axis px k
  by_cases ab : a = b
  · rwa [ab]
  exfalso
  by_cases ac : a = c
  · subst c
    exact g.no_lone px t.rot hj hk hi (Ne.symm ab) (Ne.symm ab)
  exact g.no_lone px t hi hj hk ab ac

def Lock (D : Row) (C : Extra) (x : ℕ) (a : Ix) :=
  ∀ w ∈ D, code C w a = code C x a → code C w = code C x

theorem Game.lock (g : Game D B T C) (px : Pure D T C x) (hi : Axis T C x i a) :
    Lock D C x a := by
  intro w hw ha
  funext b
  by_cases ab : a = b
  · rwa [← ab]
  by_contra hb
  exact (g.implies px.1 px.2.2.1 ab (fun j => ((g.all_axis px hi j).1 b ab).1)
    (((g.all_axis px hi 0).1 b ab).2) hw hb) ha

def Thin (C : Extra) (x y : ℕ) := ∀ a b, Flip C x y a → Flip C x y b → a = b

theorem thin_of {u v : ℕ} (tr : tri a b c) (hb : code C u b = code C v b)
    (hc : code C u c = code C v c) : Thin C u v := by
  have hun (r) (hr : Flip C u v r) : r = a := by
    rcases tr.cases r with e|e|e
    · exact e
    · subst r; exact (hr hb.symm).elim
    · subst r; exact (hr hc.symm).elim
  exact fun i j hi hj => (hun i hi).trans (hun j hj).symm

theorem Game.notThin (g : Game D B T C) (hx : x ∈ D)
    (thin : ∀ u ∈ D, Thin C x u) : False := by
  obtain ⟨i,y,hy,z,hz,yz,w,hw,yw,zw,ny,nz⟩ := g.fork x hx
  obtain ⟨a,fa,ga⟩ := g.wedge x hx y w ⟨i,hy⟩ hw yw ny
  obtain ⟨b,fb,gb⟩ := g.wedge x hx z w ⟨i,hz⟩ hw zw nz
  have ab := thin _ (g.toGeometry.adjD hx hw) a b ga gb
  subst b
  apply g.inner hx hy hz yz
  funext r
  by_cases ar : a = r
  · rw [← ar]
    exact flip_eq fb fa
  have hrz : ¬ Flip C x z r := fun h => ar (thin _ (g.toGeometry.inD hx hz) a r fb h)
  have hry : ¬ Flip C x y r := fun h => ar (thin _ (g.toGeometry.inD hx hy) a r fa h)
  exact (not_not.mp hrz).trans (not_not.mp hry).symm

theorem Game.third (g : Game D B T C) (la : Lock D C x a) (lb : Lock D C y b)
    (tr : tri a b c) (fa : Flip C x y a) (fb : Flip C x y b) (ec : code C x c = code C y c)
    (hz : z ∈ D) (zx : code C z ≠ code C x) (zy : code C z ≠ code C y) : Flip C x z c := by
  intro eq
  have za : Flip C x z a := fun e => zx (la _ hz e)
  have zb : Flip C y z b := fun e => zy (lb _ hz e)
  apply g.notThin hz
  intro u hu
  by_cases ux : code C u = code C x
  · exact thin_of tr ((flip_eq zb (Ne.symm fb)).trans (congrFun ux b).symm)
      (eq.trans (congrFun ux c).symm)
  by_cases uy : code C u = code C y
  · exact thin_of tr.rot.swap ((flip_eq za fa).trans (congrFun uy a).symm)
      (eq.trans (ec.trans (congrFun uy c).symm))
  have ua : Flip C x u a := fun h => ux (la _ hu h)
  have ub : Flip C y u b := fun h => uy (lb _ hu h)
  exact thin_of tr.rot.rot (flip_eq za ua) (flip_eq zb ub)

def Proper3 (B : Family) (f : ℕ → ZMod 3) :=
  ∀ U ∈ B, ∀ u ∈ U, ∀ v ∈ U, u ≠ v → f u ≠ f v

theorem Game.three (g : Game D B T C) (px : Pure D T C x) (py : Pure D T C y)
    (hxy : Adj T x y) : ∃ f, Proper3 B f := by
  obtain ⟨i,hy⟩ := hxy
  have other : ∃ z ∈ pet T x i, y ≠ z := by
    obtain ⟨u,hu,v,hv,uv⟩ := px.2.2.2.1 i
    by_cases e : y = u
    · exact ⟨v,hv,e.symm ▸ uv⟩
    · exact ⟨u,hu,e⟩
  obtain ⟨z,hz,yz⟩ := other
  obtain ⟨a,fa,ga⟩ := g.isolate px.1 px.2.1 px.2.2.1 hy hz
  obtain ⟨b,bx,bz⟩ := g.adjHit px hy hz yz
  obtain ⟨c,cx,cy⟩ := g.adjHit px hz hy yz.symm
  have ab : a ≠ b := by
    rintro rfl
    exact bz (flip_eq ga fa)
  have ac : a ≠ c := by
    rintro rfl
    exact cy (flip_eq fa ga)
  have bc : b ≠ c := by
    rintro rfl
    exact bx (flip_eq cx cy)
  have tr : tri a b c := ⟨ab,ac,bc⟩
  have la := g.lock px (g.axis_of px hy hz yz fa ga)
  obtain ⟨j,ej⟩ := g.cover _ (g.atPt _ px.1 i).1 _ (mem_erase.mp hy).2
  have xj : x ∈ pet T y j := mem_erase.mpr
    ⟨(mem_erase.mp hy).1.symm,ej ▸ (g.atPt _ px.1 i).2⟩
  have zj : z ∈ pet T y j := mem_erase.mpr ⟨yz.symm,ej ▸ (mem_erase.mp hz).2⟩
  have lb := g.lock py (g.axis_of py xj zj (mem_erase.mp hz).1.symm bx bz)
  have ht (u : ℕ) := g.third (z:=u) la lb tr fa (Ne.symm bx) (flip_eq cx cy)
  classical
  refine ⟨fun u => if code C u = code C x then 0 else if code C u = code C y then 1 else 2,?_⟩
  intro U hU u hu v hv uv
  have ud := g.sub _ hU hu
  have vd := g.sub _ hU hv
  have ne := g.proper ud (g.toGeometry.next hU hu hv uv)
  have last (ux : code C u ≠ code C x) (uy : code C u ≠ code C y)
      (vx : code C v ≠ code C x) (vy : code C v ≠ code C y) : False := by
    apply ne
    funext r
    rcases tr.cases r with e|e|e
    · subst r
      exact bool_same (fun e => vx (la _ vd e)) (fun e => ux (la _ ud e))
    · subst r
      exact bool_same (fun e => vy (lb _ vd e)) (fun e => uy (lb _ ud e))
    · subst r
      exact flip_eq (ht v vd vx vy) (ht u ud ux uy)
  by_cases ux : code C u = code C x
  · have vx : code C v ≠ code C x := fun e => ne (e.trans ux.symm)
    simp only [ite_eq_left ux,ite_eq_right vx]
    split <;> decide
  by_cases vx : code C v = code C x
  · simp only [ite_eq_right ux,ite_eq_left vx]
    split <;> decide
  simp only [ite_eq_right ux,ite_eq_right vx]
  split_ifs with uy vy vy
  · exact (ne (vy.trans uy.symm)).elim
  · decide
  · decide
  · exact (last ux uy vx vy).elim

theorem all_twins (D : Row) (C : Extra) (owner : ℕ → ℕ) :
    ∃ j : Fin 9, ∀ u ∈ D, owner u = j.val → Twin D C u := by
  classical
  by_contra! h
  choose v hv he ht using h
  have small : Fintype.card Word < Fintype.card (Fin 9) := by
    simp [Word,Ix]
  obtain ⟨i,j,hij,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => code C (v i)) small
  have ne : v i ≠ v j := by
    intro e
    exact hij (Fin.ext ((he i).symm.trans ((congrArg owner e).trans (he j))))
  exact ht j ⟨v i,hv i,ne,eq⟩

def tape : ℕ := 28909130065363589940378769380178242605963801500926375613279547741418311631938536238484260256027709690487399551283567147631629599043244397044646018938410129130422655221269790849745482387284177593992302011068400732346266456358572011624251469484379390577978019585792297794639172766306851433070970475199572450327100560581036369836931443663009823367666850489308542227658522616775960384338823771191503617273436925122836687897686165554685600295902662276055705833424102417353514153707000572002419421512369303731723071612667607976469312121512504160129159566222391732301699881804105496446245435927708787532072497141480383066235272006951654883818677244287573591876463442064544908689820725566321042813635790525023862872384984365209477469437552654082761542477326312394415300299280180614928859466523451196042438867661999573601358591046384559313589118685010791612177482690644788289325223573316624396764286956961629049078217186946810653386496001580964013947879229216984358693247100468101063043582858396585539198682652298622385859279541183047032969598932969369527645500652730495078761210960920143389025359258407414598973709643983404715123951543338266742966989763628411500861998516474815607682134607238429772363992932177672668267064324983964187801249230449871069150028
def indexTape : ℕ := 149780410465544528169328699466263186741871792701425109906629895122029823286034551202423847105961873192256502320201536163848119313980920071113400562204567322828667242641846553248248865996167211352970947783047096684860466001119902551194503707877926874239572340365400095447321015967822135345467881919846601524110844419097281056550252235535837025064249133636965554114751920466895416178346050931825150129553997434537554099366798118075153055019519201138319262499292095117911522369163599830059863178133488063882264235876696443148558030503961494452252723251710272328407633118681823209679672704140092401901076090010237688076554602025986410671775049592239324498220401404054541821822455992700402248436638198544006650564977299116766350433046572313912740552946711020695093654201571240174225472981868180792732754950999387031311219288803598628180801760069463819658288480969832817222676388718689988231532993177702034270422217078314152976785151286248500897668920627478723641064372816045420307187343884335333798780133767263174230580069351748795893717874827688844767891678867299104911006443553051599591897173937618386141516129356596786716379926559792505826940419563990337738857923376556748415345565895820768741163899743013741600739042411442918678792458007
def owner (x : ℕ) : ℕ := (80263246735939308967788649605987205051926695314826899675708303978782647009962090199400655801427839769580443895000142686118979072132591576668120879731996392376176495806956875588758383052781651744610893456886 / 2^(4*x)) % 16
def mark (j l : ℕ) : ℕ := (2701929910357348756443811756140026073672533 / 2^(16*j+8*l)) % 256
def coeff (i : ℕ) : ℕ := (2607938227594391609655393257789521447228705540426657680800635925836286375715415016213178180387265384514 / 2^(2*i)) % 4

def dom := range 171
def rows := range 173
def slot (x : ℕ) (i : Ix) : ℕ := (indexTape / 2^(24*x + 8*i.val)) % 256
def byte (i j : ℕ) := (tape / 2^(24*i + 8*j)) % 256
def orig (i : ℕ) := dom.filter fun x => ∃ j ∈ range 3, byte i j = x+1
def pack (a b c : ℕ) : Row :=
  if c = 0 then {a-1,b-1} else {a-1,b-1,c-1}
def row (i : ℕ) := pack (byte i 0) (byte i 1) (byte i 2)
def base := rows.image row
def tab (x : ℕ) (i : Ix) := row (slot x i)

abbrev rowOK (i : ℕ) :=
  (0 < byte i 0 ∧ byte i 0 < byte i 1 ∧ byte i 1 ≤ 171 ∧
    (byte i 2 = 0 ∨ (byte i 1 < byte i 2 ∧ byte i 2 ≤ 171))) ∧
  (∀ x ∈ row i, x < 171 ∧ ∃ j : Ix, i = slot x j)

abbrev nodeOK (T : Table) (x : ℕ) :=
  (∀ i, slot x i < 173 ∧ x ∈ T x i ∧ (pet T x i).Nonempty) ∧
  (∀ i j, i ≠ j → Disjoint (pet T x i) (pet T x j)) ∧
  (∀ i, ∀ y ∈ pet T x i, ∃ j, ∃ z ∈ pet T x j, y ≠ z ∧ ¬ Adj T y z) ∧
  (∃ i, ∃ y ∈ pet T x i, ∃ z ∈ pet T x i, y ≠ z ∧
    ∃ j, ∃ w ∈ pet T x j, y ≠ w ∧ z ≠ w ∧ ¬ Adj T y w ∧ ¬ Adj T z w)

abbrev centerOK (T : Table) (x j : ℕ) :=
  x < 171 ∧ owner x = j ∧ Local T x ∧ (∀ i, Double (pet T x i)) ∧
    (∀ i, ∀ y ∈ pet T x i, owner y = j ∧ Local T y)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem checkRows : ∀ i ∈ rows, rowOK i := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
theorem checkNodes : ∀ x ∈ dom, nodeOK tab x := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 1024 in
theorem checkPatches : ∀ j : Fin 9,
    centerOK tab (mark j.val 0) j.val ∧ centerOK tab (mark j.val 1) j.val ∧
    Adj tab (mark j.val 0) (mark j.val 1) := by decide +kernel

theorem orig_row {n : ℕ} (hn : n ∈ rows) : orig n = row n := by
  have h := (checkRows n hn).1
  ext x
  have ex : (∃ j ∈ range 3, byte n j = x+1) ↔
      byte n 0 = x+1 ∨ byte n 1 = x+1 ∨ byte n 2 = x+1 := by
    constructor
    · rintro ⟨j,hj,he⟩
      have hj' := mem_range.mp hj
      have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases this with rfl|rfl|rfl <;> simp [he]
    · rintro (e|e|e)
      · exact ⟨0,by decide,e⟩
      · exact ⟨1,by decide,e⟩
      · exact ⟨2,by decide,e⟩
  simp only [orig,dom,mem_filter,mem_range,row,pack,show (∃ j, j < 3 ∧ byte n j = x+1) ↔
    byte n 0 = x+1 ∨ byte n 1 = x+1 ∨ byte n 2 = x+1 by simpa only [mem_range] using ex]
  split <;> simp only [mem_insert,mem_singleton] <;> omega

theorem rows_eq : rows.image orig = base :=
  image_congr (fun _ hn => orig_row hn)

theorem subD {n : ℕ} (hn : n ∈ rows) : row n ⊆ dom :=
  fun x hx => mem_range.mpr ((checkRows _ hn).2 x hx).1

theorem geo : Geometry dom base tab := by
  constructor
  · intro U hU
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hU
    exact subD hn
  · intro x hx i
    have h := (checkNodes x hx).1 i
    exact ⟨mem_image.mpr ⟨slot x i, mem_range.mpr h.1, rfl⟩,h.2.1⟩
  · intro U hU v hv
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hU
    obtain ⟨j,hj⟩ := ((checkRows n hn).2 v hv).2
    exact ⟨j,congrArg row hj⟩
  · exact fun x hx => (checkNodes x hx).2.1
  · intro x hx y hy
    obtain ⟨i,hi⟩ := hy
    obtain ⟨j,z,hz,yz,na⟩ := (checkNodes x hx).2.2.1 i y hi
    exact ⟨z,⟨j,hz⟩,yz,na⟩
  · intro x hx
    obtain ⟨i,y,hy,z,hz,yz,j,w,hw,h⟩ := (checkNodes x hx).2.2.2
    exact ⟨i,y,hy,z,hz,yz,w,⟨j,hw⟩,h⟩

theorem pn (x : ℕ) (hx : x ∈ dom) (i : Ix) : (pet tab x i).Nonempty :=
  ((checkNodes x hx).1 i).2.2

theorem card_base : base.card = 173 := by
  have inj : Set.InjOn row ↑rows := by
    intro n hn m hm he
    obtain ⟨x,hx⟩ : (row n).Nonempty := by
      refine ⟨byte n 0 - 1,?_⟩
      unfold row pack
      split <;> exact mem_insert_self _ _
    have xm : x ∈ row m := he ▸ hx
    obtain ⟨i,hi⟩ := ((checkRows n hn).2 _ hx).2
    obtain ⟨j,hj⟩ := ((checkRows m hm).2 _ xm).2
    have xd := subD hn hx
    have ij : i = j := by
      by_contra h
      apply geo.inj xd (pn x xd i) h
      exact (congrArg row hi).symm.trans (he.trans (congrArg row hj))
    rw [hi,hj,ij]
  exact (card_image_of_injOn inj).trans (card_range _)

theorem zone {j : ℕ} (h : centerOK tab x j)
    (rep : ∀ v ∈ dom, owner v = j → Twin dom C v) : Pure dom tab C x := by
  obtain ⟨xd,xj,reg,db,nbr⟩ := h
  have hx : x ∈ dom := mem_range.mpr xd
  refine ⟨hx,reg,rep x hx xj,db,?_⟩
  rintro y ⟨i,hi⟩
  exact ⟨(nbr i y hi).2,rep y (geo.inD hx hi) (nbr i y hi).1⟩

theorem tricolored (g : Game dom base tab C) : ∃ f, Proper3 base f := by
  obtain ⟨j,rep⟩ := all_twins dom C owner
  obtain ⟨hx,hy,hxy⟩ := checkPatches j
  exact g.three (zone hx rep) (zone hy rep) hxy

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
theorem two_coeff : ∀ i ∈ rows, byte i 2 = 0 → coeff i = 0 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem check_coeff : ∀ x ∈ dom,
  (coeff (slot x 0) + coeff (slot x 1) + coeff (slot x 2)) % 3 =
  if x = 9 then 1 else if x = 121 then 2 else 0 := by decide +kernel

theorem fib_eq (hx : x ∈ dom) :
    rows.filter (fun i => x ∈ row i) = {slot x 0,slot x 1,slot x 2} := by
  have valid (i : Ix) : slot x i ∈ rows ∧ x ∈ row (slot x i) :=
    ⟨mem_range.mpr ((checkNodes x hx).1 i).1,((checkNodes x hx).1 i).2.1⟩
  ext n
  simp only [mem_filter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨hn,he⟩
    obtain ⟨l,hl⟩ := ((checkRows _ hn).2 x he).2
    fin_cases l
    · exact .inl hl
    · exact .inr (.inl hl)
    · exact .inr (.inr hl)
  · rintro (rfl|rfl|rfl)
    · exact valid 0
    · exact valid 1
    · exact valid 2

theorem col_sum (hx : x ∈ dom) :
    (∑ n ∈ rows.filter (fun i => x ∈ row i), (coeff n : ZMod 3)) =
      (if x = 9 then (1 : ZMod 3) else 0) - (if x = 121 then 1 else 0) := by
  have neq (i j : Ix) (ij : i ≠ j) : slot x i ≠ slot x j :=
    fun eq => geo.inj hx (pn x hx i) ij (congrArg row eq)
  rw [fib_eq hx,sum_insert (by simp [neq 0 1 (by decide),neq 0 2 (by decide)]),
    sum_insert (by simp [neq 1 2 (by decide)]),sum_singleton,
    ← add_assoc,← Nat.cast_add,← Nat.cast_add,← ZMod.natCast_mod, check_coeff _ hx]
  by_cases a : x = 9
  · subst x
    decide
  by_cases b : x = 121
  · subst x
    decide
  simp [a,b]

theorem rainbow : ∀ u v w : ZMod 3, u ≠ v → u ≠ w → v ≠ w → u + (v + w) = 0 := by
  decide +kernel

theorem row_zero {f : ℕ → ZMod 3} (hf : Proper3 base f) {n : ℕ} (hn : n ∈ rows) :
    (coeff n : ZMod 3) * (∑ x ∈ row n, f x) = 0 := by
  by_cases hc : byte n 2 = 0
  · simp [two_coeff n hn hc]
  have h := (checkRows n hn).1
  let u := byte n 0 - 1
  let v := byte n 1 - 1
  let w := byte n 2 - 1
  have uv : u ≠ v := by unfold u v; omega
  have uw : u ≠ w := by unfold u w; omega
  have vw : v ≠ w := by unfold v w; omega
  have er : row n = {u,v,w} := by unfold row pack; rw [ite_eq_right hc]
  have mem : ({u,v,w} : Row) ∈ base := mem_image.mpr ⟨n,hn,er⟩
  have hm := hf _ mem
  have hu : u ∈ ({u,v,w} : Row) := by simp
  have hv : v ∈ ({u,v,w} : Row) := by simp
  have hw : w ∈ ({u,v,w} : Row) := by simp
  rw [er,sum_insert (by simp [uv,uw]),sum_insert (by simp [vw]),sum_singleton,
      rainbow _ _ _ (hm u hu v hv uv) (hm u hu w hw uw) (hm v hv w hw vw),mul_zero]

theorem no_color {f : ℕ → ZMod 3} (hf : Proper3 base f) : False := by
  let m (n x : ℕ) : ZMod 3 := if x ∈ row n then coeff n else 0
  have hr : ∀ n ∈ rows, (∑ x ∈ dom, m n x * f x) = 0 := by
    intro n hn
    have fil : dom.filter (fun x => x ∈ row n) = row n := by
      ext x
      exact mem_filter.trans ⟨And.right,fun h => ⟨subD hn h,h⟩⟩
    simp only [m,ite_mul,zero_mul,← sum_filter,fil,← mul_sum]
    exact row_zero hf hn
  have all : (∑ n ∈ rows, ∑ x ∈ dom, m n x * f x) = 0 := sum_eq_zero hr
  rw [sum_comm] at all
  have one (x : ℕ) (hx : x ∈ dom) :
      (∑ n ∈ rows, m n x * f x) =
        (if x = 9 then f x else 0) - (if x = 121 then f x else 0) := by
    rw [← sum_mul]
    have h : (∑ n ∈ rows, m n x) =
        (if x = 9 then (1 : ZMod 3) else 0) - (if x = 121 then 1 else 0) := by
      simpa only [sum_filter,m] using col_sum hx
    rw [h,sub_mul]
    simp only [ite_mul,one_mul,zero_mul]
  have eq := (sum_congr rfl one).symm.trans all
  rw [sum_sub_distrib,sum_ite_eq',sum_ite_eq',ite_eq_left (show 9 ∈ dom by decide),
      ite_eq_left (show 121 ∈ dom by decide)] at eq
  have h41 : row 41 ∈ base := mem_image.mpr ⟨41, by decide, rfl⟩
  exact hf _ h41 9 (by decide +kernel) 121 (by decide +kernel) (by decide) (sub_eq_zero.mp eq)

theorem solved :
    (rows.image orig).card = 173 ∧
    ∀ H : Family, H ⊆ dom.powerset → rows.image orig ⊆ H → H.card = 176 → ¬ Robust dom H := by
  rw [rows_eq]
  refine ⟨card_base,?_⟩
  intro H _ hB hm ro
  obtain ⟨C,g⟩ := makeGame geo card_base (card_range _) hB hm ro pn
  obtain ⟨_,hf⟩ := tricolored g
  exact no_color hf

end Erased

theorem Conjectures.TriangleLogSaving.Je04 : (open scoped Classical in
let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let robust := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ E ∈ H, ∀ w v : ℕ → ℝ, good D w → good D v →
    (∀ U ∈ H.erase E, sq D U w = sq D U v) → ∀ i ∈ D, w i = v i
let D := Finset.range 171
let tape : ℕ := 28909130065363589940378769380178242605963801500926375613279547741418311631938536238484260256027709690487399551283567147631629599043244397044646018938410129130422655221269790849745482387284177593992302011068400732346266456358572011624251469484379390577978019585792297794639172766306851433070970475199572450327100560581036369836931443663009823367666850489308542227658522616775960384338823771191503617273436925122836687897686165554685600295902662276055705833424102417353514153707000572002419421512369303731723071612667607976469312121512504160129159566222391732301699881804105496446245435927708787532072497141480383066235272006951654883818677244287573591876463442064544908689820725566321042813635790525023862872384984365209477469437552654082761542477326312394415300299280180614928859466523451196042438867661999573601358591046384559313589118685010791612177482690644788289325223573316624396764286956961629049078217186946810653386496001580964013947879229216984358693247100468101063043582858396585539198682652298622385859279541183047032969598932969369527645500652730495078761210960920143389025359258407414598973709643983404715123951543338266742966989763628411500861998516474815607682134607238429772363992932177672668267064324983964187801249230449871069150028
let cell := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 3, (tape / 2^(24*i + 8*j)) % 256 = x+1
let base := (Finset.range 173).image cell
base.card = 173 ∧
  ∀ H : Finset (Finset ℕ), H ⊆ D.powerset → base ⊆ H →
    H.card = 176 → ¬ robust D H) := by
  exact Erased.solved
