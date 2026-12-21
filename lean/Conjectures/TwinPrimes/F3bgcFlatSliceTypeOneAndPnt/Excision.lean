import Conjectures.TwinPrimes.F3bgcFlatSliceTypeOneAndPnt.Moment

/-
SPDX-License-Identifier: Apache-2.0
Removing short coordinates and large square factors by averaging translations.
-/

open Polynomial Finset
open scoped Classical
noncomputable section
namespace FlatThree
open FlatThree.Frame

variable {n k r H D i j m : ℕ} {p z : Pt} {d b a c y : R}

theorem shift_average {A B : Type} [AddCommGroup A] [DecidableEq A]
    (s : Finset A) (P : A → Prop) [DecidablePred P] (t : Finset B) (F : B → A)
    (ht : t.card = 3^i) (hf : ∀ x ∈ s, ∀ a ∈ t, x+F a ∈ s)
    (hc : ∀ x ∈ s, (t.filter (fun a => P (x+F a))).card ≤ 3^j)
    (hle : m+j ≤ i) : (s.filter P).card * 3^m ≤ s.card := by
  have he : ∑ x ∈ s, (t.filter (fun a => P (x+F a))).card = 3^i * (s.filter P).card := by
    simp only [count_eq]
    rw [sum_comm]
    have h (a : B) (ha : a ∈ t) :
        ∑ x ∈ s, (if P (x+F a) then 1 else 0 : ℕ) =
          ∑ x ∈ s, (if P x then 1 else 0 : ℕ) :=
      sum_translate s (fun x => if P x then 1 else 0) (F a) (fun x hx => hf x hx a ha)
    rw [sum_const_nat h,ht]
  have h := sum_le_card_nsmul _ _ _ hc
  rw [he,smul_eq_mul,mul_comm (3^i)] at h
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 3^j by positivity)
  rw [mul_assoc, ← pow_add]
  exact (Nat.mul_le_mul_left _ (nPow hle)).trans h

theorem sol_move (hp : p ∈ sol n d b) (hz : d ∣ G z) (ha : a ∈ V i)
    (hm : height z + i ≤ n/3) : p + scale a z ∈ sol n d b := by
  refine sol_shift hp ?_ (sq_scale ha hm)
  rw [G_scale]
  exact dvd_mul_of_dvd_right hz _

theorem y_move (f : FlatThree.Frame) (p z : Pt) (a : R) :
    f.y (p + scale a z) = f.y p + a * f.y z := by
  rw [Frame.y,area_add,area_scale]; rfl

theorem one_small {u v : R} (hc : c ≠ 0) (ha : a ≠ 0)
    (hm : m ≤ c.natDegree + a.natDegree)
    (hu : y + c*u*a ∈ V m) (hv : y + c*v*a ∈ V m) : u = v := by
  by_contra h
  have hs := vSub hu hv
  rw [show y + c*u*a - (y + c*v*a) = c*(u-v)*a by ring] at hs
  have hn := sub_ne_zero.mpr h
  have hl := vLt hs (mul_ne_zero (mul_ne_zero hc hn) ha)
  rw [natDegree_mul (mul_ne_zero hc hn) ha,natDegree_mul hc hn] at hl
  omega

def tiny (n D k : ℕ) (f : FlatThree.Frame) (p : Pt) : Prop :=
  f.y p ∈ V (n/3 + D/2 - 200*k)

def unstable (H : ℕ) (f : FlatThree.Frame) (p : Pt) : Prop :=
  f.u.2 ≠ 0 ∧ p.2 ∈ V (f.w.2.natDegree+H)

def heavy (k : ℕ) (y : R) : Prop :=
  ∃ s : R, s.Monic ∧ 300*k ≤ s.natDegree ∧ s^2 ∣ y

def removed (n D H k : ℕ) (f : FlatThree.Frame) (p : Pt) : Prop :=
  tiny n D k f p ∨ unstable H f p ∨ heavy k (f.y p)

def nice (D k : ℕ) (a : R) : Prop :=
  a ≠ 0 ∧ a.natDegree ≤ D+60*k ∧
    ∃ c : R, Squarefree c ∧ c ∣ a ∧ D ≤ c.natDegree + 48*k

theorem choose_second (hk : 10 ≤ k) (hd : d ∈ M D) (hr : Regular D k d) :
    ∃ z, height z ≤ D/2+60*k ∧ d ∣ G z ∧ nice D k ((pick d).y z) := by
  have h : (pick d).Short d := short_of_mem hd
  have h₁ := ht_short hd
  have h₂ := (pick d).ag
  obtain ⟨hg,ha⟩ := hr
  obtain ⟨z,hz,hz',hn⟩ := h.second hd (m := D/2+60*k) (by omega) (by omega)
  obtain ⟨c,hc,hc',hdv⟩ := h.divisor
  rw [(mMem.mp hd).2] at hc'
  have hs := sq_le hz
  exact ⟨z,hs,hz',hn,(area_degree _ _).trans (by omega),c,hc,hdv z hz',by omega⟩

theorem tiny_card (hl : Level n D r k H) (hz : d ∣ G z) (hz' : height z ≤ D/2+60*k)
    (ha : nice D k ((pick d).y z)) (b : R) :
    ((sol n d b).filter (tiny n D k (pick d))).card * 3^(20*k) ≤ (sol n d b).card := by
  let t := n/3-D/2-80*k
  have ht : D/2+t+80*k = n/3 := by have := hl.slack; unfold t; omega
  refine shift_average _ _ (V (20*k)) (fun u => scale (X^t * u) z)
    (vCard _) ?_ (j := 0) ?_ le_rfl
  · intro p hp u hu
    exact sol_move hp hz (vMul ((natDegree_X_pow _).le) hu le_rfl) (by omega)
  · intro p _
    rw [pow_zero]
    refine card_le_one.mpr fun u hu v hv => ?_
    have h₁ := (mem_filter.mp hu).2
    have h₂ := (mem_filter.mp hv).2
    unfold tiny at h₁ h₂
    rw [y_move] at h₁ h₂
    refine one_small (pow_ne_zero t X_ne_zero) ha.1 ?_ h₁ h₂
    obtain ⟨c,_,hc,hc'⟩ := ha.2.2
    have := natDegree_le_of_dvd hc ha.1
    rw [natDegree_X_pow]
    omega

theorem unstable_card (hl : Level n D r k H) (hd : d ∈ M D) (b : R) :
    ((sol n d b).filter (unstable H (pick d))).card * 3^(20*k) ≤ (sol n d b).card := by
  let f := pick d
  have hw : height f.w ≤ D/2 := by
    change (pick d).α ≤ D/2
    have := ht_short hd
    omega
  refine shift_average _ _ (V (20*k)) (fun u => scale (X^H * u) f.w)
    (vCard _) ?_ (j := 0) ?_ le_rfl
  · intro p hp u hu
    exact sol_move hp (short_of_mem hd).1 (vMul ((natDegree_X_pow _).le) hu le_rfl)
      (by have := hl.room; change height f.w + _ ≤ _; omega)
  · intro p _
    rw [pow_zero]
    refine card_le_one.mpr fun u hu v hv => ?_
    have hn : f.w.2 ≠ 0 := mul_ne_zero f.gn (mem_filter.mp hu).2.1
    exact one_small (y := p.2) (pow_ne_zero H X_ne_zero) hn
      (by rw [natDegree_X_pow,add_comm]) (mem_filter.mp hu).2.2 (mem_filter.mp hv).2.2

def wr (a y : R) := a*derivative y - derivative a*y
def wrAt (a y t : R) := wr a y + a^2 * t^3

theorem wr_shift (a y u t : R) : wr a (y + G (u,t)*a) = wrAt a y t := by
  unfold wrAt wr
  rw [derivative_add,derivative_mul,deriv_G]
  dsimp
  ring

theorem wr_dvd {s : R} (hs : s^2 ∣ y) (a : R) : s ∣ wr a y := by
  obtain ⟨u,rfl⟩ := hs
  unfold wr
  rw [pow_two,derivative_mul,derivative_mul]
  have h := dvd_mul_of_dvd_left (dvd_mul_right s s) u
  exact dvd_sub (dvd_mul_of_dvd_right (dvd_add
    (dvd_mul_of_dvd_left (dvd_add (dvd_mul_left _ _) (dvd_mul_right _ _)) _)
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)) _) (dvd_mul_of_dvd_right h _)

theorem wr_degree (a y t : R) :
    (wrAt a y t).natDegree ≤ max (a.natDegree+y.natDegree) (2*a.natDegree + 3*t.natDegree) := by
  unfold wrAt wr
  refine (natDegree_add_le _ _).trans (max_le_max ?_ ?_)
  · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le_of_le le_rfl ((natDegree_derivative_le _).trans (Nat.sub_le _ _))
    · exact natDegree_mul_le_of_le ((natDegree_derivative_le _).trans (Nat.sub_le _ _)) le_rfl
  · exact natDegree_mul_le_of_le (natDegree_pow _ _).le (natDegree_pow _ _).le

theorem cube_inj {u v : R} (h : u^3 = v^3) : u = v := by
  have he : G (u,0) = G (v,0) := by simp [G,h]
  exact (Prod.mk.inj (G_inj he)).1

theorem wr_inj (ha : a ≠ 0) (y : R) {u v : R} (h : wrAt a y u = wrAt a y v) : u = v :=
  cube_inj (mul_left_cancel₀ (pow_ne_zero _ ha) (add_left_cancel h))

theorem heavy_inj (hk : 10 ≤ k) (ha : nice D k a) {u v s t : R}
    (hu : u ∈ V (20*k)) (hv : v ∈ V (20*k)) (hs : 300*k ≤ s.natDegree)
    (h₁ : s^2 ∣ y + G (u,t)*a) (h₂ : s^2 ∣ y + G (v,t)*a) : u = v := by
  by_contra h
  have hd := dvd_sub h₁ h₂
  rw [show y + G (u,t)*a - (y + G (v,t)*a) = a*(u^3-v^3) by unfold G; dsimp; ring] at hd
  obtain ⟨hn,hm,c,hc,hca,hc'⟩ := ha
  obtain ⟨e,rfl⟩ := hca
  rw [mul_assoc] at hd
  have he := right_ne_zero_of_mul hn
  have hi : u^3 - v^3 ≠ 0 := sub_ne_zero.mpr (fun hg => h (cube_inj hg))
  have hh := natDegree_le_of_dvd (sf_sq_dvd hc hd) (mul_ne_zero he hi)
  rw [natDegree_mul hc.ne_zero he] at hm
  have hl := natDegree_mul_le (p := e) (q := u^3-v^3)
  have hv' := natDegree_sub_le (u^3) (v^3)
  rw [natDegree_pow,natDegree_pow] at hv'
  have := vLe hu
  have := vLe hv
  omega

theorem heavy_slice (hl : Level n D r k H) (ha : nice D k a)
    (hy : y.natDegree ≤ n) {t : R} (ht : t ∈ V (20*k)) :
    ((V (20*k)).filter (fun u => heavy k (y + G (u,t)*a))).card ≤
      3^k + if wrAt a y t = 0 then 3^(20*k) else 0 := by
  by_cases hw : wrAt a y t = 0
  · rw [ite_eq_left hw]
    exact (card_filter_le _ _).trans ((vCard _).le.trans (Nat.le_add_left _ _))
  rw [ite_eq_right hw,add_zero]
  have hd : (wrAt a y t).natDegree ≤ 20*n := by
    refine (wr_degree _ _ _).trans ?_
    have := ha.2.1
    have := hl.slack
    have := vLe ht
    omega
  refine cover (fun u s => 300*k ≤ s.natDegree ∧ s^2 ∣ y + G (u,t)*a)
    (hl.small.div _ hw hd) ?_ (j := 0) ?_ le_rfl
  · intro u hu
    obtain ⟨s,hm,hs,hs'⟩ := (mem_filter.mp hu).2
    refine ⟨s,(div_mem hw).mpr ⟨hm,?_⟩,hs,hs'⟩
    rw [← wr_shift a y u t]
    exact wr_dvd hs' a
  · intro s _ v hv
    rw [pow_zero]
    exact card_le_one.mpr fun u h v h' => heavy_inj hl.small.big ha
      (mem_filter.mp (hv _ h).1).1 (mem_filter.mp (hv _ h').1).1
      (hv _ h).2.1 (hv _ h).2.2 (hv _ h').2.2

theorem heavy_box (hl : Level n D r k H) (ha : nice D k a) (hy : y.natDegree ≤ n) :
    ((sq (20*k)).filter (fun z => heavy k (y + G (z.2,z.1)*a))).card ≤ 3^(22*k) := by
  rw [sq, filter_product (fun t u => heavy k (y + G (u,t)*a))]
  have hw : ((V (20*k)).filter (fun t => wrAt a y t = 0)).card ≤ 1 :=
    card_le_one.mpr fun u hu v hv =>
      wr_inj ha.1 y ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)
  refine (sum_le_sum (fun t ht => heavy_slice hl ha hy ht)).trans ?_
  rw [sum_add_distrib, ← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,vCard]
  refine (Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ hw)).trans ?_
  rw [one_mul, ← pow_add]
  have h₁ : 3^(20*k) ≤ (3:ℕ)^(20*k+k) := nPow (by omega)
  have h₂ := nPow (show 20*k+k+1 ≤ 22*k by have := hl.small.big; omega)
  rw [pow_succ] at h₂
  omega

theorem heavy_card (hl : Level n D r k H) (hd : d ∈ M D) (hz : d ∣ G z)
    (hz' : height z ≤ D/2+60*k) (ha : nice D k ((pick d).y z)) (b : R) :
    ((sol n d b).filter (fun p => heavy k ((pick d).y p))).card * 3^(18*k) ≤
      (sol n d b).card := by
  refine shift_average _ _ (sq (20*k)) (fun v => scale (G (v.2,v.1)) z)
    (sq_card _) ?_ (j := 22*k) ?_ (by omega)
  · intro p hp v hv
    have hv' : (v.2,v.1) ∈ sq (20*k) := mem_product.mpr (mem_product.mp hv).symm
    exact sol_move hp hz (vOfLe (G_degree (v.2,v.1)))
      (by have := sq_le hv'; have := hl.slack; have := hl.small.big; omega)
  · intro p hp
    have hy : ((pick d).y p).natDegree ≤ n := by
      refine (area_degree _ _).trans ?_
      have := hl.slack
      have := box_ht (sol_mem.mp hp).1
      have := ht_short hd
      have := (pick d).ag
      omega
    simp only [y_move]
    exact heavy_box hl ha hy

theorem count_or {A : Type} (s : Finset A) (P Q : A → Prop)
    [DecidablePred P] [DecidablePred Q] :
    (s.filter (fun a => P a ∨ Q a)).card ≤ (s.filter P).card + (s.filter Q).card := by
  rw [count_eq,count_eq,count_eq,← sum_add_distrib]
  exact sum_le_sum fun a _ => by split_ifs <;> simp_all

theorem removed_card (hl : Level n D r k H) (hd : d ∈ M D) (hr : Regular D k d) (b : R) :
    ((sol n d b).filter (removed n D H k (pick d))).card * 3^(17*k) ≤ (sol n d b).card := by
  obtain ⟨z,hz',hz,ha⟩ := choose_second hl.small.big hd hr
  have ht := tiny_card hl hz hz' ha b
  have hu := unstable_card hl hd b
  have hv := heavy_card hl hd hz hz' ha b
  let s := sol n d b
  let f := pick d
  have hfilter : (sol n d b).filter (removed n D H k (pick d)) =
      s.filter (fun p => tiny n D k f p ∨ unstable H f p ∨ heavy k (f.y p)) := by
    ext p
    rw [mem_filter,mem_filter]; rfl
  rw [hfilter]
  have he := (count_or s (tiny n D k f) (fun p => unstable H f p ∨ heavy k (f.y p))).trans
    (Nat.add_le_add_left (count_or s (unstable H f) (fun p => heavy k (f.y p))) _)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 3 by decide)
  rw [mul_assoc, ← pow_succ]
  refine (Nat.mul_le_mul he (nPow (show 17*k+1 ≤ 18*k by have := hl.small.big; omega))).trans ?_
  have h₁ := (Nat.mul_le_mul_left _ (nPow (show 18*k ≤ 20*k by omega))).trans ht
  have h₂ := (Nat.mul_le_mul_left _ (nPow (show 18*k ≤ 20*k by omega))).trans hu
  rw [add_mul,add_mul]
  exact (Nat.add_le_add h₁ (Nat.add_le_add h₂ hv)).trans (by omega)

end FlatThree
