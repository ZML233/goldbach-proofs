import Mathlib

namespace HpzVisible
open Finset

abbrev Pt := ℕ × ℕ

def line (x y z : Pt) :=
  ((y.1 : ℤ)-x.1)*((z.2 : ℤ)-x.2) = ((z.1 : ℤ)-x.1)*((y.2 : ℤ)-x.2)

abbrev edge (x y : Pt) := x.1 < y.1 ∧ Nat.Coprime (y.1 - x.1) (Nat.dist x.2 y.2)

lemma divideGap (x y g : ℕ) (hd : g ∣ Nat.dist x y) :
    ∃ z, z ≤ max x y ∧ Nat.dist z y = Nat.dist x y / g ∧
      ((y:ℤ)-x) = (g:ℤ)*((y:ℤ)-z) := by
  rcases le_total x y with h|h
  · rw [Nat.dist_eq_sub_of_le h] at hd ⊢
    have hl := Nat.div_le_self (y-x) g
    let r := (y-x)/g
    have hr : r ≤ y := by unfold r; omega
    refine ⟨y-r,(Nat.sub_le _ _).trans (le_max_right _ _),?_,?_⟩
    · rw [Nat.dist_eq_sub_of_le (Nat.sub_le y r), Nat.sub_sub_self hr]
    · rw [← Int.ofNat_sub h,← Int.ofNat_sub (Nat.sub_le y r)]
      norm_cast
      rw [Nat.sub_sub_self hr,Nat.mul_div_cancel' hd]
  · rw [Nat.dist_eq_sub_of_le_right h] at hd ⊢
    have hl := Nat.div_le_self (x-y) g
    let r := (x-y)/g
    refine ⟨y+r,by unfold r; omega,?_,?_⟩
    · rw [Nat.dist_eq_sub_of_le_right (Nat.le_add_right _ _)]
      simp [r]
    · have e : (g:ℤ)*r = (x:ℤ)-y := by
        rw [← Int.ofNat_sub h]
        exact_mod_cast Nat.mul_div_cancel' hd
      push_cast
      linear_combination e

lemma step {p : ℕ} [Fact p.Prime] {x y : Pt} {A B : ℕ} {d z : ZMod p}
    (ha : A < p) (hxy : x.1 < y.1) (hy : y.1 ≤ A)
    (hx2 : x.2 ≤ B) (hy2 : y.2 ≤ B)
    (ex : d * (x.1 : ZMod p) - x.2 = z) (ey : d * (y.1 : ZMod p) - y.2 = z) :
    ∃ w : Pt, w.1 ≤ A ∧ w.2 ≤ B ∧ d * (w.1 : ZMod p) - w.2 = z ∧ edge w y ∧ line y w x := by
  let a := y.1-x.1
  let b := Nat.dist x.2 y.2
  let g := Nat.gcd a b
  let r := a/g
  have ap : 0 < a := by unfold a; omega
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ ap
  have gle : g ≤ a := Nat.gcd_le_left _ ap
  have rp : 0 < r := Nat.div_pos gle gp
  have ry : r ≤ y.1 := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  have gr : g*r = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  obtain ⟨q,hq,hb,e2⟩ := divideGap x.2 y.2 g (Nat.gcd_dvd_right _ _)
  let w : Pt := (y.1-r,q)
  have e1 : ((y.1:ℤ)-x.1) = (g:ℤ)*((y.1:ℤ)-w.1) := by
    change ((y.1:ℤ)-x.1) = (g:ℤ)*((y.1:ℤ)-↑(y.1-r))
    rw [← Int.ofNat_sub hxy.le,← Int.ofNat_sub (Nat.sub_le _ _),Nat.sub_sub_self ry]
    exact_mod_cast gr.symm
  change ((y.2:ℤ)-x.2) = (g:ℤ)*((y.2:ℤ)-w.2) at e2
  refine ⟨w,by unfold w; simp; omega,by exact hq.trans (max_le hx2 hy2),?_,?_,?_⟩
  · have gn : (g : ZMod p) ≠ 0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      intro e
      have := Nat.le_of_dvd gp e
      unfold a at gle
      omega
    have v1 := congrArg (fun n : ℤ => (n : ZMod p)) e1
    have v2 := congrArg (fun n : ℤ => (n : ZMod p)) e2
    push_cast at v1 v2
    apply mul_left_cancel₀ gn
    linear_combination d*v1 - v2 + ex + ((g:ZMod p)-1)*ey
  · change y.1-r < y.1 ∧ Nat.Coprime (y.1 - (y.1-r)) (Nat.dist q y.2)
    rw [Nat.sub_sub_self ry,hb]
    exact ⟨by omega,Nat.coprime_div_gcd_div_gcd gp⟩
  · unfold line
    linear_combination ((w.1:ℤ)-y.1)*(-e2) + ((w.2:ℤ)-y.2)*e1

lemma absGap (x y : ℕ) : ((x:ℤ)-y).natAbs = Nat.dist x y := by
  rcases le_total x y with h|h
  · rw [Nat.dist_eq_sub_of_le h]
    omega
  · rw [Nat.dist_eq_sub_of_le_right h]
    omega

lemma pred_le {x y z : Pt} (hxy : edge x y) (hz : z.1 < y.1) (hl : line y x z) :
    z.1 ≤ x.1 := by
  have h1 := hxy.1
  have hc := hxy.2
  unfold line at hl
  have he := congrArg Int.natAbs hl
  rw [Int.natAbs_mul,Int.natAbs_mul,absGap,absGap,absGap,absGap,
    Nat.dist_eq_sub_of_le h1.le,Nat.dist_eq_sub_of_le hz.le] at he
  have hd : y.1 - x.1 ∣ y.1 - z.1 :=
    hc.dvd_of_dvd_mul_right ⟨Nat.dist z.2 y.2,he.symm⟩
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hz) hd
  omega


end HpzVisible


namespace HpzTails
open Finset

lemma gap_sum (A : ℕ) (f : ℕ → ℕ) :
    (∑ x ∈ range (A+1), ∑ y ∈ range (A+1), if x < y then f (y-x) else 0) =
      ∑ a ∈ Icc 1 A, (A+1-a) * f a := by
  have h (x : ℕ) :
      (∑ y ∈ range (A+1), if x < y then f (y-x) else 0) =
      ∑ a ∈ Icc 1 A, if x < A+1-a then f a else 0 := by
    rw [←sum_filter,←sum_filter]
    apply sum_nbij' (fun y => y-x) (fun a => a+x)
    all_goals simp only [mem_filter,mem_range,mem_Icc]
    all_goals intros
    all_goals try omega
    trivial
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro a ha
  rw [←sum_filter]
  have hf : (range (A+1)).filter (fun x => x < A+1-a) = range (A+1-a) := by
    ext
    simp only [mem_filter,mem_range]
    omega
  rw [hf,sum_const,card_range,smul_eq_mul]

lemma gap_abs (A : ℕ) (f : ℕ → ℕ) :
    (∑ x ∈ range (A+1), ∑ y ∈ range (A+1), if x ≠ y then f (Nat.dist x y) else 0) =
      2 * ∑ a ∈ Icc 1 A, (A+1-a) * f a := by
  rw [two_mul,←gap_sum]
  conv_rhs => rhs; rw [sum_comm]
  rw [←sum_add_distrib]
  refine sum_congr rfl ?_
  intro x hx
  rw [←sum_add_distrib]
  refine sum_congr rfl ?_
  intro y hy
  rcases lt_trichotomy x y with h|rfl|h
  · simp [h,h.ne,h.not_gt,Nat.dist_eq_sub_of_le h.le]
  · simp
  · simp [h,h.ne',h.not_gt,Nat.dist_eq_sub_of_le_right h.le]

lemma scale_sum (A B r : ℕ) (hr : 0 < r) :
    (∑ a ∈ Icc 1 A, ∑ b ∈ Icc 1 B,
      if Nat.gcd a b = r then (A+1-a)*(B+1-b) else 0) =
    ∑ a ∈ Icc 1 A, ∑ b ∈ Icc 1 B,
      if Nat.Coprime a b then (A+1-r*a)*(B+1-r*b) else 0 := by
  let H := Icc 1 A ×ˢ Icc 1 B
  have e : (∑ t ∈ H, if Nat.Coprime t.1 t.2 then
      (A+1-r*t.1)*(B+1-r*t.2) else 0) =
    (∑ t ∈ H, if Nat.Coprime t.1 t.2 ∧ r*t.1 ≤ A ∧ r*t.2 ≤ B then
      (A+1-r*t.1)*(B+1-r*t.2) else 0) := by
    refine sum_congr rfl ?_
    rintro ⟨a,b⟩ _
    simp only
    by_cases h : r*a ≤ A
    · by_cases h' : r*b ≤ B
      · simp [h,h']
      · simp [h',show B+1-r*b=0 by omega]
    · simp [h,show A+1-r*a=0 by omega]
  rw [←sum_product',←sum_product',e,←sum_filter,←sum_filter]
  symm
  refine sum_bij (fun t _ => (r*t.1,r*t.2)) ?_ ?_ ?_ ?_
  · rintro ⟨a,b⟩ ht
    simp only [H,mem_filter,mem_product,mem_Icc] at ht ⊢
    obtain ⟨⟨⟨ha,_⟩,⟨hb,_⟩⟩,hc,hu,hv⟩ := ht
    rw [Nat.gcd_mul_left,hc.gcd_eq_one,mul_one]
    exact ⟨⟨⟨Nat.mul_pos hr ha,hu⟩,⟨Nat.mul_pos hr hb,hv⟩⟩,rfl⟩
  · rintro ⟨a,b⟩ _ ⟨x,y⟩ _ h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨Nat.eq_of_mul_eq_mul_left hr h.1,Nat.eq_of_mul_eq_mul_left hr h.2⟩
  · rintro ⟨a,b⟩ ht
    simp only [mem_filter,mem_product,mem_Icc] at ht
    obtain ⟨⟨⟨ha,ha'⟩,⟨hb,hb'⟩⟩,hg⟩ := ht
    have da : r ∣ a := hg ▸ Nat.gcd_dvd_left a b
    have db : r ∣ b := hg ▸ Nat.gcd_dvd_right a b
    have ra := Nat.mul_div_cancel' da
    have rb := Nat.mul_div_cancel' db
    refine ⟨(a/r,b/r),?_,by simp [ra,rb]⟩
    simp only [H,mem_filter,mem_product,mem_Icc,ra,rb]
    have hcop := Nat.coprime_div_gcd_div_gcd (show 0 < Nat.gcd a b by omega)
    rw [hg] at hcop
    exact ⟨⟨⟨Nat.div_pos (Nat.le_of_dvd ha da) hr,(Nat.div_le_self _ _).trans ha'⟩,
      ⟨Nat.div_pos (Nat.le_of_dvd hb db) hr,(Nat.div_le_self _ _).trans hb'⟩⟩,
      hcop,ha',hb'⟩
  · intros; rfl

lemma all_pairs (A B r : ℕ) (hr : 0 < r) :
    let G := range (A+1) ×ˢ range (B+1)
    (∑ t ∈ G ×ˢ G, if t.1.1 < t.2.1 ∧ t.1.2 ≠ t.2.2 ∧
      Nat.gcd (t.2.1 - t.1.1) (Nat.dist t.1.2 t.2.2) = r then 1 else 0) =
    2 * ∑ a ∈ Icc 1 A, ∑ b ∈ Icc 1 B,
      if Nat.Coprime a b then (A+1-r*a)*(B+1-r*b) else 0 := by
  intro G
  let f := fun a b : ℕ => if Nat.gcd a b = r then 1 else 0
  let h := fun a : ℕ => ∑ i ∈ range (B+1), ∑ j ∈ range (B+1),
    if i ≠ j then f a (Nat.dist i j) else 0
  have hh (a : ℕ) : h a = 2 * ∑ b ∈ Icc 1 B, (B+1-b) * f a b := gap_abs B (f a)
  rw [←scale_sum _ _ _ hr]
  refine Eq.trans ?_ ((gap_sum A h).trans ?_)
  · unfold G
    simp only [sum_product]
    refine sum_congr rfl ?_
    intro x hx
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro y hy
    by_cases hxy : x < y
    · simp only [hxy,true_and,ite_true,h,f,ite_and]
    · simp [hxy]
  · rw [mul_sum]
    refine sum_congr rfl ?_
    intro a ha
    rw [hh,mul_left_comm,mul_sum]
    congr 1
    refine sum_congr rfl ?_
    intro b hb
    simp only [f]
    split <;> simp

lemma nz_count {p : ℕ} [Fact p.Prime] (x y i j : ℕ) (hxy : x < y)
    (hy : y < p) (hi : i < p) (hj : j < p) :
    (∑ d ∈ (univ : Finset (ZMod p)).erase 0, ∑ z : ZMod p,
      if d*x-i = z ∧ d*y-j = z then 1 else 0) = (if i ≠ j then 1 else 0 : ℕ) := by
  have cast_iff (a b : ℕ) (ha : a < p) (hb : b < p) :
      (a : ZMod p) = b ↔ a=b := by
    constructor
    · intro e
      have h := congrArg ZMod.val e
      rwa [ZMod.val_natCast_of_lt ha,ZMod.val_natCast_of_lt hb] at h
    · rintro rfl; rfl
  have ne : (x : ZMod p) - y ≠ 0 := sub_ne_zero.mpr
    (fun he => hxy.ne ((cast_iff x y (hxy.trans hy) hy).mp he))
  let a := ((i:ZMod p)-j)/(x-y)
  have step (d : ZMod p) :
      (∑ z : ZMod p, if d*x-i = z ∧ d*y-j = z then 1 else 0) =
        (if a = d then 1 else 0 : ℕ) := by
    have e : d*y-j = d*x-i ↔ a = d := by
      unfold a
      rw [div_eq_iff ne]
      constructor <;> intro h <;> linear_combination h
    simp only [ite_and]
    rw [sum_ite_eq,ite_eq_left (mem_univ _)]
    simp only [e]
  simp_rw [step]
  rw [sum_ite_eq]
  simp [a,div_eq_zero_iff,ne,sub_eq_zero,cast_iff i j hi hj]

theorem global_count {p : ℕ} [Fact p.Prime] {A B : ℕ} (ha : A < p) (hb : B < p)
    (r : ℕ) (hr : 0 < r) :
    let G := range (A+1) ×ˢ range (B+1)
    let F := fun (d z : ZMod p) => G.filter fun x => d * (x.1 : ZMod p) - x.2 = z
    (∑ d ∈ (univ : Finset (ZMod p)).erase 0, ∑ z : ZMod p,
      (((F d z) ×ˢ (F d z)).filter fun t => t.1.1 < t.2.1 ∧
      Nat.gcd (t.2.1 - t.1.1) (Nat.dist t.1.2 t.2.2) = r).card) =
    2 * ∑ a ∈ Icc 1 A, ∑ b ∈ Icc 1 B,
      if Nat.Coprime a b then (A+1-r*a)*(B+1-r*b) else 0 := by
  intro G F
  let prop := fun t : (ℕ × ℕ) × (ℕ × ℕ) => t.1.1 < t.2.1 ∧
      Nat.gcd (t.2.1 - t.1.1) (Nat.dist t.1.2 t.2.2) = r
  let (t : (ℕ × ℕ) × (ℕ × ℕ)) : Decidable (prop t) := by unfold prop; infer_instance
  let L := fun d z : ZMod p => fun t : (ℕ × ℕ) × (ℕ × ℕ) =>
    if prop t then if d*t.1.1-t.1.2 = z ∧ d*t.2.1-t.2.2 = z then (1:ℕ) else 0 else 0
  have e (d z : ZMod p) :
      (((F d z) ×ˢ (F d z)).filter fun t => t.1.1 < t.2.1 ∧
      Nat.gcd (t.2.1 - t.1.1) (Nat.dist t.1.2 t.2.2) = r).card =
        ∑ t ∈ G ×ˢ G, L d z t := by
    unfold L
    rw [←sum_filter,sum_boole,Nat.cast_id]
    congr 1
    ext t
    simp only [F,mem_filter,mem_product,prop]
    tauto
  have e' (d : ZMod p) : (∑ z : ZMod p, ∑ t ∈ G ×ˢ G, L d z t) =
      ∑ t ∈ G ×ˢ G, ∑ z : ZMod p, L d z t := sum_comm
  simp_rw [e,e']
  rw [sum_comm,← all_pairs _ _ _ hr]
  refine sum_congr rfl ?_
  rintro ⟨⟨x,i⟩,⟨y,j⟩⟩ ht
  simp only [mem_product,mem_range] at ht
  simp only [L,prop]
  by_cases hc : x < y ∧ Nat.gcd (y-x) (Nat.dist i j) = r
  · simp only [hc,true_and,and_true,ite_true]
    exact nz_count (p:=p) x y i j hc.1 (by omega) (by omega) (by omega)
  simp only [hc,ite_false,sum_const_zero]
  split <;> tauto

end HpzTails

namespace HpzTails
open Finset HpzVisible

lemma collinear {p : ℕ} [Fact p.Prime] {x y w : Pt} {A B : ℕ} {d z : ZMod p}
    (hab : A*B < p) (hxw : x.1 ≤ w.1) (hwy : w.1 ≤ y.1)
    (hy : y.1 ≤ A) (hx2 : x.2 ≤ B) (hy2 : y.2 ≤ B) (hw2 : w.2 ≤ B)
    (ex : d * (x.1 : ZMod p) - x.2 = z) (ey : d * (y.1 : ZMod p) - y.2 = z)
    (ew : d * (w.1 : ZMod p) - w.2 = z) : line y w x := by
  have hxy := hxw.trans hwy
  have e : (((w.1-x.1)*y.2 + (y.1-w.1)*x.2 : ℕ) : ZMod p) =
      (((y.1-x.1)*w.2 : ℕ) : ZMod p) := by
    push_cast [Nat.cast_sub hxw,Nat.cast_sub hwy,Nat.cast_sub hxy]
    linear_combination -((w.1:ZMod p)-x.1)*ey - ((y.1:ZMod p)-w.1)*ex +
      ((y.1:ZMod p)-x.1)*ew
  have hl : (w.1-x.1)*y.2 + (y.1-w.1)*x.2 < p := by
    refine lt_of_le_of_lt ?_ hab
    refine (Nat.add_le_add (Nat.mul_le_mul_left _ hy2) (Nat.mul_le_mul_left _ hx2)).trans ?_
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have hr : (y.1-x.1)*w.2 < p :=
    lt_of_le_of_lt (Nat.mul_le_mul ((Nat.sub_le _ _).trans hy) hw2) hab
  have eq := congrArg ZMod.val e
  rw [ZMod.val_natCast_of_lt hl,ZMod.val_natCast_of_lt hr] at eq
  have eq' := congrArg (fun n : ℕ => (n:ℤ)) eq
  push_cast [Nat.cast_sub hxw,Nat.cast_sub hwy,Nat.cast_sub hxy] at eq'
  unfold line
  linear_combination -eq'

structure Good (S : Finset Pt) : Prop where
  inj : ∀ x ∈ S, ∀ y ∈ S, x.1 = y.1 → x = y
  step : ∀ x ∈ S, ∀ y ∈ S, x.1 < y.1 → ∃ w ∈ S, edge w y ∧ line y w x
  flat : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x.1 < y.1 → z.1 < y.1 → line y x z

lemma good {p : ℕ} [Fact p.Prime] {A B : ℕ}
    (ha : A < p) (hb : B < p) (hab : A*B < p) (d z : ZMod p) :
    Good ((range (A+1) ×ˢ range (B+1)).filter fun x => d * (x.1 : ZMod p) - x.2 = z) := by
  let S := (range (A+1) ×ˢ range (B+1)).filter fun x => d * (x.1 : ZMod p) - x.2 = z
  have spec (x : Pt) :
      x ∈ S ↔ (x.1 ≤ A ∧ x.2 ≤ B) ∧ d * (x.1 : ZMod p) - x.2 = z := by simp [S]
  constructor
  · intro x hx y hy e
    obtain ⟨⟨_,hx2⟩,ex⟩ := (spec x).mp hx
    obtain ⟨⟨_,hy2⟩,ey⟩ := (spec y).mp hy
    rw [e] at ex
    have eq : (x.2 : ZMod p) = y.2 := sub_right_inj.mp (ex.trans ey.symm)
    apply Prod.ext e
    have he := congrArg ZMod.val eq
    rw [ZMod.val_natCast_of_lt (hx2.trans_lt hb),ZMod.val_natCast_of_lt (hy2.trans_lt hb)] at he
    exact he
  · intro x hx y hy hxy
    obtain ⟨⟨_,hx2⟩,ex⟩ := (spec x).mp hx
    obtain ⟨⟨hy1,hy2⟩,ey⟩ := (spec y).mp hy
    obtain ⟨w,h1,h2,hw,he,hl⟩ := HpzVisible.step ha hxy hy1 hx2 hy2 ex ey
    exact ⟨w,(spec w).mpr ⟨⟨h1,h2⟩,hw⟩,he,hl⟩
  · intro x hx y hy w hw hxy hwy
    obtain ⟨⟨_,hx2⟩,ex⟩ := (spec x).mp hx
    obtain ⟨⟨hy1,hy2⟩,ey⟩ := (spec y).mp hy
    obtain ⟨⟨_,hw2⟩,ew⟩ := (spec w).mp hw
    rcases le_total w.1 x.1 with e|e
    · exact collinear hab e hxy.le hy1 hw2 hy2 hx2 ew ey ex
    · exact Eq.symm (collinear hab e hwy.le hy1 hx2 hy2 hw2 ex ey ew)

def gap (x y : Pt) := Nat.gcd (y.1-x.1) (Nat.dist x.2 y.2)

lemma gap_step {x w y : Pt} (hxy : x.1 < y.1) (h : edge w y) (hl : line y w x) :
    gap x y = gap x w + 1 := by
  have hwy := h.1
  have hxw := pred_le h hxy hl
  unfold line at hl
  have he := congrArg Int.natAbs hl
  rw [Int.natAbs_mul,Int.natAbs_mul,absGap,absGap,absGap,absGap,
    Nat.dist_eq_sub_of_le hwy.le,Nat.dist_eq_sub_of_le hxy.le] at he
  obtain ⟨t,ht⟩ := h.2.dvd_of_dvd_mul_right
    (show y.1-w.1 ∣ (y.1-x.1)*Nat.dist w.2 y.2 from ⟨_,he.symm⟩)
  cases t with
  | zero => simp at ht; omega
  | succ t =>
    rw [Nat.mul_succ] at ht
    have ht' : w.1 - x.1 = (y.1 - w.1)*t := by omega
    have he' : Nat.dist x.2 y.2 = Nat.dist w.2 y.2 * (t+1) := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hwy)
      rw [he,ht]
      ring
    have ha : (w.1:ℤ)-x.1 = ((y.1:ℤ)-w.1)*t := by
      rw [← Int.ofNat_sub hxw,← Int.ofNat_sub hwy.le]
      exact_mod_cast ht'
    have hb : (w.2:ℤ)-x.2 = ((y.2:ℤ)-w.2)*t := by
      apply mul_left_cancel₀ (show ((y.1:ℤ)-w.1) ≠ 0 by omega)
      linear_combination hl + ((y.2:ℤ)-w.2)*ha
    have hq := congrArg Int.natAbs hb
    rw [Int.natAbs_mul,absGap,absGap,Int.natAbs_natCast,Nat.dist_comm w.2 x.2,
      Nat.dist_comm y.2 w.2] at hq
    unfold gap
    rw [ht,←Nat.mul_succ,he',ht',hq,Nat.gcd_mul_right,Nat.gcd_mul_right,h.2.gcd_eq_one]
    simp

def rank (S : Finset Pt) (x : Pt) := (S.filter fun y => y.1 < x.1).card

lemma rank_lt {S : Finset Pt} {x y : Pt} (hx : x ∈ S) (h : x.1 < y.1) :
    rank S x < rank S y := by
  apply card_lt_card
  constructor
  · intro w hw
    exact mem_filter.mpr ⟨(mem_filter.mp hw).1,((mem_filter.mp hw).2.trans h)⟩
  · intro e
    exact (lt_irrefl x.1) ((mem_filter.mp (e (mem_filter.mpr ⟨hx,h⟩))).2)

lemma rank_step {S : Finset Pt} (hs : Good S)
    {w y : Pt} (hw : w ∈ S) (hy : y ∈ S) (h : edge w y) :
    rank S y = rank S w + 1 := by
  have hfilter : (S.filter fun x => x.1 < y.1) =
      insert w (S.filter fun x => x.1 < w.1) := by
    ext x
    simp only [mem_insert,mem_filter]
    constructor
    · rintro ⟨hx,hxy⟩
      have hle := pred_le h hxy (hs.flat w hw y hy x hx h.1 hxy)
      rcases hle.eq_or_lt with e|e
      · exact Or.inl (hs.inj x hx w hw e)
      · exact Or.inr ⟨hx,e⟩
    · rintro (rfl|⟨hx,hxw⟩)
      · exact ⟨hw,h.1⟩
      · exact ⟨hx,hxw.trans h.1⟩
  unfold rank
  rw [hfilter,card_insert_of_notMem (by simp)]

lemma rank_gap {S : Finset Pt} (hs : Good S) {x : Pt} (hx : x ∈ S)
    (n : ℕ) (y : Pt) (hy : y ∈ S) (hn : y.1 ≤ n) (hxy : x.1 ≤ y.1) :
    rank S y = rank S x + gap x y := by
  induction n generalizing y with
  | zero =>
    rw [hs.inj y hy x hx (by omega)]
    simp [gap]
  | succ n ih =>
    rcases hxy.eq_or_lt with e|e
    · rw [hs.inj x hx y hy e]
      simp [gap]
    obtain ⟨w,hw,h,hl⟩ := hs.step x hx y hy e
    have hxw := pred_le h e hl
    rw [rank_step hs hw hy h,ih w hw (Nat.le_of_lt_succ (h.1.trans_le hn)) hxw,
      gap_step e h hl,Nat.add_assoc]

lemma rank_order {S : Finset Pt} (hs : Good S) :
    Set.InjOn (rank S) S ∧ S.image (rank S) = range S.card := by
  have inj : Set.InjOn (rank S) S := by
    intro x hx y hy e
    rcases lt_trichotomy x.1 y.1 with h|h|h
    · exact ((rank_lt hx h).ne e).elim
    · exact hs.inj x hx y hy h
    · exact ((rank_lt hy h).ne e.symm).elim
  refine ⟨inj,eq_of_subset_of_card_le ?_ ?_⟩
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    refine mem_range.mpr (card_lt_card ⟨filter_subset _ _,fun he => ?_⟩)
    exact (lt_irrefl x.1) (mem_filter.mp (he hx)).2
  · rw [card_range,card_image_of_injOn inj]

lemma cell_count {S : Finset Pt} (hs : Good S) (r : ℕ) (hr : 0 < r) :
    ((S ×ˢ S).filter fun t => t.1.1 < t.2.1 ∧
      Nat.gcd (t.2.1 - t.1.1) (Nat.dist t.1.2 t.2.2) = r).card = S.card - r := by
  have he (x : Pt) (hx : x ∈ S) (y : Pt) (hy : y ∈ S) :
      x.1 < y.1 ∧ gap x y = r ↔ rank S x + r = rank S y := by
    constructor
    · rintro ⟨h,rfl⟩
      exact (rank_gap hs hx _ y hy le_rfl h.le).symm
    · intro e
      have h : x.1 < y.1 := by
        rcases lt_trichotomy x.1 y.1 with h|h|h
        · exact h
        · rw [hs.inj x hx y hy h] at e
          omega
        · have := rank_lt hy h
          omega
      have := rank_gap hs hx _ y hy le_rfl h.le
      exact ⟨h,by omega⟩
  obtain ⟨hin,himg⟩ := rank_order hs
  have p : ((S ×ˢ S).filter fun t => t.1.1 < t.2.1 ∧
      Nat.gcd (t.2.1 - t.1.1) (Nat.dist t.1.2 t.2.2) = r) =
      ((S ×ˢ S).filter fun t => rank S t.1 + r = rank S t.2) := by
    ext t
    simp only [mem_filter,mem_product]
    exact and_congr_right (fun h => he _ h.1 _ h.2)
  rw [p]
  have hsum : (∑ t ∈ S ×ˢ S, if rank S t.1 + r = rank S t.2 then 1 else 0 : ℕ) =
      S.card - r := by
    have aux : (∑ i ∈ S.image (rank S), ∑ j ∈ S.image (rank S), if i+r = j then 1 else 0 : ℕ) =
        S.card-r := by
      rw [himg]
      simp_rw [sum_ite_eq]
      rw [sum_boole,Nat.cast_id]
      have hfilter : (range S.card).filter (fun i => i+r ∈ range S.card) = range (S.card-r) := by
        ext i
        simp only [mem_filter,mem_range]
        omega
      rw [hfilter,card_range]
    rw [sum_product]
    simpa only [sum_image hin] using aux
  simpa only [sum_boole,Nat.cast_id] using hsum

end HpzTails

theorem hpzTails :
  ∀ (p : ℕ) [Fact p.Prime] (A B : ℕ), A < p → B < p →
      let G := Finset.range (A+1) ×ˢ Finset.range (B+1)
      let F := fun (d z : ZMod p) => G.filter fun x => d * (x.1 : ZMod p) - x.2 = z
      let M := fun r : ℕ => ∑ d ∈ (Finset.univ : Finset (ZMod p)).erase 0,
        ∑ z : ZMod p, ((F d z).card - r)
      let P := fun r : ℕ => 2 * ∑ a ∈ Finset.Icc 1 A, ∑ b ∈ Finset.Icc 1 B,
        if Nat.Coprime a b then (A+1-r*a)*(B+1-r*b) else 0
      A*B < p → ∀ r : ℕ, 0 < r → M r = P r := by
  intro p h A B ha hb G F M P hab r hr
  refine Eq.trans ?_ (HpzTails.global_count ha hb r hr)
  unfold M
  refine Finset.sum_congr rfl ?_
  intro d hd
  refine Finset.sum_congr rfl ?_
  intro z hz
  exact (HpzTails.cell_count (HpzTails.good ha hb hab d z) r hr).symm


theorem Conjectures.Goldbach.Hpz85aTails : (
by
  classical
  exact
    ∀ (p : ℕ) [Fact p.Prime] (A B : ℕ), A < p → B < p →
      let G := Finset.range (A+1) ×ˢ Finset.range (B+1)
      let F := fun (d z : ZMod p) => G.filter fun x => d * (x.1 : ZMod p) - x.2 = z
      let M := fun r : ℕ => ∑ d ∈ (Finset.univ : Finset (ZMod p)).erase 0,
        ∑ z : ZMod p, ((F d z).card - r)
      let P := fun r : ℕ => 2 * ∑ a ∈ Finset.Icc 1 A, ∑ b ∈ Finset.Icc 1 B,
        if Nat.Coprime a b then (A+1-r*a)*(B+1-r*b) else 0
      A*B < p → ∀ r : ℕ, 0 < r → M r = P r
) :=
  hpzTails
