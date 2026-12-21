import Mathlib

section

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

lemma concurrent {o a x y z : Pt} (hn : a.1 < o.1)
    (hx : line o a x) (hy : line o a y) (hz : line o a z) : line x y z := by
  have he : (a.1:ℤ)-o.1 ≠ 0 := by omega
  unfold line at *
  apply mul_left_cancel₀ he
  linear_combination ((y.1:ℤ)-x.1)*hz - ((z.1:ℤ)-x.1)*hy + ((z.1:ℤ)-y.1)*hx

lemma count (S : Finset Pt)
    (inj : ∀ x ∈ S, ∀ y ∈ S, x.1 = y.1 → x = y)
    (stepS : ∀ x ∈ S, ∀ y ∈ S, x.1 < y.1 → ∃ w ∈ S, edge w y ∧ line y w x) :
    let E := (S ×ˢ S).filter fun t => edge t.1 t.2
    S.card - 1 ≤ E.card ∧ (E.card = S.card - 1 ↔
      ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, line x y z) := by
  intro E
  by_cases hs : S.Nonempty
  · obtain ⟨a,ha,hmin⟩ := exists_min_image S Prod.fst hs
    have imageS : E.image Prod.snd = S.erase a := by
      ext y
      constructor
      · intro hy
        obtain ⟨⟨x,y⟩,he,rfl⟩ := mem_image.mp hy
        obtain ⟨hm,hxy⟩ := mem_filter.mp he
        obtain ⟨hx,hy⟩ := mem_product.mp hm
        exact mem_erase.mpr ⟨ne_of_apply_ne Prod.fst ((hmin x hx).trans_lt hxy.1).ne',hy⟩
      · intro hy
        obtain ⟨hne,hy⟩ := mem_erase.mp hy
        have hay : a.1 < y.1 := (hmin y hy).lt_of_ne (fun eq => hne (inj a ha y hy eq).symm)
        obtain ⟨w,hw,hwy,_⟩ := stepS a ha y hy hay
        exact mem_image.mpr ⟨(w,y),mem_filter.mpr ⟨mem_product.mpr ⟨hw,hy⟩,hwy⟩,rfl⟩
    have ec : (E.image Prod.snd).card = S.card - 1 := by rw [imageS,card_erase_of_mem ha]
    rw [← ec,eq_comm (a:=E.card),card_image_iff]
    refine ⟨card_image_le,?_,?_⟩
    · intro hin
      obtain ⟨o,ho,hmax⟩ := exists_max_image S Prod.fst hs
      by_cases hao : a.1 < o.1
      · obtain ⟨b,hb,hbo,_⟩ := stepS a ha o ho hao
        have hl (x : Pt) (hx : x ∈ S) : line o b x := by
          rcases (hmax x hx).eq_or_lt with e|e
          · rw [inj x hx o ho e]
            simp [line]
          obtain ⟨w,hw,hwo,hwx⟩ := stepS x hx o ho e
          have hbw : (b,o) = (w,o) := hin
            (show (b,o) ∈ E from mem_filter.mpr ⟨mem_product.mpr ⟨hb,ho⟩,hbo⟩)
            (show (w,o) ∈ E from mem_filter.mpr ⟨mem_product.mpr ⟨hw,ho⟩,hwo⟩) rfl
          rw [show b = w from congrArg Prod.fst hbw]
          exact hwx
        exact fun x hx y hy z hz => concurrent hbo.1 (hl x hx) (hl y hy) (hl z hz)
      · have all (x : Pt) (hx : x ∈ S) : x = a :=
          inj x hx a ha (le_antisymm ((hmax x hx).trans (le_of_not_gt hao)) (hmin x hx))
        intro x hx y hy z hz
        rw [all x hx,all y hy,all z hz]
        simp [line]
    · intro hl
      rintro ⟨x,y⟩ he ⟨z,y'⟩ he' e
      change y = y' at e
      subst y'
      obtain ⟨hm,hxy⟩ := mem_filter.mp he
      obtain ⟨hm',hzy⟩ := mem_filter.mp he'
      obtain ⟨hx,hy⟩ := mem_product.mp hm
      obtain ⟨hz,_⟩ := mem_product.mp hm'
      have hxz := pred_le hzy hxy.1 (hl y hy z hz x hx)
      have hzx := pred_le hxy hzy.1 (hl y hy x hx z hz)
      rw [inj x hx z hz (le_antisymm hxz hzx)]
  · rw [not_nonempty_iff_eq_empty] at hs
    simp [E,hs]

end HpzVisible

open Finset HpzVisible in
theorem hpzVisible :
  ∀ (p : ℕ) [Fact p.Prime] (A B : ℕ), A < p → B < p →
      let G := Finset.range (A+1) ×ˢ Finset.range (B+1)
      let F := fun (d z : ZMod p) => G.filter fun x => d * (x.1 : ZMod p) - x.2 = z
      ∀ d z, d ≠ 0 →
        let S := F d z
        let e := ((S ×ˢ S).filter fun t => t.1.1 < t.2.1 ∧
          Nat.Coprime (t.2.1 - t.1.1) (Nat.dist t.1.2 t.2.2)).card
        S.card - 1 ≤ e ∧ (e = S.card - 1 ↔
          ∀ x ∈ S, ∀ y ∈ S, ∀ w ∈ S,
            ((y.1 : ℤ)-x.1)*((w.2 : ℤ)-x.2) = ((w.1 : ℤ)-x.1)*((y.2 : ℤ)-x.2)) := by
  intro p h A B ha hb G F d z hd S
  have spec (x : Pt) :
      x ∈ S ↔ (x.1 ≤ A ∧ x.2 ≤ B) ∧ d * (x.1 : ZMod p) - x.2 = z := by
    simp [S,F,G,Nat.lt_succ_iff]
  apply HpzVisible.count S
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
end

section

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
end

section
namespace HB
open Finset HpzVisible

def det (x y z : Pt) : ℤ :=
  ((y.1:ℤ)-x.1)*((z.2:ℤ)-x.2) - ((z.1:ℤ)-x.1)*((y.2:ℤ)-x.2)

lemma boundOrdered {x y z : Pt} {A B : ℕ}
    (xy : x.1 ≤ y.1) (yz : y.1 ≤ z.1) (zx : z.1 ≤ A)
    (x2 : x.2 ≤ B) (y2 : y.2 ≤ B) (z2 : z.2 ≤ B) :
    |det x y z| ≤ (A:ℤ)*B := by
  have u : 0 ≤ (y.1:ℤ)-x.1 := by omega
  have v : 0 ≤ (z.1:ℤ)-y.1 := by omega
  have w : 0 ≤ (z.1:ℤ)-x.1 := by omega
  have f : 0 ≤ (A:ℤ)-z.1+x.1 := by omega
  unfold det
  rw [abs_le]
  constructor
  · nlinarith only [mul_nonneg u (Int.natCast_nonneg z.2),
      mul_nonneg v (Int.natCast_nonneg x.2),mul_nonneg w (show 0 ≤ (B:ℤ)-y.2 by omega),
      mul_nonneg f (Int.natCast_nonneg B)]
  nlinarith only [mul_nonneg u (show 0 ≤ (B:ℤ)-z.2 by omega),
    mul_nonneg v (show 0 ≤ (B:ℤ)-x.2 by omega),mul_nonneg w (Int.natCast_nonneg y.2),
    mul_nonneg f (Int.natCast_nonneg B)]

lemma bound {x y z : Pt} {A B : ℕ} (hx : x.1 ≤ A ∧ x.2 ≤ B)
    (hy : y.1 ≤ A ∧ y.2 ≤ B) (hz : z.1 ≤ A ∧ z.2 ≤ B) :
    |det x y z| ≤ (A:ℤ)*B := by
  have flip (x y z : Pt) : |det x y z| = |det x z y| := by
    rw [show det x y z = -det x z y by unfold det; ring,abs_neg]
  have rot (x y z : Pt) : |det x y z| = |det y z x| := by
    congr 1; unfold det; ring
  have left (a b c : Pt) (ha : a.2 ≤ B) (hb : b.1 ≤ A ∧ b.2 ≤ B)
      (hc : c.1 ≤ A ∧ c.2 ≤ B) (ab : a.1 ≤ b.1) (ac : a.1 ≤ c.1) :
      |det a b c| ≤ (A:ℤ)*B := by
    rcases le_total b.1 c.1 with h|h
    · exact boundOrdered ab h hc.1 ha hb.2 hc.2
    rw [flip]
    exact boundOrdered ac h hb.1 ha hc.2 hb.2
  rcases le_total x.1 y.1 with h|h
  · rcases le_total x.1 z.1 with f|f
    · exact left _ _ _ hx.2 hy hz h f
    rw [← rot z x y]
    exact left _ _ _ hz.2 hx hy f (f.trans h)
  rcases le_total y.1 z.1 with f|f
  · rw [rot x y z]
    exact left _ _ _ hy.2 hz hx f h
  rw [← rot z x y]
  exact left _ _ _ hz.2 hx hy (f.trans h) f

variable {p A B : ℕ} [Fact p.Prime]

def slice (A B : ℕ) (d z : ZMod p) :=
  (range (A+1) ×ˢ range (B+1)).filter fun a => d * (a.1 : ZMod p) - a.2 = z
lemma mem {d z : ZMod p} {x : Pt} :
    x ∈ slice A B d z ↔ (x.1 ≤ A ∧ x.2 ≤ B) ∧ d * (x.1 : ZMod p) - x.2 = z := by
  simp [slice]

def straight (p A B : ℕ) [Fact p.Prime] :=
  ∀ d z : ZMod p, d ≠ 0 → ∀ x ∈ slice A B d z, ∀ y ∈ slice A B d z,
    ∀ w ∈ slice A B d z, line x y w

lemma flats (hp : A*B < p) : straight p A B := by
  intro d z _ x hx y hy w hw
  obtain ⟨ax,bx⟩ := mem.mp hx
  obtain ⟨ay,by'⟩ := mem.mp hy
  obtain ⟨aw,bw⟩ := mem.mp hw
  have h : (p:ℤ) ∣ det x y w := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    unfold det
    push_cast
    linear_combination ((w.1:ZMod p)-x.1) * (by' - bx) - ((y.1:ZMod p)-x.1) * (bw - bx)
  exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd h ((bound ax ay aw).trans_lt
    (by exact_mod_cast hp)))

lemma obstruction (ha : A < p) (hs : straight p A B) : A*B < p := by
  by_contra! big
  have prime : p.Prime := Fact.out
  have pos := prime.pos
  have ap : 0 < A := Nat.pos_of_ne_zero (by intro e; rw [e,zero_mul] at big; omega)
  have an : (A:ZMod p) ≠ 0 :=
    fun e => (not_le.mpr ha) (Nat.le_of_dvd ap ((ZMod.natCast_eq_zero_iff _ _).mp e))
  let d := (A:ZMod p)⁻¹
  have dd : d ≠ 0 := inv_ne_zero an
  have exist : ∃ b, p ≤ A*b := ⟨B,big⟩
  let b := Nat.find exist
  have pb : p ≤ A*b := Nat.find_spec exist
  have bb : b ≤ B := Nat.find_min' exist big
  have bp : 0 < b := by by_contra! h; rw [show b=0 by omega,mul_zero] at pb; omega
  let c := A*b-p
  have ac : c ≤ A := by
    have hn : A*(b-1) < p := Nat.lt_of_not_ge (Nat.find_min exist (m:=b-1) (by change _ < b; omega))
    rw [Nat.mul_sub,mul_one] at hn
    unfold c
    omega
  have h0 : (0,0) ∈ slice A B d 0 := mem.mpr (by simp)
  have h1 : (A,1) ∈ slice A B d 0 := mem.mpr ⟨⟨le_rfl,bp.trans_le bb⟩,by
    simp [d,an]⟩
  have h2 : (c,b) ∈ slice A B d 0 := mem.mpr ⟨⟨ac,bb⟩,by
    change d * (c:ZMod p) - b = 0
    rw [show (c:ZMod p) = A*b by
      simp [c,Nat.cast_sub pb]]
    rw [← mul_assoc, inv_mul_cancel₀ an,one_mul,sub_self]⟩
  have h := hs d 0 dd _ h0 _ h1 _ h2
  simp [line] at h
  have hh : A*b=c := by exact_mod_cast h
  unfold c at hh
  omega

def vis (S : Finset Pt) := ((S ×ˢ S).filter fun t => edge t.1 t.2).card
lemma sums (ha : A < p) (hb : B < p) :
    let M := ∑ d ∈ (univ : Finset (ZMod p)).erase 0, ∑ z : ZMod p, ((slice A B d z).card-1)
    let P := ∑ d ∈ (univ : Finset (ZMod p)).erase 0, ∑ z : ZMod p, vis (slice A B d z)
    M ≤ P ∧ (M = P ↔ A*B < p) := by
  intro M P
  have le (d) (hd : d ∈ (univ : Finset (ZMod p)).erase 0) (z) (_ : z ∈ univ) :
      (slice A B d z).card - 1 ≤ vis (slice A B d z) :=
    (hpzVisible p A B ha hb d z (mem_erase.mp hd).1).1
  have all (d) (hd : d ∈ (univ : Finset (ZMod p)).erase 0) := sum_le_sum (le d hd)
  refine ⟨sum_le_sum all,?_⟩
  rw [sum_eq_sum_iff_of_le all]
  constructor
  · intro h
    apply obstruction ha
    intro d z hd
    have hd' : d ∈ (univ : Finset (ZMod p)).erase 0 := mem_erase.mpr ⟨hd,mem_univ _⟩
    exact (hpzVisible p A B ha hb d z hd).2.mp
      (((sum_eq_sum_iff_of_le (le d hd')).mp (h d hd') z (mem_univ _)).symm)
  intro h d hd
  exact (sum_eq_sum_iff_of_le (le d hd)).mpr fun z _ =>
    ((hpzVisible p A B ha hb d z (mem_erase.mp hd).1).2.mpr
      (flats h d z (mem_erase.mp hd).1)).symm
end HB
end


theorem Conjectures.Goldbach.Hpz85aBreak : (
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
      M 1 ≤ P 1 ∧ (M 1 = P 1 ↔ A*B < p)
) :=
  by
    intro p h A B ha hb G F M P
    have eq : (∑ d ∈ (Finset.univ : Finset (ZMod p)).erase 0,
        ∑ z : ZMod p, HB.vis (F d z)) = P 1 :=
      HpzTails.global_count ha hb 1 (by decide)
    rw [← eq]
    exact HB.sums ha hb
