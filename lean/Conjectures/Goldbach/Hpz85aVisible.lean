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

theorem Conjectures.Goldbach.Hpz85aVisible : (
by
  classical
  exact
    ∀ (p : ℕ) [Fact p.Prime] (A B : ℕ), A < p → B < p →
      let G := Finset.range (A+1) ×ˢ Finset.range (B+1)
      let F := fun (d z : ZMod p) => G.filter fun x => d * (x.1 : ZMod p) - x.2 = z
      ∀ d z, d ≠ 0 →
        let S := F d z
        let e := ((S ×ˢ S).filter fun t => t.1.1 < t.2.1 ∧
          Nat.Coprime (t.2.1 - t.1.1) (Nat.dist t.1.2 t.2.2)).card
        S.card - 1 ≤ e ∧ (e = S.card - 1 ↔
          ∀ x ∈ S, ∀ y ∈ S, ∀ w ∈ S,
            ((y.1 : ℤ)-x.1)*((w.2 : ℤ)-x.2) = ((w.1 : ℤ)-x.1)*((y.2 : ℤ)-x.2))
) :=
  hpzVisible
