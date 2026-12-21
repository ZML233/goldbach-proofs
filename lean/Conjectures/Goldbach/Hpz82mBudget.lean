import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open Finset
namespace SquareWindow
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

noncomputable def val (x : ZMod p) : ℝ := by
  classical
  exact if IsSquare x then 1 else 0

noncomputable def corr (a b : ZMod p) := ∑ x, val (x-a)*val (x-b)

lemma flip (hp : 4*h = p+1) (x : ZMod p) (nx : x ≠ 0) :
    IsSquare (-x) ↔ ¬IsSquare x := by
  have m : ¬IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    omega
  have e := quadraticChar_neg_one_iff_not_isSquare.mpr m
  rw [← quadraticChar_one_iff_isSquare (neg_ne_zero.mpr nx),
      ← quadraticChar_neg_one_iff_not_isSquare, ← neg_one_mul x, map_mul, e]
  constructor <;> intro eq <;> omega

lemma mass (hp : 4*h = p+1) : (∑ x : ZMod p, val x) = 2*(h:ℝ) := by
  classical
  have line (x : ZMod p) :
      val x + val (-x) = 1 + if x = 0 then (1:ℝ) else 0 := by
    by_cases z : x = 0
    · subst x
      simp [val]
    · simp only [val, flip hp x z, ite_eq_right z]
      by_cases a : IsSquare x <;> simp [a]
  have v := sum_congr (s₁ := (univ : Finset (ZMod p))) rfl (fun x _ => line x)
  have z : (∑ x : ZMod p, val (-x)) = ∑ x : ZMod p, val x :=
    Equiv.sum_comp (Equiv.neg (ZMod p)) val
  rw [sum_add_distrib, z, sum_add_distrib] at v
  simp [ZMod.card] at v
  have hp' : 4*(h:ℝ) = p+1 := by exact_mod_cast hp
  linarith

lemma scale {c : ZMod p} (nz : c ≠ 0) (sq : IsSquare c) (x : ZMod p) :
    val (c*x) = val x := by
  classical
  have e : IsSquare (c*x) ↔ IsSquare x := by
    constructor
    · intro a
      simpa [← mul_assoc,nz] using sq.inv.mul a
    · exact fun a => sq.mul a
  simp [val,e]

lemma fixed {a b : ZMod p} (ne : b ≠ a) (s : IsSquare (b-a)) :
    corr a b = corr (0 : ZMod p) 1 := by
  have n := sub_ne_zero.mpr ne
  let f := (Equiv.mulLeft₀ (b-a) n).trans (Equiv.addLeft a)
  unfold corr
  rw [← f.sum_comp (fun x => val (x-a)*val (x-b))]
  apply sum_congr rfl
  intro x _
  change val (a+(b-a)*x-a) * val (a+(b-a)*x-b) = _
  rw [show a+(b-a)*x-a = (b-a)*(x-0) by ring,
      show a+(b-a)*x-b = (b-a)*(x-1) by ring, scale n s, scale n s]

lemma off (hp : 4*h = p+1) {a b : ZMod p} (ne : b ≠ a) :
    corr a b = corr (0 : ZMod p) 1 := by
  by_cases s : IsSquare (b-a)
  · exact fixed ne s
  · have x := (flip hp (b-a) (sub_ne_zero.mpr ne)).mpr s
    rw [neg_sub] at x
    rw [← fixed ne.symm x]
    exact sum_congr rfl fun _ _ => mul_comm _ _

lemma diag (hp : 4*h = p+1) (a : ZMod p) : corr a a = 2*(h:ℝ) := by
  classical
  rw [← mass hp]
  calc
    _ = ∑ x : ZMod p, val (x-a) := by
      apply sum_congr rfl
      intro x _
      unfold val
      split <;> simp
    _ = _ := (Equiv.subRight a).sum_comp val

lemma constant (hp : 4*h = p+1) : corr (0 : ZMod p) 1 = (h:ℝ) := by
  let c := corr (0 : ZMod p) 1
  have first : (∑ b : ZMod p, corr 0 b) = (2*(h:ℝ))^2 := by
    unfold corr
    rw [sum_comm]
    have s (x : ZMod p) : (∑ b : ZMod p, val (x-b)) = 2*(h:ℝ) :=
      ((Equiv.subLeft x).sum_comp val).trans (mass hp)
    simp_rw [sub_zero, ← mul_sum, s]
    rw [← sum_mul, mass hp, sq]
  have form (b : ZMod p) : corr 0 b = c +
      if b = 0 then 2*(h:ℝ) - c else 0 := by
    by_cases e : b = 0
    · rw [ite_eq_left e, e, diag hp]; ring
    · rw [ite_eq_right e, add_zero]; exact off hp e
  simp_rw [form] at first
  rw [sum_add_distrib] at first
  simp [ZMod.card] at first
  have hp' : 4*(h:ℝ) = p+1 := by exact_mod_cast hp
  have hi : 1 < (p:ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
  change c = (h:ℝ)
  apply mul_left_cancel₀ (sub_ne_zero.mpr hi.ne')
  have rel : (4*(h:ℝ))*h = ((p:ℝ)+1)*h := by rw [hp']
  linarith only [first, rel]

lemma full (hp : 4*h = p+1) (a b : ZMod p) :
    corr a b = (h:ℝ) + if b = a then (h:ℝ) else 0 := by
  by_cases e : b = a
  · rw [ite_eq_left e,e,diag hp]; ring
  · rw [ite_eq_right e,add_zero,off hp e,constant hp]

lemma expand (hp : 4*h = p+1) (w : ZMod p → ℝ) :
    (∑ x : ZMod p, (∑ a, val (x-a)*w a)^2) =
    (h:ℝ)*((∑ a, (w a)^2)+(∑ a, w a)^2) := by
  have part (a b : ZMod p) :
      (∑ x, val (x-a)*w a * (val (x-b)*w b)) =
      (h:ℝ)*(w a*w b) + if b = a then (h:ℝ)*(w a)^2 else 0 := by
    calc
      _ = corr a b * (w a*w b) := by
        rw [corr, sum_mul]
        exact sum_congr rfl fun x _ => by ring
      _ = _ := by
        rw [full hp]
        split
        · rename_i e
          rw [e]; ring
        · ring
  calc
    _ = ∑ a, ∑ b, ∑ x, val (x-a)*w a * (val (x-b)*w b) := by
      simp_rw [pow_two, sum_mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_comm
    _ = _ := by
      simp_rw [part, sum_add_distrib]
      simp only [sum_ite_eq', mem_univ, ite_true, ← mul_sum]
      rw [pow_two (∑ a, w a), sum_mul_sum]
      simp only [← mul_sum]
      ring

end SquareWindow


private lemma pieceCost (r l : ℕ) (b : l ≤ 2*r) :
    let s := ((l:ℝ)-r)*(2*r-l) + 2*r*((r-l:ℕ):ℝ)
    0 ≤ s ∧ (s = 0 ↔ l = 0 ∨ l = r ∨ l = 2*r) := by
  intro s
  by_cases e : l ≤ r
  · have eq : s = (l:ℝ)*(r-l) := by unfold s; rw [Nat.cast_sub e]; ring
    rw [eq]
    constructor
    · exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast e))
    · rw [mul_eq_zero,sub_eq_zero]
      norm_cast
      omega
  · have eq : s = ((l:ℝ)-r)*(2*r-l) := by
      unfold s
      rw [Nat.sub_eq_zero_of_le (by omega : r ≤ l)]
      simp
    rw [eq]
    constructor
    · exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (show r ≤ l by omega)))
        (sub_nonneg.mpr (by exact_mod_cast b))
    · rw [mul_eq_zero,sub_eq_zero,sub_eq_zero]
      norm_cast
      omega


private theorem windowDeficit : (by
  classical
  exact
    ∀ (p : ℕ) [Fact p.Prime] (h r : ℕ), 4*h = p+1 → 0 < r → r < h →
      let Q := (Finset.univ : Finset (ZMod p)).image fun x => x^2
      ∀ A : Finset (ZMod p), A.card = 2*r →
        let L := fun x : ZMod p => (A.filter fun a => x-a ∈ Q).card
        let D := ∑ x : ZMod p, (r - L x)
        h-r ≤ D ∧ (D = h-r ↔ ∀ x, L x = 0 ∨ L x = r ∨ L x = 2*r)) := by
  classical
  intro p inst h r hp hr rh Q A ha L D
  let w := fun a : ZMod p => if a ∈ A then (1:ℝ) else 0
  have q (y : ZMod p) : y ∈ Q ↔ IsSquare y := by
    change y ∈ (univ : Finset (ZMod p)).image (fun x => x^2) ↔ _
    rw [mem_image]
    constructor
    · rintro ⟨x,_,rfl⟩
      exact ⟨x,pow_two x⟩
    · rintro ⟨x,e⟩
      exact ⟨x,mem_univ _,(pow_two x).trans e.symm⟩
  have row (x : ZMod p) :
      (L x : ℝ) = ∑ a, SquareWindow.val (x-a)*w a := by
    rw [← sum_subset (subset_univ A) (fun a _ hn => by simp [w,hn])]
    change ((A.filter fun a => x-a ∈ Q).card:ℝ) = _
    rw [← sum_boole]
    apply sum_congr rfl
    intro a ah
    by_cases z : IsSquare (x-a) <;> simp [w,ah,SquareWindow.val,q,z]
  have sw : (∑ a, w a) = 2*(r:ℝ) := by
    simp [w, ha]
  have sqw : (∑ a, (w a)^2) = 2*(r:ℝ) := by
    rw [← sw]
    exact sum_congr rfl (fun a _ => by unfold w; split <;> norm_num)
  have second : (∑ x, (L x:ℝ)^2) = (h:ℝ)*(2*r+(2*r)^2) := by
    simp_rw [row]
    rw [SquareWindow.expand hp,sw,sqw]
  have first : (∑ x, (L x:ℝ)) = 2*(h:ℝ)*(2*r) := by
    have s (a : ZMod p) : (∑ x, SquareWindow.val (x-a)) = 2*(h:ℝ) :=
      ((Equiv.subRight a).sum_comp SquareWindow.val).trans (SquareWindow.mass hp)
    simp_rw [row]
    rw [sum_comm]
    simp_rw [← sum_mul, s, ← mul_sum, sw]
  let F := fun x => ((L x:ℝ)-r)*(2*r-L x)+2*r*((r-L x:ℕ):ℝ)
  have data (x) : 0 ≤ F x ∧ (F x = 0 ↔ L x = 0 ∨ L x = r ∨ L x = 2*r) :=
    pieceCost r (L x) ((card_filter_le _ _).trans ha.le)
  have total : (∑ x, F x) = 2*(r:ℝ)*((D:ℝ)+r-h) := by
    have hp' : 4*(h:ℝ) = p+1 := by exact_mod_cast hp
    have rel : (4*(h:ℝ))*r^2 = ((p:ℝ)+1)*r^2 := by rw [hp']
    have cost : (∑ x, ((r-L x:ℕ):ℝ)) = (D:ℝ) := by simp [D]
    calc
      _ = ∑ x, (3*(r:ℝ)*L x-(L x:ℝ)^2-2*(r:ℝ)^2+2*r*((r-L x:ℕ):ℝ)) := by
        exact sum_congr rfl fun x _ => by unfold F; ring
      _ = _ := by
        rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, first, second,
            sum_const,card_univ,ZMod.card,nsmul_eq_mul,← mul_sum, cost]
        linarith only [rel]
  have nn := fun x (_ : x ∈ (univ : Finset (ZMod p))) => (data x).1
  have pos : 0 < 2*(r:ℝ) := by exact_mod_cast (show 0 < 2*r by omega)
  have nonneg := sum_nonneg nn
  rw [total] at nonneg
  have lev : 0 ≤ (D:ℝ)+r-h := nonneg_of_mul_nonneg_right nonneg pos
  have bound : h ≤ D+r := by exact_mod_cast (sub_nonneg.mp lev)
  refine ⟨by omega,?_⟩
  have eqzero : D = h-r ↔ ∑ x, F x = 0 := by
    rw [total,mul_eq_zero,or_iff_right pos.ne',sub_eq_zero]
    norm_cast
    omega
  rw [eqzero, sum_eq_zero_iff_of_nonneg nn]
  exact ⟨fun a x => (data x).2.mp (a x (mem_univ _)),fun a x _ => (data x).2.mpr (a x)⟩



theorem Conjectures.Goldbach.Hpz82mBudget : (by
  classical
  exact
    ∀ (p : ℕ) [Fact p.Prime] (h r : ℕ), 4*h = p+1 → 0 < r → r < h →
      let Q := (Finset.univ : Finset (ZMod p)).image fun x => x^2
      ∀ J : Finset (ZMod p),
        (h-r) * ((2*r+1)*(p-1) - J.card*(J.card-1)) ≤
          ∑ d ∈ (Finset.univ : Finset (ZMod p)).erase 0, ∑ x : ZMod p,
            (r - (J.filter fun a => a+d ∈ J ∧ x-a ∈ Q).card)) := by
  classical
  intro p inst h r hp hr rh Q J
  let F := (univ : Finset (ZMod p)).erase 0
  let A := fun d : ZMod p => J.filter fun a => a+d ∈ J
  have single (B : Finset (ZMod p)) :
      (h-r)*(2*r+1) ≤ (∑ x, (r - (B.filter fun a => x-a ∈ Q).card)) + (h-r)*B.card := by
    by_cases same : B.card = 2*r
    · have le := (windowDeficit p h r hp hr rh B same).1
      rw [same, Nat.mul_add, mul_one]
      change h-r ≤ ∑ x, (r - (B.filter fun a => x-a ∈ Q).card) at le
      omega
    by_cases big : 2*r+1 ≤ B.card
    · exact le_trans (Nat.mul_le_mul_left _ big) (Nat.le_add_left _ _)
    let L := fun x : ZMod p => (B.filter fun a => x-a ∈ Q).card
    let w := fun a : ZMod p => if a ∈ B then (1:ℝ) else 0
    have q (y : ZMod p) : y ∈ Q ↔ IsSquare y := by
      change y ∈ (univ : Finset (ZMod p)).image (fun x => x^2) ↔ _
      rw [mem_image]
      constructor
      · rintro ⟨x,_,rfl⟩
        exact ⟨x,pow_two x⟩
      · rintro ⟨x,e⟩
        exact ⟨x,mem_univ _,(pow_two x).trans e.symm⟩
    have row (x : ZMod p) :
        (L x : ℝ) = ∑ a, SquareWindow.val (x-a)*w a := by
      rw [← sum_subset (subset_univ B) (fun a _ hn => by simp [w,hn])]
      change ((B.filter fun a => x-a ∈ Q).card:ℝ) = _
      rw [← sum_boole]
      apply sum_congr rfl
      intro a ah
      by_cases z : IsSquare (x-a) <;> simp [w,ah,SquareWindow.val,q,z]
    have sw : (∑ a, w a) = (B.card:ℝ) := by
      simp [w]
    have first : (∑ x, (L x:ℝ)) = 2*(h:ℝ)*(B.card:ℝ) := by
      have s (a : ZMod p) : (∑ x, SquareWindow.val (x-a)) = 2*(h:ℝ) :=
        ((Equiv.subRight a).sum_comp SquareWindow.val).trans (SquareWindow.mass hp)
      simp_rw [row]
      rw [sum_comm]
      simp_rw [← sum_mul, s, ← mul_sum, sw]
    have total : (∑ x, L x) = 2*h*B.card := by exact_mod_cast first
    have lb : p*r ≤ (∑ x, (r-L x)) + 2*h*B.card := by
      rw [← total, ← sum_add_distrib]
      have le := sum_le_sum (s := (univ : Finset (ZMod p)))
        (fun x _ => show r ≤ (r-L x)+L x by omega)
      simpa [ZMod.card] using le
    change (h-r)*(2*r+1) ≤ (∑ x, (r-L x))+(h-r)*B.card
    have e := Nat.sub_add_cancel rh.le
    have g := Nat.mul_le_mul_left (h+r) (show B.card+1 ≤ 2*r by omega)
    nlinarith only [lb,g,congrArg (fun z => z*r) hp,
      congrArg (fun z => z*(2*r+1)) e,congrArg (fun z => z*B.card) e,hr]
  have pairs : (∑ d ∈ F, (A d).card) = J.card*(J.card-1) := by
    have each (a : ZMod p) (ha : a ∈ J) :
        (∑ d ∈ F, if a+d ∈ J then 1 else 0 : ℕ) = J.card-1 := by
      have all : (∑ d : ZMod p, if a+d ∈ J then 1 else 0 : ℕ) = J.card := by
        have e := Equiv.sum_comp (Equiv.addLeft a) (fun y => if y ∈ J then (1:ℕ) else 0)
        change (∑ d : ZMod p, if a+d ∈ J then 1 else 0 : ℕ) = _ at e
        rw [e]; simp
      rw [← add_sum_erase _ _ (mem_univ (0 : ZMod p))] at all
      simp only [add_zero,ite_eq_left ha] at all
      unfold F
      omega
    calc
      _ = ∑ d ∈ F, ∑ a ∈ J, if a+d ∈ J then (1:ℕ) else 0 := by
        apply sum_congr rfl
        intro d _
        rw [sum_boole]
        rfl
      _ = _ := by
        rw [sum_comm, sum_congr rfl each, sum_const, smul_eq_mul]
  have s := sum_le_sum (s := F) (fun d _ => single (A d))
  rw [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum,pairs] at s
  have c : F.card = p-1 := by simp [F,ZMod.card]
  rw [c,show (p-1)*((h-r)*(2*r+1)) = (h-r)*((2*r+1)*(p-1)) by ring] at s
  rw [Nat.mul_sub]
  apply Nat.sub_le_of_le_add
  simpa only [A,F,filter_filter] using s
