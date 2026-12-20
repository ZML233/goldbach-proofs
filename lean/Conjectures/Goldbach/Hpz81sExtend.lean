import Mathlib.Analysis.Complex.Basic
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
open scoped Pointwise in

theorem Conjectures.Goldbach.Hpz81sExtend : (by
  classical
  exact
    ∀ (p : ℕ) [Fact p.Prime] (S : Finset (ZMod p)), 2*p+1 < 3*S.card →
    ∀ (f : ZMod p → ℂ) (ε : ℝ), 0 ≤ ε → (∀ x ∈ S, ‖f x‖ = 1) →
      (∀ x ∈ S, ∀ y ∈ S, x+y ∈ S → ‖f (x+y) - f x*f y‖ ≤ ε) →
      ∃ g : ZMod p → ℂ, (∀ x, ‖g x‖ = 1) ∧ (∀ x ∈ S, ‖g x - f x‖ ≤ ε) ∧
        ∀ x y, ((3*S.card-(2*p+1) : ℕ) : ℝ) * ‖g (x+y) - g x*g y‖ ≤
          12 * (p : ℝ) * ε) := by
  classical
  have walk :
    ∀ (p : ℕ) [Fact p.Prime] (S : Finset (ZMod p)), 2*p+1 < 3*S.card →
    ∀ d : ZMod p, let V := fun x : ZMod p => x ∈ S ∧ x+d ∈ S;
      ∀ x y, V x → V y →
        ∃ (k : ℕ) (a : ℕ → ZMod p), k * (3*S.card-(2*p+1)) ≤ 2*p ∧
          a 0 = x ∧ a k = y ∧ (∀ i ≤ k, V (a i)) ∧
          ∀ i < k, a (i+1) - a i ∈ S := by
    intro p inst S hs d V x y hx hy
    let D := 3*S.card-(2*p+1)
    have small (A : Finset (ZMod p)) : A.card ≤ p := by
      simpa [ZMod.card] using Finset.card_le_univ A
    have s := small S
    have dp : 0 < D := by unfold D;omega
    have du : D ≤ p := by unfold D;omega
    let T := Finset.univ.filter V
    have v : 2*S.card ≤ p+T.card := by
      let B := S.image (fun t => t-d)
      have e : T = S ∩ B := by
        ext i
        simp only [T,V,B,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_inter,Finset.mem_image]
        constructor
        · exact fun h => ⟨h.1,i+d,h.2,add_sub_cancel_right _ _⟩
        rintro ⟨l,t,r,rfl⟩
        exact ⟨l,by simpa using r⟩
      have c : B.card = S.card := Finset.card_image_of_injective _ (fun _ _ h => by simpa using h)
      have u := small (S ∪ B)
      have w := Finset.card_union_add_card_inter S B
      rw [e]
      omega
    let R := fun k : ℕ => Finset.univ.filter fun z => ∃ (l : ℕ) (a : ℕ → ZMod p), l ≤ k ∧
      a 0=x ∧ a l=z ∧ (∀ i ≤ l,V (a i)) ∧ ∀ i < l, a (i+1)-a i ∈ S
    have ne (k) : (R k).Nonempty := ⟨x,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,0,fun _ => x,Nat.zero_le _,rfl,rfl,fun _ _ => hx,by intros;omega⟩⟩
    have grow (k) : (R k + S) ∩ T ⊆ R (k+1) := by
      intro z hz
      obtain ⟨l,t⟩ := Finset.mem_inter.mp hz
      obtain ⟨u,a,w,b,rfl⟩ := Finset.mem_add.mp l
      obtain ⟨m,f,le,q,e,h,j⟩ := (Finset.mem_filter.mp a).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,m+1,
        fun i => if i ≤ m then f i else u+w,by omega,by simp [q],by simp,?_,?_⟩
      · intro i hi
        dsimp only
        split
        · exact h _ (by omega)
        exact (Finset.mem_filter.mp t).2
      intro i hi
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|r
      · simpa [e] using b
      simpa [show i ≤ m by omega,show i+1 ≤ m from r] using j i r
    have bound (k) (h : y ∉ R k) : k*D < (R k).card := by
      induction k with
      | zero => simpa using Finset.card_pos.mpr (ne 0)
      | succ k ih =>
        have l : y ∉ R k := by
          intro a
          obtain ⟨m,f,r,b,c,u,t⟩ := (Finset.mem_filter.mp a).2
          exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,m,f,by omega,b,c,u,t⟩)
        have c := ZMod.cauchy_davenport inst.out (ne k) (show S.Nonempty from ⟨x,hx.1⟩)
        have e : (R k + S).card < p := by
          by_contra! u
          have z : R k + S = Finset.univ := Finset.eq_univ_of_card _ (by rw [ZMod.card];exact le_antisymm (small _) u)
          exact h (grow k (Finset.mem_inter.mpr ⟨by rw [z];simp,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩⟩))
        have a := Finset.card_union_add_card_inter (R k + S) T
        have b := small ((R k + S) ∪ T)
        have r := Finset.card_le_card (grow k)
        have z := ih l
        rw [Nat.succ_mul]
        have u : D = 3*S.card-(2*p+1) := rfl
        omega
    let k := 2*p/D
    have a : k*D ≤ 2*p := Nat.div_mul_le_self _ _
    have b : 2*p < (k+1)*D := (Nat.div_lt_iff_lt_mul dp).mp (Nat.lt_succ_self k)
    have m : y ∈ R k := by
      by_contra l
      have u := bound k l
      have r := small (R k)
      rw [Nat.succ_mul k D] at b
      omega
    obtain ⟨i,f,l,h⟩ := (Finset.mem_filter.mp m).2
    exact ⟨i,f,(Nat.mul_le_mul_right _ l).trans a,h⟩
  intro p inst S hs f ε he hf h
  let D := 3*S.card-(2*p+1)
  have dp : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by unfold D;omega)
  have triple (x y : ZMod p) : ∃ a ∈ S, a+x ∈ S ∧ a+(x+y) ∈ S := by
    let T := fun z => S.image fun a => a-z
    have c (z) : (T z).card = S.card := Finset.card_image_of_injective _ (fun _ _ e => by simpa using e)
    have b (A : Finset (ZMod p)) : A.card ≤ p := by simpa [ZMod.card] using Finset.card_le_univ A
    have w : (S ∩ T x ∩ T (x+y)).Nonempty := by
      apply Finset.card_pos.mp
      have l := Finset.card_union_add_card_inter S (T x)
      have r := Finset.card_union_add_card_inter (S ∩ T x) (T (x+y))
      have u := b (S ∪ T x)
      have v := b (S ∩ T x ∪ T (x+y))
      rw [c] at l r
      omega
    obtain ⟨a,t⟩ := w
    simp only [Finset.mem_inter] at t
    have m (z) (l : a ∈ T z) : a+z ∈ S := by
      obtain ⟨i,e,rfl⟩ := Finset.mem_image.mp l
      simpa using e
    exact ⟨a,t.1.1,m x t.1.2,m _ t.2⟩
  choose u hu using fun x => triple x 0
  let g := fun x => f (u x+x)/f (u x)
  have unit (x) : ‖g x‖ = 1 := by
    simp [g,hf _ (hu x).1,hf _ (hu x).2.1]
  have exactg (x) : g x*f (u x) = f (u x+x) := div_mul_cancel₀ _
    (norm_ne_zero_iff.mp (by rw [hf _ (hu x).1];exact one_ne_zero))
  have tri (a b c : ℂ) : ‖a-c‖ ≤ ‖a-b‖ + ‖b-c‖ := by
    simpa only [dist_eq_norm] using dist_triangle a b c
  have mul (a b t : ℂ) (e : ‖t‖=1) : ‖a*t-b*t‖ = ‖a-b‖ := by
    rw [← sub_mul,norm_mul,e,mul_one]
  have left (a b t : ℂ) (e : ‖t‖=1) : ‖t*a-t*b‖ = ‖a-b‖ := by
    rw [← mul_sub,norm_mul,e,one_mul]
  have shift (x a) (s : a ∈ S) (t : a+x ∈ S) :
      (D:ℝ)*‖f (a+x)-g x*f a‖ ≤ 4*(p:ℝ)*ε := by
    obtain ⟨k,w,l,z,r,v,b⟩ := walk p S hs x (u x) a ⟨(hu x).1,(hu x).2.1⟩ ⟨s,t⟩
    have ind (i : ℕ) (c : i ≤ k) : ‖f (w i+x)-g x*f (w i)‖ ≤ 2*(i:ℝ)*ε := by
      induction i with
      | zero => simp [z,exactg]
      | succ i ih =>
        let e := w (i+1)-w i
        have me : e ∈ S := b i c
        have e1 : w i + e = w (i+1) := add_sub_cancel _ _
        have e2 : (w i+x)+e = w (i+1)+x := by rw [add_right_comm,e1]
        have t1 := h _ (v i (by omega)).1 e me (by rw [e1];exact (v _ c).1)
        have t2 := h _ (v i (by omega)).2 e me (by rw [e2];exact (v _ c).2)
        rw [e1] at t1
        rw [e2] at t2
        have q := tri (f (w (i+1)+x)) (f (w i+x)*f e) (g x*f (w (i+1)))
        have j := tri (f (w i+x)*f e) (g x*f (w i)*f e) (g x*f (w (i+1)))
        rw [mul _ _ _ (hf _ me),mul_assoc,left _ _ _ (unit _),norm_sub_rev (f (w i)*f e)] at j
        push_cast
        linarith only [q,j,t1,t2,ih (by omega)]
    have m := ind k le_rfl
    rw [r] at m
    have n : (k:ℝ)*D ≤ 2*(p:ℝ) := by exact_mod_cast l
    linarith only [mul_le_mul_of_nonneg_left m dp.le,mul_le_mul_of_nonneg_right n he]
  refine ⟨g,unit,?_,?_⟩
  · intro x hx
    rw [← mul _ _ _ (hf _ (hu x).1),exactg,mul_comm (f x)]
    exact h _ (hu x).1 x hx (hu x).2.1
  intro x y
  obtain ⟨a,s,t,l⟩ := triple x y
  have e := shift (x+y) a s l
  have j := shift y (a+x) t (by rwa [add_assoc])
  rw [add_assoc] at j
  have z := shift x a s t
  have q := tri (g (x+y)*f a) (f (a+(x+y))) (g y*(g x*f a))
  have m := tri (f (a+(x+y))) (g y*f (a+x)) (g y*(g x*f a))
  rw [left _ _ _ (unit y),← mul_assoc,mul_comm (g y) (g x)] at m
  rw [norm_sub_rev (g (x+y)*f a) (f _),← mul_assoc,mul_comm (g y) (g x),mul _ _ _ (hf a s)] at q
  change (D:ℝ)*_ ≤ _
  linarith only [e,j,z,mul_le_mul_of_nonneg_left q dp.le,mul_le_mul_of_nonneg_left m dp.le]
