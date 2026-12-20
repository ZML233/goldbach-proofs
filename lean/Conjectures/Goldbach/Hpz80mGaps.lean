import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin
set_option maxHeartbeats 650000 in

theorem Conjectures.Goldbach.Hpz80mGaps : (by
  classical
  exact
    let P := fun d : ℕ => ∀ (c : Fin 5 → ℕ) (f : Fin 5 → ℕ → ℤ) (E : ℤ)
        (m : ℕ → ℕ), (∀ i k, f i (k+1) - f i k ≤ f i (k+2) - f i (k+1)) →
      let ok := fun x : Fin 5 → ℕ => (∀ i, x i ≤ c i) ∧
        (∀ j : ℕ, j ≤ 2 → ∑ i : Fin 5, i.val^j * x i = m j) ∧
        (∑ i, f i (x i)) ≤ E
      ∀ x y, ok x → ok y → x 0 < y 0 →
        ∃ z, ok z ∧ x 0 < z 0 ∧ z 0 ≤ x 0 + d
    IsLeast {d | P d} 3) := by
  classical
  intro P
  have convex (f : ℕ → ℤ) (h : ∀ k, f (k+1)-f k ≤ f (k+2)-f (k+1))
      (x y z t : ℕ) (a : min x y ≤ z) (b : z ≤ max x y) (e : z+t=x+y) :
      f z + f t ≤ f x + f y := by
    have mono : Monotone (fun k => f (k+1)-f k) := monotone_nat_of_le_succ h
    have dif (i j : ℕ) (l : i ≤ j) (d : ℕ) : f (i+d)-f i ≤ f (j+d)-f j := by
      induction d with
      | zero => simp
      | succ d ih =>
        have p : f (i+d+1)-f (i+d) ≤ f (j+d+1)-f (j+d) := mono (Nat.add_le_add_right l d)
        rw [← Nat.add_assoc,← Nat.add_assoc]
        omega
    rcases le_total x y with u|u
    · have q := dif x t (by omega) (z-x)
      rw [show x+(z-x)=z by omega,show t+(z-x)=y by omega] at q
      omega
    have q := dif y t (by omega) (z-y)
    rw [show y+(z-y)=z by omega,show t+(z-y)=x by omega] at q
    omega
  have lin (d : Fin 5 → ℤ) (p : ∀ j : ℕ, j ≤ 2 → ∑ i, (i.val:ℤ)^j*d i = 0) :
      d 0 = -d 3-3*d 4 ∧ d 1 = 3*d 3+8*d 4 ∧ d 2 = -3*d 3-6*d 4 := by
    have a := p 0 (by decide)
    have b := p 1 (by decide)
    have c := p 2 (by decide)
    norm_num [Fin.sum_univ_succ] at a b c
    omega
  have diff (m : ℕ → ℕ) (x y : Fin 5 → ℕ) (hx : ∀ j : ℕ,j ≤ 2 → ∑ i : Fin 5,i.val^j*x i = m j)
      (hy : ∀ j : ℕ,j ≤ 2 → ∑ i : Fin 5,i.val^j*y i = m j) :
      ∀ j : ℕ, j ≤ 2 → ∑ i : Fin 5,(i.val:ℤ)^j*((y i:ℤ)-x i) = 0 := by
    intro j l
    have e := congrArg (fun n : ℕ => (n:ℤ)) ((hy j l).trans (hx j l).symm)
    push_cast at e
    simp only [mul_sub,Finset.sum_sub_distrib,e,sub_self]
  constructor
  · intro c f E m h ok x y hx hy le
    suffices r : ∀ n, ∀ u, ok u → x 0 < u 0 → u 0 = n →
        ∃ z, ok z ∧ x 0 < z 0 ∧ z 0 ≤ x 0 + 3 from r _ y hy le rfl
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u hu l e
      by_cases a : n ≤ x 0+3
      · exact ⟨u,hu,l,by omega⟩
      let d := fun i => (u i:ℤ)-x i
      have large : 4 ≤ d 0 := by unfold d;omega
      obtain ⟨p,q,r⟩ := lin d (diff m x u hx.2.1 hu.2.1)
      have pick : ∃ w : Fin 5 → ℤ, (∀ j : ℕ,j ≤ 2 → ∑ i : Fin 5,(i.val:ℤ)^j*w i = 0) ∧
          1 ≤ w 0 ∧ w 0 ≤ 3 ∧ ∀ i, min 0 (d i) ≤ w i ∧ w i ≤ max 0 (d i) := by
        have cover : (1 ≤ d 0 ∧ d 1 ≤ -3 ∧ 3 ≤ d 2 ∧ d 3 ≤ -1) ∨
            (3 ≤ d 0 ∧ d 1 ≤ -8 ∧ 6 ≤ d 2 ∧ d 4 ≤ -1) ∨
            (2 ≤ d 0 ∧ d 1 ≤ -5 ∧ 3 ≤ d 2 ∧ 1 ≤ d 3 ∧ d 4 ≤ -1) ∨
            (1 ≤ d 0 ∧ d 1 ≤ -2 ∧ 2 ≤ d 3 ∧ d 4 ≤ -1) ∨
            (1 ≤ d 0 ∧ d 1 ≤ -1 ∧ d 2 ≤ -3 ∧ 5 ≤ d 3 ∧ d 4 ≤ -2) ∨
            (1 ≤ d 0 ∧ d 2 ≤ -6 ∧ 8 ≤ d 3 ∧ d 4 ≤ -3) := by
          by_cases b : 0 ≤ d 4
          · exact Or.inl (by omega)
          by_cases c : d 3 ≤ 0
          · exact Or.inr (Or.inl (by omega))
          by_cases l : d 3+2*d 4 < 0
          · exact Or.inr (Or.inr (Or.inl (by omega)))
          by_cases j : d 1 ≤ -2
          · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
          by_cases k : d 1 ≤ -1
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))
        rcases cover with t|t|t|t|t|t
        · refine ⟨![1,-3,3,-1,0],?_,by decide,by decide,?_⟩
          · intro j hj
            have z : j = 0 ∨ j = 1 ∨ j = 2 := by omega
            rcases z with rfl|rfl|rfl <;> norm_num [Fin.sum_univ_succ]
          intro i
          fin_cases i <;> simp <;> omega
        · refine ⟨![3,-8,6,0,-1],?_,by decide,by decide,?_⟩
          · intro j hj
            have z : j = 0 ∨ j = 1 ∨ j = 2 := by omega
            rcases z with rfl|rfl|rfl <;> norm_num [Fin.sum_univ_succ]
          intro i
          fin_cases i <;> simp <;> omega
        · refine ⟨![2,-5,3,1,-1],?_,by decide,by decide,?_⟩
          · intro j hj
            have z : j = 0 ∨ j = 1 ∨ j = 2 := by omega
            rcases z with rfl|rfl|rfl <;> norm_num [Fin.sum_univ_succ]
          intro i
          fin_cases i <;> simp <;> omega
        · refine ⟨![1,-2,0,2,-1],?_,by decide,by decide,?_⟩
          · intro j hj
            have z : j = 0 ∨ j = 1 ∨ j = 2 := by omega
            rcases z with rfl|rfl|rfl <;> norm_num [Fin.sum_univ_succ]
          intro i
          fin_cases i <;> simp <;> omega
        · refine ⟨![1,-1,-3,5,-2],?_,by decide,by decide,?_⟩
          · intro j hj
            have z : j = 0 ∨ j = 1 ∨ j = 2 := by omega
            rcases z with rfl|rfl|rfl <;> norm_num [Fin.sum_univ_succ]
          intro i
          fin_cases i <;> simp <;> omega
        · refine ⟨![1,0,-6,8,-3],?_,by decide,by decide,?_⟩
          · intro j hj
            have z : j = 0 ∨ j = 1 ∨ j = 2 := by omega
            rcases z with rfl|rfl|rfl <;> norm_num [Fin.sum_univ_succ]
          intro i
          fin_cases i <;> simp <;> omega
      obtain ⟨w,hw,lo,up,between⟩ := pick
      let z := fun i => ((x i:ℤ)+w i).toNat
      let t := fun i => ((u i:ℤ)-w i).toNat
      have step (i) : min (x i) (u i) ≤ z i ∧ z i ≤ max (x i) (u i) ∧
          z i + t i = x i + u i ∧ (z i:ℤ) = x i + w i ∧ (t i:ℤ) = u i - w i := by
        have b := between i
        unfold d at b
        unfold z t
        omega
      have cost := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
        convex (f i) (h i) (x i) (u i) (z i) (t i) (step i).1 (step i).2.1 (step i).2.2.1
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at cost
      have sizes (i) : z i ≤ c i ∧ t i ≤ c i := by
        have := step i
        have a := hx.1 i
        have b := hu.1 i
        omega
      have eq0 := step 0
      by_cases b : (∑ i,f i (z i)) ≤ E
      · refine ⟨z,⟨fun i => (sizes i).1,?_,b⟩,by omega,by omega⟩
        intro j l
        have e := congrArg (fun n : ℕ => (n:ℤ)) (hx.2.1 j l)
        push_cast at e
        apply Nat.cast_injective (R := ℤ)
        push_cast
        simp only [fun i => (step i).2.2.2.1,mul_add,Finset.sum_add_distrib,hw j l,e,add_zero]
      refine ih (t 0) (by omega) t ⟨fun i => (sizes i).2,?_,?_⟩ (by omega) rfl
      · intro j l
        have e := congrArg (fun n : ℕ => (n:ℤ)) (hu.2.1 j l)
        push_cast at e
        apply Nat.cast_injective (R := ℤ)
        push_cast
        simp only [fun i => (step i).2.2.2.2,mul_sub,Finset.sum_sub_distrib,hw j l,e,sub_zero]
      have r := hx.2.2
      have s := hu.2.2
      omega
  · intro d hd
    let x : Fin 5 → ℕ := ![0,8,0,0,1]
    let y : Fin 5 → ℕ := ![3,0,6,0,0]
    let c : Fin 5 → ℕ := ![3,8,6,0,1]
    let m := fun j : ℕ => ∑ i : Fin 5, i.val^j*x i
    have l (j : ℕ) (hj : j ≤ 2) : ∑ i : Fin 5,i.val^j*y i = m j := by
      have z : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases z with rfl|rfl|rfl <;> norm_num [m,x,y,Fin.sum_univ_succ]
    change P d at hd
    obtain ⟨z,hz,a,b⟩ := hd c (fun _ _ => 0) 0 m (by intros;simp) x y
      ⟨by decide,fun _ _ => rfl,by simp⟩ ⟨by decide,l,by simp⟩ (by decide)
    have e := (lin _ (diff m x z (fun _ _ => rfl) hz.2.1)).1
    have s := hz.1 3
    norm_num [x,c] at e s a b
    omega
