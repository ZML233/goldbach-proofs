import Conjectures.Goldbach.TmSevenControlTemplates.Base
open Seven
set_option maxHeartbeats 8000000 in

theorem Conjectures.Goldbach.TmSevenControlTemplates : (by
  classical
  exact
    ∀ (w : Bool) (k a b c : ℕ), k ≤ 2 → 2 ≤ a → 2 ≤ b → 2 ≤ c →
    (k < 2 → b ≤ a) → (k = 2 → b = 2) →
    let p := fun x y z : ℕ => if k = 0 then x+y else if k = 1 then z else x
    let q := fun x y z : ℕ => if k = 1 then x+y else z
    let head := fun x y z : ℕ =>
      if k = 0 then x+2 else if k = 1 then z+x+4 else x+z+4
    let src := fun (r s : ℤ) (i : ℤ) =>
      if k = 0 then decide ((1 ≤ i ∧ i ≤ r) ∨ (r+2 ≤ i ∧ i ≤ r+s+2))
      else if i = r+1 ∨ (k = 2 ∧ i = r+s+3) then w
      else decide ((1 ≤ i ∧ i ≤ r) ∨ (r+3 ≤ i ∧ i ≤ r+s+2))
    let dst := fun (r s t : ℤ) (i : ℤ) =>
      let m := if k = 2 then r+s else r-1
      let n := if k = 2 then 2 else s+1
      decide ((t ≤ i ∧ i ≤ t+m) ∨ (t+m+2 ≤ i ∧ i ≤ t+m+n+2))
    let R : ℤ := p a b c
    let S : ℤ := q a b c
    let maps := fun (x y z : ℕ) (t : ℤ) (φ : ℤ → ℤ) =>
      StrictMono φ ∧ φ t = t ∧ φ (t+1) = t+1 ∧
      φ (head x y z) = (head a b c : ℤ) ∧
      φ ((head x y z : ℤ)+1) = (head a b c : ℤ)+1 ∧
      ∀ i v : ℤ, φ i ≤ v → v < φ (i+1) →
        src R S v = src (p x y z) (q x y z) i ∧
        dst R S t v = dst (p x y z) (q x y z) t i
    let cls := fun (d n : ℕ) => if k = 0 then min d 4 else
      if k = 1 then min d 3 else min n 3
    let x := if k = 2 then 2 else cls b c
    let y := x
    let z := if k = 2 then cls b c else 2
    let r : ℤ := p x y z
    let A : ℤ := if k = 1 then r+3 else 2
    let B : ℤ := if k = 1 then r+x+5 else (x:ℤ)+3
    let grow := fun (u i : ℤ) (v : ℕ) => if i = u then (v:ℤ) else 0
    (∀ t : ℤ, 0 ≤ t → t ≤ 1 →
      let C : ℤ := if k = 1 then t+1 else r+3
      ∃ φ : ℤ → ℤ, maps x y z t φ ∧
        ∀ i : ℤ, φ (i+1) - φ i =
          1 + grow A i (a-x) + grow B i (b-y) + grow C i (c-z)) ∧
    (∀ u v n : ℕ, 2 ≤ u → 2 ≤ v → 2 ≤ n → (k < 2 → v ≤ u) →
      (k = 2 → v = 2) → ∀ ψ : ℤ → ℤ, maps u v n 0 ψ → cls v n = cls b c)) := by
  classical
  intro w k a b c hk ha hb hc hba hb2 p q head src dst R S maps cls x y z r A B grow
  constructor
  · intro t ht ht' C
    let φ := stretch A B C (a-x) (b-y) (c-z)
    have hm : StrictMono φ := mono _ _ _ _ _ _
    refine ⟨φ,⟨hm,?_,?_,?_,?_,?_⟩,diff _ _ _ _ _ _⟩
    · dsimp only [φ,stretch,ext,A,B,C,r,y,x,z,p,cls]
      (try split_ifs) <;> omega
    · dsimp only [φ,stretch,ext,A,B,C,r,y,x,z,p,cls]
      (try split_ifs) <;> omega
    · dsimp only [φ,stretch,ext,A,B,C,head,r,y,x,z,p,cls]
      (try split_ifs) <;> omega
    · dsimp only [φ,stretch,ext,A,B,C,head,r,y,x,z,p,cls]
      (try split_ifs) <;> omega
    intro i v hl hu
    have E := edge φ hm i v hl hu
    let s : ℤ := q x y z
    have casesK : k=0 ∨ k=1 ∨ k=2 := by omega
    rcases casesK with h|h|h <;> subst k
    · have e0 := E (1) (1) (by
          simp [φ,stretch,ext,A,B,C,r,s,R,S,y,x,z,cls,p,q]
          <;> (try split_ifs) <;> omega)
      have e1 := E (r+1) (R+1) (by
          simp [φ,stretch,ext,A,B,C,r,s,R,S,y,x,z,cls,p,q]
          <;> (try split_ifs) <;> omega)
      have e2 := E (r+2) (R+2) (by
          simp [φ,stretch,ext,A,B,C,r,s,R,S,y,x,z,cls,p,q]
          <;> (try split_ifs) <;> omega)
      have e3 := E (r+s+3) (R+S+3) (by
          simp [φ,stretch,ext,A,B,C,r,s,R,S,y,x,z,cls,p,q]
          <;> (try split_ifs) <;> omega)
      have e4 := E (t) (t) (by
          simp [φ,stretch,ext,A,B,C,r,s,R,S,y,x,z,cls,p,q]
          <;> (try split_ifs) <;> omega)
      have e5 := E (t+r) (t+R) (by
          simp [φ,stretch,ext,A,B,C,r,s,R,S,y,x,z,cls,p,q]
          <;> (try split_ifs) <;> omega)
      have e6 := E (t+r+1) (t+R+1) (by
          simp [φ,stretch,ext,A,B,C,r,s,R,S,y,x,z,cls,p,q]
          <;> (try split_ifs) <;> omega)
      have e7 := E (t+r+s+3) (t+R+S+3) (by
          simp [φ,stretch,ext,A,B,C,r,s,R,S,y,x,z,cls,p,q]
          <;> (try split_ifs) <;> omega)
      change src R S v = src r s i ∧ dst R S t v = dst r s t i
      simp only [src,dst,show (0:ℕ) ≠ 1 by decide,show (1:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 0 by decide,show (0:ℕ) ≠ 2 by decide,show (1:ℕ) ≠ 2 by decide,ite_false,ite_true,true_and,false_and,or_false]
      constructor
      · (try split_ifs) <;> first | rfl | apply (colors _ _).2; omega | omega
      · exact (colors _ _).2 (by omega)
    · have e0 := E (1) (1) (by
          simp [φ,stretch,ext,A,B,C,r,s,R,S,y,x,z,cls,p,q]
          <;> (try split_ifs) <;> omega)
      have e1 := E (r+1) (R+1) (by
          simp [φ,stretch,ext,A,B,C,r,s,R,S,y,x,z,cls,p,q]
          <;> (try split_ifs) <;> omega)
      have e2 := E (r+2) (R+2) (by
          simp [φ,stretch,ext,A,B,C,r,s,R,S,y,x,z,cls,p,q]
          <;> (try split_ifs) <;> omega)
      have e3 := E (r+3) (R+3) (by
          simp [φ,stretch,ext,A,B,C,r,s,R,S,y,x,z,cls,p,q]
          <;> (try split_ifs) <;> omega)
      have e4 := E (r+s+3) (R+S+3) (by
          simp [φ,stretch,ext,A,B,C,r,s,R,S,y,x,z,cls,p,q]
          <;> (try split_ifs) <;> omega)
      have e5 := E (t) (t) (by
          simp [φ,stretch,ext,A,B,C,r,s,R,S,y,x,z,cls,p,q]
          <;> (try split_ifs) <;> omega)
      have e6 := E (t+r) (t+R) (by
          simp [φ,stretch,ext,A,B,C,r,s,R,S,y,x,z,cls,p,q]
          <;> (try split_ifs) <;> omega)
      have e7 := E (t+r+1) (t+R+1) (by
          simp [φ,stretch,ext,A,B,C,r,s,R,S,y,x,z,cls,p,q]
          <;> (try split_ifs) <;> omega)
      have e8 := E (t+r+s+3) (t+R+S+3) (by
          simp [φ,stretch,ext,A,B,C,r,s,R,S,y,x,z,cls,p,q]
          <;> (try split_ifs) <;> omega)
      change src R S v = src r s i ∧ dst R S t v = dst r s t i
      simp only [src,dst,show (0:ℕ) ≠ 1 by decide,show (1:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 0 by decide,show (0:ℕ) ≠ 2 by decide,show (1:ℕ) ≠ 2 by decide,ite_false,ite_true,true_and,false_and,or_false]
      constructor
      · (try split_ifs) <;> first | rfl | apply (colors _ _).2; omega | omega
      · exact (colors _ _).2 (by omega)
    · have e0 := E (1) (1) (by
          simp [φ,stretch,ext,A,B,C,r,s,R,S,y,x,z,cls,p,q]
          <;> (try split_ifs) <;> omega)
      have e1 := E (r+1) (R+1) (by
          simp [φ,stretch,ext,A,B,C,r,s,R,S,y,x,z,cls,p,q]
          <;> (try split_ifs) <;> omega)
      have e2 := E (r+2) (R+2) (by
          simp [φ,stretch,ext,A,B,C,r,s,R,S,y,x,z,cls,p,q]
          <;> (try split_ifs) <;> omega)
      have e3 := E (r+3) (R+3) (by
          simp [φ,stretch,ext,A,B,C,r,s,R,S,y,x,z,cls,p,q]
          <;> (try split_ifs) <;> omega)
      have e4 := E (r+s+3) (R+S+3) (by
          simp [φ,stretch,ext,A,B,C,r,s,R,S,y,x,z,cls,p,q]
          <;> (try split_ifs) <;> omega)
      have e5 := E (r+s+4) (R+S+4) (by
          simp [φ,stretch,ext,A,B,C,r,s,R,S,y,x,z,cls,p,q]
          <;> (try split_ifs) <;> omega)
      have e6 := E (t) (t) (by
          simp [φ,stretch,ext,A,B,C,r,s,R,S,y,x,z,cls,p,q]
          <;> (try split_ifs) <;> omega)
      have e7 := E (t+r+s+1) (t+R+S+1) (by
          simp [φ,stretch,ext,A,B,C,r,s,R,S,y,x,z,cls,p,q]
          <;> (try split_ifs) <;> omega)
      have e8 := E (t+r+s+2) (t+R+S+2) (by
          simp [φ,stretch,ext,A,B,C,r,s,R,S,y,x,z,cls,p,q]
          <;> (try split_ifs) <;> omega)
      have e9 := E (t+r+s+5) (t+R+S+5) (by
          simp [φ,stretch,ext,A,B,C,r,s,R,S,y,x,z,cls,p,q]
          <;> (try split_ifs) <;> omega)
      change src R S v = src r s i ∧ dst R S t v = dst r s t i
      simp only [src,dst,show (0:ℕ) ≠ 1 by decide,show (1:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 0 by decide,show (0:ℕ) ≠ 2 by decide,show (1:ℕ) ≠ 2 by decide,ite_false,ite_true,true_and,false_and,or_false]
      constructor
      · (try split_ifs) <;> first | rfl | apply (colors _ _).2; omega | omega
      · exact (colors _ _).2 (by omega)
  · intro u v n hu hv hn hvu hv2 ψ hψ
    obtain ⟨hm,h0,_,hH,hH',hcol⟩ := hψ
    have each (i : ℤ) := hcol i (ψ i) le_rfl (hm (show i<i+1 by omega))
    have one := each (head u v n)
    have two := each ((head u v n:ℤ)+1)
    rw [hH] at one
    rw [hH'] at two
    have casesK : k=0 ∨ k=1 ∨ k=2 := by omega
    rcases casesK with h|h|h <;> subst k
    · have e := one.2
      have e' := two.2
      simp only [src,dst,head,R,S,p,q,cls,colors,show (0:ℕ) ≠ 1 by decide,show (1:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 1 by decide,show (2:ℕ) ≠ 0 by decide,show (0:ℕ) ≠ 2 by decide,show (1:ℕ) ≠ 2 by decide,ite_false,ite_true,true_and,false_and,or_false] at e e' ⊢
      omega
    · have e := two.1
      simp only [src,dst,head,R,S,p,q,cls,colors,show (0:ℕ) ≠ 1 by decide,show (1:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 1 by decide,show (2:ℕ) ≠ 0 by decide,show (0:ℕ) ≠ 2 by decide,show (1:ℕ) ≠ 2 by decide,ite_false,ite_true,true_and,false_and,or_false] at e ⊢
      (try split_ifs at e) <;> try simp only [colors] at e
      all_goals omega
    · let j : ℤ := (u:ℤ)+n+1
      have pos : 0 < ψ j := by rw [← h0]; exact hm (by unfold j; omega)
      have top : ψ j < (a:ℤ)+c+4 := by
        have he : ψ j < ψ (head u v n) := hm (by simp [head,j])
        rw [hH] at he
        simpa [head] using he
      have dz := (each j).2
      simp only [src,dst,head,R,S,p,q,cls,colors,show (0:ℕ) ≠ 1 by decide,show (1:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 1 by decide,show (2:ℕ) ≠ 0 by decide,show (0:ℕ) ≠ 2 by decide,show (1:ℕ) ≠ 2 by decide,ite_false,ite_true,true_and,false_and,or_false] at dz
      have gap : ψ j = (a:ℤ)+c+1 := by
        have je : j=(u:ℤ)+n+1 := rfl
        omega
      have lo := hm (show j-1 < j by omega)
      have col := (hcol (j-1) ((a:ℤ)+c) (by omega) (by rw [show j-1+1=j by omega]; omega)).1
      simp only [src,dst,head,R,S,p,q,cls,colors,show (0:ℕ) ≠ 1 by decide,show (1:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 1 by decide,show (2:ℕ) ≠ 0 by decide,show (0:ℕ) ≠ 2 by decide,show (1:ℕ) ≠ 2 by decide,ite_false,ite_true,true_and,false_and,or_false] at col ⊢
      have je : j=(u:ℤ)+n+1 := rfl
      (try split_ifs at col) <;> try simp only [colors] at col
      all_goals omega
