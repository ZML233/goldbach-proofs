import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.Order
import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.CapCheck

namespace SixBridge.Layers
open Equiv HamOdd.Thin Caps
variable {X : Type} {m : ℕ} {T : Perm X} {R S : Rail X}

def marks (R S : Rail X) : ℕ → X
  | 0 => R.x
  | 1 => R.u
  | 2 => R.v
  | 3 => S.x
  | 4 => S.u
  | _ => S.v

lemma marks_ne (d : R.far S) : ([0,1,2,3,4,5].map (marks R S)).Nodup := by
  have r : ¬ S.hit R.x := d _ (.inl rfl)
  have u : ¬ S.hit R.u := d _ (.inr (.inl rfl))
  have v : ¬ S.hit R.v := d _ (.inr (.inr rfl))
  simp only [Rail.hit,not_or] at r u v
  simp [marks,R.xu,R.xv,R.uv,S.xu,S.xv,S.uv,r.1,r.2.1,r.2.2,u.1,u.2.1,u.2.2,
    v.1,v.2.1,v.2.2]

lemma along_ok {f : ℕ → ℤ} {l : List ℕ}
    (h : List.IsChain (fun i j => f (i+6) = f j) l) :
    ∀ e ∈ along l, f e.1 = f e.2 := by
  induction l with
  | nil => simp [along]
  | cons a l ih =>
    cases l with
    | nil => simp [along]
    | cons b l =>
      rw [List.isChain_cons_cons] at h
      intro e he
      change e ∈ (a+6,b) :: along (b::l) at he
      rcases List.mem_cons.mp he with rfl|he
      · exact h.1
      · exact ih h.2 _ he

lemma odd_tips (R : Rail X) (hm : 0 < m) (ev : Even m) :
    R.tip (m-1) = R.v ∧ R.tip m = R.u := by
  have odd : ¬ Even (m-1) := by rw [Nat.even_iff] at ev ⊢; omega
  simp [Rail.tip,odd,ev]

def values (R S : Rail X) (lo hi : X → ℤ) (i : ℕ) :=
  if i < 6 then lo (marks R S i) else hi (marks R S (i-6))

lemma left_ok (R S : Rail X) (lo hi : X → ℤ) (r : Bool)
    (a : lo (R.dir r).x = lo (R.dir r).u)
    (b : hi (R.dir r).x = hi (R.dir r).v)
    (c : hi (R.dir r).u = lo (R.dir r).v) :
    ∀ e ∈ pairs 0 r, values R S lo hi e.1 = values R S lo hi e.2 := by
  cases r <;> intro e he <;> simp [pairs] at he <;>
    rcases he with rfl|rfl|rfl <;> first | exact a | exact b | exact c

lemma right_ok (R S : Rail X) (lo hi : X → ℤ) (s : Bool)
    (a : lo (S.dir s).x = lo (S.dir s).u)
    (b : hi (S.dir s).x = hi (S.dir s).v)
    (c : hi (S.dir s).u = lo (S.dir s).v) :
    ∀ e ∈ pairs 3 s, values R S lo hi e.1 = values R S lo hi e.2 := by
  cases s <;> intro e he <;> simp [pairs] at he <;>
    rcases he with rfl|rfl|rfl <;> first | exact a | exact b | exact c

lemma boundSix (i : ℕ) (h : i ∈ [0,1,2,3,4,5]) : i < 6 := by
  simp at h
  omega

set_option maxHeartbeats 1000000 in
lemma odd_boundary [Fintype X] (ht : T.IsCycleOn Set.univ) (d : R.far S)
    (hm : 0 < m) (ev : Even m) :
    ∃ a b, Boundary T (R.dir a) (S.dir b) m := by
  classical
  let U := ([0,1,2,3,4,5].map (marks R S)).toFinset
  have mem (x) : x ∈ U ↔ R.hit x ∨ S.hit x := by
    simp [U,marks,Rail.hit,or_assoc]
  obtain ⟨k,p,c⟩ := order_marks ht (U:=U) (marks R S) [1,2,3,4,5] (marks_ne d)
    (fun _ => List.mem_toFinset.symm)
  obtain ⟨a,b,h⟩ := Caps.choose p
  refine ⟨a,b,?_⟩
  intro lo hi wrap plain ra rb rc sa sb sc
  have outside (x : X) (hx : x ∉ U) : lo x = hi x := by
    rw [mem,not_or] at hx
    exact plain _ (by rw [Rail.hit_dir]; exact hx.1) (by rw [Rail.hit_dir]; exact hx.2)
  rw [(odd_tips _ hm ev).1] at rb sb
  rw [(odd_tips _ hm ev).2] at rc sc
  let F := values R S lo hi
  have chain : List.IsChain (fun i j => F (i+6) = F j) (0::k ++ [0]) := by
    have size (j) (hj : j ∈ 0::k ++ [0]) : j < 6 := by
      apply boundSix
      simp only [List.mem_cons,List.mem_append,p.mem_iff] at hj ⊢
      tauto
    rw [List.isChain_iff_getElem] at c ⊢
    intro i hi'
    have g := through wrap outside (c i hi')
    simp only [F,values,Nat.add_sub_cancel,
      ite_eq_left (size _ (List.getElem_mem hi'))]
    exact g
  have he : ∀ e ∈ pairs 0 a ++ pairs 3 b ++ along (0::k ++ [0]), F e.1 = F e.2 := by
    intro e he
    simp only [List.mem_append] at he
    rcases he with (h|h)|h
    · exact left_ok R S lo hi a ra rb rc e h
    · exact right_ok R S lo hi b sa sb sc e h
    · exact along_ok chain e h
  apply spread ht wrap outside (z:=R.x) ((mem _).mpr (.inl (.inl rfl)))
  intro x hx
  obtain ⟨i,hi',rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
  have eq := Caps.sound F he (show check 12 _ [0,1,2,3,4,5] 0 = true from h) i hi'
  change values R S lo hi i = _ at eq
  rw [values,ite_eq_left (boundSix _ hi')] at eq
  exact eq

end SixBridge.Layers
