import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin

theorem Conjectures.Goldbach.Hpz75sGap : (by
  classical
  exact
    ∀ (G : Type) [AddCommGroup G] [Fintype G],
      let X := G × ZMod 3
      let loss := fun (c : X → X → ZMod 3) (t : X → ZMod 3) =>
        (Finset.univ.filter fun p : X × X => t p.1 + t p.2 - t (p.1+p.2) ≠ c p.1 p.2).card
      IsLeast {k : ℕ | ∃ (c : X → X → ZMod 3) (t : X → ZMod 3),
        (∀ x y z, c x y + c (x+y) z = c y z + c x (y+z)) ∧
        (∀ s, 0 < loss c s) ∧ k = loss c t}
        (2*(Fintype.card G)^2)) := by
  classical
  have mode :
    ∀ (G U : Type) [AddCommGroup G] [Fintype G] [AddCommGroup U]
        (c : G → G → U) (t : G → U),
      (∀ x y z, c x y + c (x+y) z = c y z + c x (y+z)) →
      let N := Fintype.card G
      let E := (Finset.univ.filter fun p : G × G => t p.1 + t p.2 - t (p.1+p.2) ≠ c p.1 p.2).card
      9*E < 2*N^2 →
        ∀ x, ∃! u : U, 2*N < 3*(Finset.univ.filter fun y => c x y + t (x+y) - t y = u).card := by
    intro G U _ _ _ c t coc N E low x
    let f := fun y => c x y + t (x+y) - t y
    let B := fun a => Finset.univ.filter fun y => f y = a
    let W := Finset.univ.filter fun p : G × G => t p.1 + t p.2 - t (p.1+p.2) ≠ c p.1 p.2
    let V := Finset.univ.filter fun p : G × G => f p.1 ≠ f p.2
    let g := fun p : G × G => (p.1,p.1+p.2)
    let j := fun p : G × G => (p.1-x,p.1-x+p.2)
    have sub : V ⊆ W.image g ∪ W.image j := by
      rintro ⟨y,z⟩ m
      have ne : f y ≠ f z := (Finset.mem_filter.mp m).2
      by_cases a : t y + t (z-y) - t (y+(z-y)) ≠ c y (z-y)
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(y,z-y),Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,a⟩,by simp [g]⟩)
      by_cases b : t (x+y) + t (z-y) - t (x+y+(z-y)) ≠ c (x+y) (z-y)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x+y,z-y),Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,b⟩,by simp [j]⟩)
      push Not at a b
      have e := coc x y (z-y)
      rw [← a,← b,add_sub_cancel,add_assoc,add_sub_cancel] at e
      exfalso
      apply ne
      unfold f
      exact sub_eq_zero.mp (by convert sub_eq_zero.mpr e using 1;abel)
    have bound : V.card ≤ E+E := (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
    obtain ⟨y,_,maxi⟩ := Finset.exists_max_image Finset.univ (fun z => (B (f z)).card) Finset.univ_nonempty
    let m := (B (f y)).card
    have mn : m ≤ N := Finset.card_le_univ _
    have sum : V.card = ∑ z : G, (N-(B (f z)).card) := by
      change (Finset.univ.filter (fun p : G × G => f p.1 ≠ f p.2)).card = _
      rw [← Nat.cast_id (Finset.card _),← Finset.sum_boole, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.sum_boole,Nat.cast_id]
      have u : Finset.univ.filter (fun w => f z ≠ f w) = (B (f z))ᶜ := by ext w;simp [B,eq_comm]
      rw [u,Finset.card_compl]
    have first : N*(N-m) ≤ V.card := by
      rw [sum]
      simpa [N] using Finset.sum_le_sum (s := Finset.univ) (fun z hz =>
        Nat.sub_le_sub_left (maxi z hz) N)
    have second : 2*m*(N-m) ≤ V.card := by
      let S := B (f y)
      have ss : S ×ˢ Sᶜ ∪ Sᶜ ×ˢ S ⊆ V := by
        rintro ⟨i,j⟩ u
        simp [S,B] at u
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
          change f i ≠ f j
          rcases u with ⟨a,b⟩|⟨a,b⟩ <;> intro eq <;> simp_all only [not_true_eq_false]⟩
      have dis : Disjoint (S ×ˢ Sᶜ) (Sᶜ ×ˢ S) := by
        apply Finset.disjoint_left.mpr
        intro u a b
        exact Finset.mem_compl.mp (Finset.mem_product.mp b).1 (Finset.mem_product.mp a).1
      have u := Finset.card_le_card ss
      rw [Finset.card_union_of_disjoint dis,Finset.card_product,Finset.card_product,Finset.card_compl] at u
      change m*(N-m)+(N-m)*m ≤ _ at u
      rw [mul_comm (N-m),← two_mul,← mul_assoc] at u
      exact u
    have good : 2*N < 3*m := by
      have a : (N:ℤ) = m+((N-m:ℕ):ℤ) := by omega
      zify at first second bound low ⊢
      have z : (N:ℤ) ≤ 2*m := by
        by_contra! l
        nlinarith
      by_contra! l
      nlinarith [mul_nonneg (sub_nonneg.mpr z) (sub_nonneg.mpr l)]
    refine ⟨f y,good,?_⟩
    intro a ha
    change 2*N < 3*(B a).card at ha
    by_contra u
    have dis : Disjoint (B a) (B (f y)) := Finset.disjoint_left.mpr fun _ i j =>
      u ((Finset.mem_filter.mp i).2.symm.trans (Finset.mem_filter.mp j).2)
    have b := Finset.card_le_univ (B a ∪ B (f y))
    rw [Finset.card_union_of_disjoint dis] at b
    change (B a).card + m ≤ N at b
    omega
  have glue :
    ∀ (G U : Type) [AddCommGroup G] [Fintype G] [AddCommGroup U]
        (c : G → G → U) (t s : G → U),
      (∀ x y z, c x y + c (x+y) z = c y z + c x (y+z)) →
      let N := Fintype.card G
      let h := (Finset.univ.filter fun x => t x ≠ s x).card
      let E := (Finset.univ.filter fun p : G × G => t p.1 + t p.2 - t (p.1+p.2) ≠ c p.1 p.2).card
      (∀ x, 2*N < 3*(Finset.univ.filter fun y => c x y + t (x+y) - t y = s x).card) →
      (∀ x y, s x + s y - s (x+y) = c x y) ∧ 2*N*h ≤ 3*E ∧ 3*N*h ≤ E+6*h^2 := by
    intro G U _ _ _ c t s coc N h E hyp
    let B := fun x => Finset.univ.filter fun y => c x y+t (x+y)-t y = s x
    have good (x y) : s x+s y-s (x+y) = c x y := by
      let T := (B x).image (fun i => i-y)
      have eq : T.card = (B x).card := Finset.card_image_of_injective _ (fun _ _ e => by simpa using e)
      have m : (T ∩ B y ∩ B (x+y)).Nonempty := by
        have a := Finset.card_union_add_card_inter T (B y)
        have b := Finset.card_union_add_card_inter (T ∩ B y) (B (x+y))
        have l : (T ∪ B y).card ≤ N := Finset.card_le_univ _
        have r : ((T ∩ B y) ∪ B (x+y)).card ≤ N := Finset.card_le_univ _
        have u (i) : 2*N < 3*(B i).card := hyp i
        apply Finset.card_pos.mp
        have := u x
        have := u y
        have := u (x+y)
        omega
      obtain ⟨z,hz⟩ := m
      obtain ⟨a,b⟩ := Finset.mem_inter.mp hz
      obtain ⟨d,e⟩ := Finset.mem_inter.mp a
      obtain ⟨w,hw,ew⟩ := Finset.mem_image.mp d
      have q : y+z=w := by rw [← ew,add_sub_cancel]
      rw [← (Finset.mem_filter.mp hw).2,← (Finset.mem_filter.mp e).2,← (Finset.mem_filter.mp b).2,
        ← q,← add_assoc x y z]
      have v := coc x y z
      exact sub_eq_zero.mp (by convert sub_eq_zero.mpr v.symm using 1;abel)
    let u := fun i => if t i ≠ s i then 1 else (0:ℕ)
    let b := fun i j => if t i+t j-t (i+j) ≠ c i j then 1 else (0:ℕ)
    have sum : (∑ i, u i) = h := by unfold u h;rw [Finset.sum_boole,Nat.cast_id]
    have count : E = ∑ i, ∑ j, b i j := by
      unfold E b
      rw [← Nat.cast_id (Finset.card _),← Finset.sum_boole,Fintype.sum_prod_type]
    refine ⟨good,?_,?_⟩
    · rw [count,← sum,Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      by_cases l : t i ≠ s i
      · have sub : B i ⊆ Finset.univ.filter (fun j => t i+t j-t (i+j) ≠ c i j) := by
          intro j hj
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun a => l ?_⟩
          rw [← (Finset.mem_filter.mp hj).2,← a]
          abel
        have k : 2*N < 3*(B i).card := hyp i
        have e := Finset.card_le_card sub
        unfold b
        rw [Finset.sum_boole,Nat.cast_id,show u i=1 by simp [u,l]]
        omega
      simp [u,not_ne_iff.mp l]
    · have pt (i j) : u i+u j+u (i+j) ≤ b i j+2*(u i*u j+u i*u (i+j)+u j*u (i+j)) := by
        unfold u b
        have a := good i j
        split_ifs <;> first | decide | grind
      have e := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
        Finset.sum_le_sum (s := Finset.univ) fun j _ => pt i j
      have sh (i) : (∑ j, u (i+j)) = h := (Equiv.sum_comp (Equiv.addLeft i) u).trans sum
      have sh' (j) : (∑ i, u (i+j)) = h := (Equiv.sum_comp (Equiv.addRight j) u).trans sum
      have z : (∑ i, ∑ j, u j*u (i+j)) = h*h := by
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum,sh',← Finset.sum_mul,sum]
      simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,sh,sum,z,← count,
        Finset.sum_const,Finset.card_univ,smul_eq_mul] at e
      unfold N
      nlinarith
  intro G _ _ X loss
  have zero (c : X → X → ZMod 3) (s : X → ZMod 3) :
      loss c s = 0 ↔ ∀ x y, s x+s y-s (x+y)=c x y := by
    simp [loss,Finset.card_eq_zero,Finset.ext_iff]
  constructor
  · let C := fun a b : ZMod 3 => if a=b then a else 0
    let c := fun x y : X => C x.2 y.2
    refine ⟨c,0,?_,?_,?_⟩
    · have u : ∀ a b d : ZMod 3, C a b+C (a+b) d=C b d+C a (b+d) := by
        unfold C
        decide
      exact fun x y z => u x.2 y.2 z.2
    · intro s
      apply Nat.pos_of_ne_zero
      intro l
      let t := fun a : ZMod 3 => s (0,a)
      have e (i j) : t i+t j-t (i+j)=C i j := by
        simpa [t,c,X] using (zero c s).mp l (0,i) (0,j)
      have no : ∀ a b d : ZMod 3, a+a-a=C 0 0 → b+b-d=C 1 1 → b+d-a=C 1 2 → False := by
        unfold C
        decide
      apply no (t 0) (t 1) (t 2)
      · simpa using e 0 0
      · exact e 1 1
      · have u := e 1 2
        rw [show (1:ZMod 3)+2=0 by decide] at u
        exact u
    · let P := (Finset.univ : Finset (ZMod 3 × ZMod 3)).filter fun p => 0 ≠ C p.1 p.2
      have p : P.card = 2 := by unfold P C;decide
      have h : 2*(Fintype.card G)^2 = (((Finset.univ : Finset (G × G)) ×ˢ P)).card := by
        rw [Finset.card_product,p,Finset.card_univ,Fintype.card_prod,sq,mul_comm 2]
      rw [h]
      unfold loss
      refine Finset.card_bij (fun t _ => ((t.1.1,t.2.1),(t.1.2,t.2.2))) ?_ ?_ ?_
      · intro t ht
        simpa [P,c,X] using ht
      · rintro ⟨⟨a,b⟩,⟨d,e⟩⟩ _ ⟨⟨f,g⟩,⟨h,i⟩⟩ _ t
        simp [X] at t ⊢
        tauto
      · rintro ⟨⟨a,b⟩,⟨d,e⟩⟩ ht
        exact ⟨((a,d),(b,e)),by simpa [P,c,X] using ht,rfl⟩
  · rintro _ ⟨c,t,eq,non,rfl⟩
    by_contra! u
    have l : 9*loss c t < 2*(Fintype.card X)^2 := by
      rw [show Fintype.card X = Fintype.card G*3 by simp [X,ZMod.card]]
      nlinarith
    have aux := mode X (ZMod 3) c t eq (by simpa [loss] using l)
    choose s hs using fun x => (aux x).exists
    have r := (glue X (ZMod 3) c t s eq hs).1
    exact (non s).ne' ((zero c s).mpr r)
