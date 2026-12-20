import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin
set_option maxHeartbeats 1200000 in

theorem Conjectures.Goldbach.Hpz81vRepair : (by
  classical
  exact
    ∀ (u v k : ℕ),
    let R := fun x : Fin u → Fin v → ℤ => fun i => ∑ j, x i j
    let C := fun x : Fin u → Fin v → ℤ => fun j => ∑ i, x i j
    let L := fun x : Fin u → Fin v → ℤ => ∑ i, |R x i|
    let D := fun x : Fin u → Fin v → ℤ => L x + ∑ j, |C x j|
    let M := fun x : Fin u → Fin v → ℤ => ∑ i, ∑ j, |x i j|
    let ok := fun x y : Fin u → Fin v → ℤ => R x = R y ∧ C x = C y ∧
      ∀ i j, min 0 (x i j) ≤ y i j ∧ y i j ≤ max 0 (x i j)
    ∀ x : Fin u → Fin v → ℤ, (∀ i j, |x i j| ≤ (k : ℤ)) →
    ∃ y, ok x y ∧ (M y)^2 + (v : ℤ) * (∑ j, (C x j)^2) ≤
      2 * (v : ℤ) * (k : ℤ) * ((u : ℤ) * D x - L x)) := by
  classical
  have cuts :
    ∀ (u v k : ℕ),
    let R := fun x : Fin u → Fin v → ℤ => fun i => ∑ j, x i j
    let C := fun x : Fin u → Fin v → ℤ => fun j => ∑ i, x i j
    let L := fun x : Fin u → Fin v → ℤ => ∑ i, |R x i|
    let D := fun x : Fin u → Fin v → ℤ => L x + ∑ j, |C x j|
    ∀ x : Fin u → Fin v → ℤ, (∀ i j, |x i j| ≤ (k : ℤ)) →
    (∃ (a : Fin u → ℕ) (b : Fin v → ℕ), ∀ i j,
      (0 < x i j → a i < b j) ∧ (x i j < 0 → b j < a i)) →
    (∑ j, ((∑ i, max (x i j) 0)^2 + (∑ i, max (-x i j) 0)^2)) ≤
      (k : ℤ) * ((u : ℤ) * D x - L x) := by
    intro u v k R C L D x hx ex
    obtain ⟨a,b,h⟩ := ex
    let s := fun y z : ℕ => if y < z then (-1:ℤ) else if z < y then 1 else 0
    let t := fun y => ∑ i, s y (a i)
    have anti (y z) : s y z + s z y = 0 := by unfold s;split_ifs <;> omega
    have mono (y z w) (h : y < z) : s y w ≤ s z w := by unfold s;split_ifs <;> omega
    have ub (y) : |t y| ≤ (u:ℤ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have h (i) : |s y (a i)| ≤ 1 := by unfold s;split_ifs <;> decide
      simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
    have row (i) : |t (a i)| + 1 ≤ (u:ℤ) := by
      have h (l) : |s (a i) (a l)| + (if l=i then (1:ℤ) else 0) ≤ 1 := by
        by_cases e : l=i
        · subst l;simp [s]
        rw [ite_eq_right e,add_zero]
        unfold s
        split_ifs <;> decide
      have m := Finset.sum_le_sum (s := Finset.univ) fun l _ => h l
      simp [Finset.sum_add_distrib] at m
      exact le_trans (add_le_add_left (Finset.abs_sum_le_sum_abs _ _) _) m
    let A := fun i l j => s (b j) (a l) - s (a i) (a l)
    let P := fun i j => max (x i j) 0
    let N := fun i j => max (-x i j) 0
    let W := fun i l j => P i j * P l j + N i j * N l j
    have pair (i l j) : 2*W i l j ≤ k*(x i j * A i l j + x l j * A l i j) := by
      have aux (i l) : W i l j * (if x i j < 0 then -A i l j else A i l j) ≤
          k * (x i j * A i l j) := by
        have e := abs_le.mp (hx l j)
        unfold W P N
        rcases lt_trichotomy (x i j) 0 with z|z|z
        · have w : A i l j ≤ 0 := sub_nonpos.mpr (mono _ _ _ ((h i j).2 z))
          rw [ite_eq_left z,max_eq_right z.le,max_eq_left (neg_nonneg.mpr z.le),zero_mul,zero_add]
          have r : max (-x l j) 0 ≤ (k:ℤ) := by omega
          linarith only [mul_le_mul_of_nonneg_left r (mul_nonneg (neg_nonneg.mpr z.le) (neg_nonneg.mpr w))]
        · simp [z]
        have w : 0 ≤ A i l j := sub_nonneg.mpr (mono _ _ _ ((h i j).1 z))
        rw [ite_eq_right (not_lt.mpr z.le),max_eq_left z.le,max_eq_right (neg_nonpos.mpr z.le),zero_mul,add_zero]
        have r : max (x l j) 0 ≤ (k:ℤ) := by omega
        linarith only [mul_le_mul_of_nonneg_left r (mul_nonneg z.le w)]
      have e : W i l j = W l i j := by unfold W;ring
      have z := aux l i
      rw [← e] at z
      have eq : W i l j * ((if x i j < 0 then -A i l j else A i l j) +
          (if x l j < 0 then -A l i j else A l i j)) = 2*W i l j := by
        by_cases w : W i l j = 0
        · simp [w]
        have same : (x i j < 0 ∧ x l j < 0) ∨ (0 < x i j ∧ 0 < x l j) := by
          unfold W P N at w
          by_contra! u
          have p : max (x i j) 0 = 0 ∨ max (x l j) 0 = 0 := by omega
          have n : max (-x i j) 0 = 0 ∨ max (-x l j) 0 = 0 := by omega
          rcases p with p|p <;> rcases n with n|n <;> simp [p,n] at w
        rw [mul_comm (2:ℤ)]
        congr 1
        unfold A
        have r := anti (a i) (a l)
        rcases same with ⟨p,q⟩|⟨p,q⟩
        · have u := (h i j).2 p
          have v := (h l j).2 q
          rw [ite_eq_left p,ite_eq_left q,show s (b j) (a l) = -1 by simp [s,v],
            show s (b j) (a i) = -1 by simp [s,u]]
          omega
        have u := (h i j).1 p
        have v := (h l j).1 q
        rw [ite_eq_right (not_lt.mpr p.le),ite_eq_right (not_lt.mpr q.le),
          show s (b j) (a l) = 1 by simp [s,v,not_lt.mpr v.le],
          show s (b j) (a i) = 1 by simp [s,u,not_lt.mpr u.le]]
        omega
      linarith only [aux i l,z,eq]
    have col (j) : (∑ i,P i j)^2 + (∑ i,N i j)^2 ≤
        k*(C x j*t (b j) - ∑ i,x i j * t (a i)) := by
      have e := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
        Finset.sum_le_sum (s := Finset.univ) fun l _ => pair i l j
      simp only [← Finset.mul_sum,Finset.sum_add_distrib] at e
      rw [Finset.sum_comm (f := fun i l => x l j*A l i j)] at e
      have w : (∑ i,∑ l,W i l j) = (∑ i,P i j)^2 + (∑ i,N i j)^2 := by
        simp only [sq,Finset.sum_mul_sum,W,Finset.sum_add_distrib]
      have r : (∑ i,x i j*(∑ l,A i l j)) = C x j*t (b j) - ∑ i,x i j*t (a i) := by
        simp only [C,t,A,Finset.sum_sub_distrib,mul_sub,Finset.sum_mul]
      rw [w] at e
      simp only [← Finset.mul_sum,r] at e
      linarith
    have l := Finset.sum_le_sum (s := Finset.univ) fun j _ => col j
    rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_comm (f := fun j i => x i j*t (a i))] at l
    simp_rw [← Finset.sum_mul] at l
    refine l.trans (mul_le_mul_of_nonneg_left ?_ (by omega))
    have c (j) : C x j * t (b j) ≤ u*|C x j| := by
      have p := abs_le.mp (ub (b j))
      rcases le_total 0 (C x j) with z|z
      · rw [abs_of_nonneg z,mul_comm];exact mul_le_mul_of_nonneg_right p.2 z
      rw [abs_of_nonpos z]
      linarith only [mul_le_mul_of_nonpos_right p.1 z]
    have r (i) : -(R x i * t (a i)) ≤ (u:ℤ)*|R x i| - |R x i| := by
      have h := row i
      have p := abs_le.mp (show |t (a i)| ≤ (u:ℤ)-1 by omega)
      rcases le_total 0 (R x i) with z|z
      · rw [abs_of_nonneg z];linarith only [mul_le_mul_of_nonneg_right p.1 z]
      rw [abs_of_nonpos z]
      linarith only [mul_le_mul_of_nonpos_right p.2 z]
    have e := Finset.sum_le_sum (s := Finset.univ) fun i _ => r i
    have w := Finset.sum_le_sum (s := Finset.univ) fun j _ => c j
    rw [Finset.sum_neg_distrib,Finset.sum_sub_distrib,← Finset.mul_sum] at e
    rw [← Finset.mul_sum] at w
    change _ - (∑ i,R x i*t (a i)) ≤ _
    unfold D L
    linarith only [e,w]
  intro u v k R C L D M ok x hx
  have ex : ∃ n : ℕ, ∃ y, ok x y ∧ M y = n := by
    have p : 0 ≤ M x := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    exact ⟨(M x).toNat,x,⟨rfl,rfl,fun i j => ⟨min_le_right _ _,le_max_right _ _⟩⟩,
      (Int.toNat_of_nonneg p).symm⟩
  obtain ⟨y,hy,ey⟩ := Nat.find_spec ex
  have rel (T : Finset (Fin u)) (t : T.Nonempty) :
      ∃ i ∈ T, ∀ l ∈ T, ∀ j, 0 < y i j → 0 ≤ y l j := by
    by_contra! bad
    obtain ⟨p,hp⟩ := t
    obtain ⟨_,_,w,_,_⟩ := bad p hp
    let : Nonempty (Fin u) := ⟨p⟩
    let : Nonempty (Fin v) := ⟨w⟩
    choose! f g hh using (show ∀ i ∈ T, ∃ l j, l ∈ T ∧ 0 < y i j ∧ y l j < 0 by
      intro i hi
      obtain ⟨l,a,j,b,c⟩ := bad i hi
      exact ⟨l,j,a,b,c⟩)
    let U := T.powerset.filter fun S => S.Nonempty ∧ S.image f ⊆ S
    have e : T ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),⟨p,hp⟩,
      Finset.image_subset_iff.mpr fun i hi => (hh i hi).1⟩
    obtain ⟨S,hS,minS⟩ := Finset.exists_min_image U Finset.card ⟨T,e⟩
    obtain ⟨a,b,c⟩ := Finset.mem_filter.mp hS
    have sub := Finset.mem_powerset.mp a
    have si : S.image f ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (c.trans sub),
      b.image _,Finset.image_subset_image c⟩
    have eq := Finset.eq_of_subset_of_card_le c (minS _ si)
    have inj := Finset.injOn_of_card_image_eq (congrArg Finset.card eq)
    choose! r hr using (show ∀ i ∈ S, ∃ l ∈ S, f l=i by
      intro i hi
      apply Finset.mem_image.mp
      rwa [eq])
    let P := fun i j => if i ∈ S then (if g i=j then (1:ℤ) else 0) else 0
    let N := fun i j => if i ∈ S then (if g (r i)=j then (1:ℤ) else 0) else 0
    let z := fun i j => y i j - P i j + N i j
    have rsum (i) : (∑ j, P i j) = if i ∈ S then 1 else 0 := by
      by_cases l : i ∈ S <;> simp [P,l]
    have nsum (i) : (∑ j, N i j) = if i ∈ S then 1 else 0 := by
      by_cases l : i ∈ S <;> simp [N,l]
    have csum (j) : (∑ i,P i j) = ∑ i,N i j := by
      unfold P N
      simp only [← Finset.sum_filter (p := fun i => i ∈ S)]
      simp only [Finset.filter_mem_eq_inter,Finset.univ_inter]
      calc
        _ = ∑ i ∈ S, if g (r (f i))=j then (1:ℤ) else 0 := by
          apply Finset.sum_congr rfl
          intro i hi
          obtain ⟨l,m⟩ := hr (f i) (c (Finset.mem_image_of_mem f hi))
          rw [inj l hi m]
        _ = _ := by
          have m := Finset.sum_image (f := fun i => if g (r i)=j then (1:ℤ) else 0) inj
          rwa [eq,eq_comm] at m
    have pt (i j) : min 0 (x i j) ≤ z i j ∧ z i j ≤ max 0 (x i j) ∧
        |z i j| = |y i j|-P i j-N i j := by
      have u := hy.2.2 i j
      unfold z P N
      by_cases l : i ∈ S
      · have m := (hh i (sub l)).2.1
        obtain ⟨a,b⟩ := hr i l
        have d := (hh _ (sub a)).2.2
        rw [b] at d
        simp only [l,ite_true]
        split_ifs with s t
        · rw [s] at m
          rw [t] at d
          omega
        · rw [s] at m
          rw [abs_of_pos m,abs_of_nonneg (by omega : 0 ≤ y i j - 1 + 0)]
          omega
        · rename_i t
          rw [t] at d
          rw [abs_of_neg d,abs_of_nonpos (by omega : y i j - 0 + 1 ≤ 0)]
          omega
        simp [u]
      simp [l,u]
    have hz : ok x z := by
      refine ⟨hy.1.trans ?_,hy.2.1.trans ?_,fun i j => ⟨(pt i j).1,(pt i j).2.1⟩⟩
      · funext i
        simp [z,R,Finset.sum_add_distrib,Finset.sum_sub_distrib,rsum,nsum]
      funext j
      simp [z,C,Finset.sum_add_distrib,Finset.sum_sub_distrib,csum]
    have e : M z = M y - S.card - S.card := by
      simp only [M,fun i j => (pt i j).2.2,Finset.sum_sub_distrib,rsum,nsum]
      simp
    have pos : 0 ≤ M z := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have low := Nat.find_min' ex (m := (M z).toNat) ⟨z,hz,(Int.toNat_of_nonneg pos).symm⟩
    have l := Finset.card_pos.mpr b
    omega
  have rank (T : Finset (Fin u)) : ∃ a : Fin u → ℕ, (∀ i, a i ≤ T.card) ∧
      ∀ i ∈ T, ∀ l ∈ T, ∀ j, 0 < y i j → y l j < 0 → a i < a l := by
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      rcases T.eq_empty_or_nonempty with rfl|t
      · exact ⟨fun _ => 0,by simp⟩
      obtain ⟨p,hp,e⟩ := rel _ t
      obtain ⟨a,d,r⟩ := ih _ (Finset.erase_ssubset hp)
      have l := Finset.card_erase_add_one hp
      refine ⟨fun i => if i=p then T.card else a i,?_,?_⟩
      · intro i
        have := d i
        dsimp only
        split <;> omega
      intro i hi m hm j z w
      have n : i ≠ p := by rintro rfl;exact (not_lt.mpr (e m hm j z)) w
      dsimp only
      rw [ite_eq_right n]
      split
      · have := d i
        omega
      exact r _ (Finset.mem_erase.mpr ⟨n,hi⟩) _ (Finset.mem_erase.mpr ⟨by assumption,hm⟩) j z w
  obtain ⟨a,_,r⟩ := rank Finset.univ
  let S := fun j => Finset.univ.filter fun i => 0 < y i j
  let b := fun j => (S j).sup fun i => 2*a i+2
  have ord : ∃ (a : Fin u → ℕ) (b : Fin v → ℕ), ∀ i j,
      (0 < y i j → a i < b j) ∧ (y i j < 0 → b j < a i) := by
    refine ⟨fun i => 2*a i+2,fun j => b j+1,fun i j => ⟨?_,?_⟩⟩
    · intro z
      have q : 2*a i+2 ≤ b j := Finset.le_sup (f := fun i => 2*a i+2) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,z⟩)
      dsimp only;omega
    intro z
    change b j+1 < 2*a i+2
    by_cases h : (S j).Nonempty
    · obtain ⟨m,hm,e⟩ := Finset.exists_mem_eq_sup _ h (fun i => 2*a i+2)
      have := r m (Finset.mem_univ _) i (Finset.mem_univ _) j (Finset.mem_filter.mp hm).2 z
      unfold b
      rw [e]
      omega
    rw [show b j = 0 by simp [b,Finset.not_nonempty_iff_eq_empty.mp h]];omega
  have bd (i j) : |y i j| ≤ (k:ℤ) := by
    have a := hy.2.2 i j
    have b := abs_le.mp (hx i j)
    rw [abs_le]
    omega
  have e := cuts u v k y bd ord
  let P := fun j => ∑ i,max (y i j) 0
  let N := fun j => ∑ i,max (-y i j) 0
  change (∑ j,((P j)^2+(N j)^2)) ≤ (k:ℤ)*(u*D y-L y) at e
  have c (j) : C x j = P j-N j := by
    rw [hy.2.1]
    unfold C P N
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    omega
  have m : M y = ∑ j,(P j + N j) := by
    unfold M
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    unfold P N
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [abs_eq_max_neg]
    omega
  have w : (∑ j,(P j+N j)^2) + (∑ j,(C x j)^2) = 2*(∑ j,((P j)^2+(N j)^2)) := by
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [c];ring
  have l := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => P j+N j)
  rw [Finset.card_univ,Fintype.card_fin,← m] at l
  have d : D x = D y := by unfold D L; rw [hy.1,hy.2.1]
  have p : L x = L y := by unfold L; rw [hy.1]
  refine ⟨y,hy,?_⟩
  rw [d,p]
  linarith only [l,congrArg (fun t : ℤ => v*t) w,mul_le_mul_of_nonneg_left e (show (0:ℤ) ≤ v by omega)]
