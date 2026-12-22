import Conjectures.ChromaticTrees.FourBranchingReconstruction.PathRun

noncomputable section
namespace Line
open FourHub FourBoughs TwigTree SimpleGraph ForestSignature
variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B U D M O Z N : Multiset ℕ} {g k h s t r : ℕ}
variable {a i j : ℕ}


theorem through_first (p : 0 < k) (q : good A) (v : good B) (g : ℕ) :
    First ((u0^g)⁻¹ * fringe k (A+B)) (-((g+k:ℕ):ℤ)) 1 := by
  have y := (First.unit (-(g:ℤ))).mul (fringe_first p (q.join v))
  simpa only [zpow_neg,zpow_natCast,one_mul,Nat.cast_add,neg_add] using y

theorem rush_first (x : Shape A B U D g k h)
    (m : i = min (D.card-1) (A.card-1+B.card)) :
    ∃ j : ℕ, (j=h ∨ j=g+k) ∧ ∃ z : ℚ, z ≠ 0 ∧ First (rush i A B D g k h) (-(j:ℤ)) z := by
  have aa := fringe_first x.ph x.vd
  have bb := through_first x.pk x.va x.vb g
  unfold rush
  rcases lt_trichotomy (D.card-1) (A.card-1+B.card) with p|p|p
  · rw [ite_eq_left (by omega),ite_eq_right (by omega),add_zero]
    exact ⟨_,Or.inl rfl,_,one_ne_zero,aa⟩
  · rw [ite_eq_left (by omega),ite_eq_left (by omega)]
    rcases lt_trichotomy h (g+k) with w|w|w
    · rw [add_comm (fringe h D)]
      exact ⟨_,Or.inr rfl,_,one_ne_zero,bb.sum_left aa (by omega)⟩
    · subst h
      exact ⟨_,Or.inl rfl,1+1,by norm_num,aa.add bb⟩
    exact ⟨_,Or.inl rfl,_,one_ne_zero,aa.sum_left bb (by omega)⟩
  rw [ite_eq_right (by omega),ite_eq_left (by omega),zero_add]
  exact ⟨_,Or.inr rfl,_,one_ne_zero,bb⟩

lemma after_g (x : Match A B U D g k h M O Z N g t r) :
    k=t ∧ h=r ∨ k=r ∧ h=t := by
  have v : k ::ₘ ({h}:Multiset ℕ) = t ::ₘ {r} := by
    have q := x.lengths.2
    simp only [gaps,Multiset.insert_eq_cons,Multiset.cons_inj_right] at q
    exact q
  have a : k=t ∨ k=r := by
    have i : k ∈ t ::ₘ ({r}:Multiset ℕ) := by rw [← v]; simp
    simpa using i
  have w := congrArg Multiset.sum v
  simp only [Multiset.sum_cons,Multiset.sum_singleton] at w
  omega

theorem locate (x : Match A B U D g k h A O Z N g t r)
    (m : i = min (D.card-1) (A.card-1+B.card))
    (u : i = min (N.card-1) (A.card-1+O.card)) :
    k=t ∧ h=r ∧ rush i A B D g k h = rush i A O N g t r := by
  have e := beyond (a:=i) x (by omega) (by omega) (by omega) (by omega)
  obtain ⟨j,z,c,vc,w⟩ := rush_first (shape x.left) m
  obtain ⟨j',z',c',vc',w'⟩ := rush_first (shape x.right) u
  rw [e] at w
  have q := (w.eq_of_ne w' vc vc').1
  have d := after_g x
  have y := (shape x.left).pg
  exact ⟨by omega,by omega,e⟩

end Line
