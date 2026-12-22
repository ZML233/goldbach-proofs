import Conjectures.ChromaticTrees.FourBranchingReconstruction.PathSwap
import Conjectures.ChromaticTrees.FourBranchingReconstruction.PathCubic
import Conjectures.ChromaticTrees.FourBranchingReconstruction.Pool
import Conjectures.ChromaticTrees.FourBranchingReconstruction.Inverse

noncomputable section
namespace PathExchange
open SimpleGraph ForestSignature TwigTree FourBoughs FourHub Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B C D M O Z N : Multiset ℕ} {t r δ : ℕ}

private theorem shift_fringe (L : Multiset ℕ) {a b h : ℕ} (e : b+a=h) :
    u0^h * fringe a L = (u0^b-u0^h) / decay u0 L := by
  rw [← e,pow_add,fringe,← mul_assoc,mul_assoc _ _ ((_ ^ _)⁻¹),
    mul_inv_cancel₀ (pow_ne_zero _ u0_ne),mul_one,mul_div_assoc']
  ring

private theorem ratios (pt : 0 < t) (pr : 0 < r) (pd : 0 < δ)
    (a : good A) (b : good D) (c : good N)
    (fe : fringe (r+δ) A + fringe (t+(r+δ)) D =
      fringe (t+(r+δ)) A + fringe r N)
    (fi : u0^(r+δ) * fringe (r+δ) A + u0^(δ+(t+(r+δ))) * fringe (t+(r+δ)) D =
      u0^(t+(r+δ)) * fringe (t+(r+δ)) A + u0^(δ+r) * fringe r N) :
    D=N ∧ A+{t+δ}=D+{t} := by
  let s := r+δ
  let h := t+s
  have h₀ : 0 < h := by unfold h; omega
  have x : u0^(δ+h) = u0^s*u0^(t+δ) := by
    rw [← pow_add,show δ+h=s+(t+δ) by unfold h; omega]
  have y : u0^h = u0^s*u0^t := by rw [← pow_add,show h=s+t by unfold h; omega]
  change fringe s A + fringe h D = fringe h A + fringe r N at fe
  change u0^s*fringe s A + u0^(δ+h)*fringe h D =
    u0^h*fringe h A + u0^(δ+r)*fringe r N at fi
  rw [x,y,show δ+r=s by unfold s;omega] at fi
  have p : (1-u0^(t+δ))*fringe h D = (1-u0^t)*fringe h A := by
    apply mul_left_cancel₀ (pow_ne_zero s u0_ne)
    linear_combination u0^s*fe - fi
  have q : (1-u0^(t+δ)) / decay u0 D = (1-u0^t) / decay u0 A := by
    apply mul_left_cancel₀ (mul_ne_zero (inv_ne_zero (pow_ne_zero h u0_ne)) (delta_ne h₀))
    simp only [fringe,div_eq_mul_inv] at p ⊢
    linear_combination p
  have z : fringe r D = fringe r N := by
    have eq : fringe s A + fringe h D = fringe h A + fringe r D := by
      apply mul_left_cancel₀ (pow_ne_zero h u0_ne)
      rw [mul_add,mul_add,shift_fringe A (a:=s) (b:=t) rfl,
        shift_fringe A (a:=h) (b:=0) (zero_add _),
        shift_fringe D (a:=h) (b:=0) (zero_add _),
        shift_fringe D (a:=r) (b:=t+δ) (by unfold h s;omega),pow_zero]
      simp only [div_eq_mul_inv] at q ⊢
      linear_combination q
    exact add_left_cancel (eq.symm.trans fe)
  refine ⟨(fringe_eq pr pr b c z).2,decay_injective
    (a.join (by intro i hi; simp at hi;omega)) (b.join (by intro i hi;simp at hi;omega)) ?_⟩
  have u := (div_eq_div_iff (arms_nonzero b) (arms_nonzero a)).mp q
  simp only [decay_join,show ∀ j : ℕ, decay u0 {j}=1-u0^j by intro j;simp [decay]]
  linear_combination u

private theorem incidence
    (x : Same ⟨false,A,{t+δ},C,D,r+δ,r,t+(r+δ)⟩
      ⟨false,A,O,{t},N,t+(r+δ),r+δ,r⟩)
    (pd : 0 < δ) (ad : A.card=D.card) (an : A.card=N.card) (j : D.sum=N.sum) :
    A.card = 2 ∧ C.card = 1 := by
  have u := congrArg Multiset.card x.lengths.1
  have v := congrArg Multiset.sum x.lengths.1
  simp [arms] at u v
  have co : O.card=C.card := by omega
  obtain ⟨_,_,_,ha,_,⟨_,hc⟩,_⟩ := x.left
  change 2 ≤ A.card at ha
  change 1 ≤ C.card at hc
  have z := x.first_layer (n := 1)
    (by simp [Above,freeAll]; omega) (by simp [Above,freeAll]; omega)
  have eq := congrArg Multiset.sum (x.incidence z).2
  simp only [pool,pick,freeAll,Multiset.card_singleton,Bool.false_eq_true,ite_true,
    ite_false,← ad,← an,co] at eq
  split_ifs at eq <;> simp at eq <;> omega

private theorem swap_one (pd : 0 < δ) (e : A+{t+δ}=D+{t}) :
    ∃ L, A = t ::ₘ L ∧ D = (t+δ) ::ₘ L := by
  have u : t ∈ A + ({t+δ} : Multiset ℕ) := by rw [e]; simp
  have ne : t ≠ t+δ := by omega
  simp only [Multiset.mem_add,Multiset.mem_singleton,ne,or_false] at u
  obtain ⟨L,rfl⟩ := Multiset.exists_cons_of_mem u
  rw [Multiset.cons_add,add_comm D,Multiset.singleton_add] at e
  have v : L+{t+δ}=D := by simpa using e
  exact ⟨L,rfl,by rw [← v,add_comm,Multiset.singleton_add]⟩

private theorem finish (ht : G.IsTree) (hu : H.IsTree) (hs : ∀ μ, countS G μ = countS H μ)
    (t r δ : ℕ) (pt : 0 < t) (pr : 0 < r) (pd : 0 < δ)
    (a : PathForm G A B C D (r+δ) r (t+(r+δ)))
    (b : PathForm H M O Z N (t+(r+δ)) (r+δ) r)
    (ad : A.card=D.card) (mn : M.card=N.card) (am : A.card=M.card)
    (i : A.sum=M.sum) (j : D.sum=N.sum) (l : D.sum=A.sum+δ)
    (eq : A=M) (fe : fringe (r+δ) A + fringe (t+(r+δ)) D =
      fringe (t+(r+δ)) M + fringe r N)
    (fi : u0^(r+δ) * fringe (r+δ) A + u0^(δ+(t+(r+δ))) * fringe (t+(r+δ)) D =
      u0^(t+(r+δ)) * fringe (t+(r+δ)) M + u0^(δ+r) * fringe r N) : False := by
  obtain ⟨rfl,rfl⟩ := PathSwap.extract ht hu hs t r δ pt pr pd a b ad mn am i j l
  subst M
  obtain ⟨qa,_,_,qd⟩ := a.good
  obtain ⟨_,_,_,qn⟩ := b.good
  obtain ⟨rfl,w⟩ := ratios pt pr pd qa qd qn fe fi
  have p : Realizes G ⟨false,A,{t+δ},C,D,r+δ,r,t+(r+δ)⟩ := a
  have q : Realizes H ⟨false,A,O,{t},D,t+(r+δ),r+δ,r⟩ := b
  have x := same_of_csf ht hu p q hs
  obtain ⟨na,nc⟩ := incidence x pd ad ad rfl
  have uc : C+{t+δ} = O+{t} := by
    apply add_left_cancel (a := A)
    apply add_right_cancel (b := D)
    have h := x.lengths.1
    simp only [arms] at h
    calc
      _ = A + {t+δ} + C + D := by ac_rfl
      _ = A + O + {t} + D := h
      _ = _ := by ac_rfl
  obtain ⟨V,rfl,rfl⟩ := swap_one pd uc
  obtain ⟨W,rfl,rfl⟩ := swap_one pd w
  rw [Multiset.card_cons] at na nc
  have v : V=0 := Multiset.card_eq_zero.mp (by omega)
  obtain ⟨m,rfl⟩ := Multiset.card_eq_one.mp (show W.card = 1 by omega)
  subst V
  have pm := qa m (by simp)
  exact PathCubic.stop ht hu hs t m r δ pt pm pr pd a b


theorem stop (ht : G.IsTree) (hu : H.IsTree) (hs : ∀ μ, countS G μ = countS H μ)
    (t r δ : ℕ) (pt : 0 < t) (pr : 0 < r) (pd : 0 < δ)
    (a : PathForm G A B C D (r+δ) r (t+(r+δ)))
    (b : PathForm H M O Z N (t+(r+δ)) (r+δ) r)
    (ad : A.card=D.card) (mn : M.card=N.card) (am : A.card=M.card)
    (i : A.sum=M.sum) (j : D.sum=N.sum) (l : D.sum=A.sum+δ)
    (eq : A=M) (fe : fringe (r+δ) A + fringe (t+(r+δ)) D =
      fringe (t+(r+δ)) M + fringe r N) : False :=
  finish ht hu hs t r δ pt pr pd a b ad mn am i j l eq fe (reflected ad mn am i j l fe)

end PathExchange
end
