import Mathlib
import Conjectures.AbelianCayleyHamilton.FourRegularComplete
namespace CrossCase

namespace LiftSix
open AddSubgroup HamDecomp SimpleGraph Equiv Finset

variable {A : Type} [AddCommGroup A] [Fintype A] {a b c : A}

def Separated (x y : A) : Prop := x ≠ y ∧ x ≠ -y

omit [Fintype A] in
lemma Separated.flip (h : Separated a b) : Separated b a :=
  ⟨h.1.symm,fun e => h.2 (neg_eq_iff_eq_neg.mp e.symm)⟩

structure Gen (a b c : A) : Prop where
  a0 : a ≠ 0
  b0 : b ≠ 0
  c0 : c ≠ 0
  bc : Separated b c
  top : zmultiples a ⊔ (zmultiples b ⊔ zmultiples c) = ⊤
omit [Fintype A] in
lemma right_cycle (ht : zmultiples a = ⊤) :
    (Equiv.addRight a).IsCycleOn Set.univ := by
  apply all_cycle _ 0
  intro y
  have hy : y ∈ AddSubgroup.closure ({a} : Set A) := by
    rw [← zmultiples_eq_closure,ht]
    trivial
  simpa only [zero_add] using
    (additive_cycle (Equiv.addRight a) a (fun x => (Equiv.Perm.SameCycle.refl _ x).apply_right) hy 0)

end LiftSix
namespace LiftSix
open AddSubgroup HamDecomp SimpleGraph Equiv Finset

variable {A : Type} [AddCommGroup A] {a b c : A}

lemma shift_eq (x y a : A) : -x+y=a ↔ y=x+a := by
  rw [← sub_eq_neg_add,sub_eq_iff_eq_add,add_comm a]

lemma insert_adj (ha : a ≠ 0) (S : Set A) (x y : A) :
    (addCayley (insert a (insert (-a) S))).Adj x y ↔
    y=x+a ∨ x=y+a ∨ (addCayley S).Adj x y := by
  simp only [addCayley_adj,Set.mem_insert_iff,shift_eq]
  have h (q : A) : q ≠ q+a := by simp [ha]
  grind

lemma pair_adj (hb : b ≠ 0) (hc : c ≠ 0) (x y : A) :
    (addCayley ({b,-b,c,-c} : Set A)).Adj x y ↔
    y=x+b ∨ x=y+b ∨ y=x+c ∨ x=y+c := by
  rw [insert_adj hb]
  simp only [addCayley_adj,Set.mem_insert_iff,Set.mem_singleton_iff,shift_eq]
  have h (q : A) : q ≠ q+c := by simp [hc]
  grind

lemma avoid_shift (hs : Separated a b) (x : A) : x+a ≠ x+b ∧ x ≠ x+a+b := by
  simp only [ne_eq,add_right_inj,add_assoc]
  exact ⟨hs.1,fun e => hs.2 (add_eq_zero_iff_eq_neg.mp (add_left_cancel
    (show x+(a+b)=x+0 by rw [add_zero,e.symm])))⟩

lemma adjacent_cover {V : Type} {G : SimpleGraph V} {k : ℕ} (P : Fin k → Perm V)
    (adj : ∀ i x, G.Adj x (P i x))
    (cov : ∀ e ∈ G.edgeSet, ∃ i x, e = s(x,P i x)) (x y : V) :
    G.Adj x y ↔ ∃ i, y=P i x ∨ x=P i y := by
  constructor
  · intro h
    obtain ⟨i,z,hz⟩ := cov s(x,y) ((mem_edgeSet G).mpr h)
    rcases Sym2.eq_iff.mp hz with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨i,Or.inl rfl⟩
    · exact ⟨i,Or.inr rfl⟩
  · rintro ⟨i,rfl|rfl⟩
    · exact adj _ _
    · exact (adj _ _).symm

structure Cover {A Q : Type} [AddCommGroup A] (a : A) (π : A → Q)
    (P : Perm A) (p : Perm Q) : Prop where
  cyc : p.IsCycleOn Set.univ
  proj : ∀ x, π (P x) = p (π x)
  step : ∀ x, P (x + a) = P x + a

end LiftSix

namespace LiftSix
open AddSubgroup HamDecomp SimpleGraph Equiv
open scoped IsMulCommutative

variable {A Q : Type} [AddCommGroup A] [Fintype A] [Fintype Q]
  {a : A} {φ : A → Q} {C : Perm A} {q : Perm Q}

omit [Fintype A] [Fintype Q] in
lemma Cover.project (h : Cover a φ C q) (x : A) (k : ℕ) :
    φ ((C^k) x) = (q^k) (φ x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Perm.mul_apply,h.proj,ih,pow_succ',Perm.mul_apply]

omit [Fintype A] in
lemma Cover.fresh (h : Cover a φ C q) (hq : 4 ≤ Fintype.card Q) (x : A) :
    φ (C x) ≠ φ x ∧ C (C x) ≠ x := by
  have cy : q.IsCycleOn (↑(Finset.univ : Finset Q) : Set Q) := by simpa using h.cyc
  have hs (k : ℕ) (h1 : 0 < k) (h2 : k ≤ 2) : φ ((C^k) x) ≠ φ x := by
    rw [h.project]
    intro e
    apply h1.ne'
    exact cy.injOn_pow_apply (Finset.mem_univ (φ x))
      (show k < (Finset.univ : Finset Q).card by rw [Finset.card_univ]; omega)
      (show 0 < (Finset.univ : Finset Q).card by rw [Finset.card_univ]; omega) e
  constructor
  · simpa using hs 1 (by decide) (by decide)
  · intro e
    exact hs 2 (by decide) le_rfl (by rw [pow_two,Perm.mul_apply,e])

lemma Cover.model (h : Cover a φ C q)
    (hf : ∀ x y, φ x = φ y ↔ y-x ∈ zmultiples a) :
    ∃ (H : Type) (_ : AddCommGroup H) (_ : Fintype H) (e : H ≃ A) (u v : H),
      HamTorus.Spans u v ∧ (∀ x, e (x+u) = e x+a) ∧ (∀ x, e (x+v) = C (e x)) := by
  classical
  let D := Equiv.addRight a
  let H := Subgroup.closure ({D,C} : Set (Perm A))
  have comm : Commute C D := Equiv.ext h.step
  let _ : IsMulCommutative H := by
    apply Subgroup.isMulCommutative_closure
    rintro x (rfl|rfl) y (rfl|rfl) hn
    · exact (hn rfl).elim
    · exact comm.symm
    · exact comm
    · exact (hn rfl).elim
  let u : H := ⟨D,Subgroup.subset_closure (by simp)⟩
  let v : H := ⟨C,Subgroup.subset_closure (by simp)⟩
  let eval (z : H) : A := z.val 0
  have onto : Function.Surjective eval := by
    intro x
    have cy : q.IsCycleOn (↑(Finset.univ : Finset Q) : Set Q) := by simpa using h.cyc
    obtain ⟨i,_,eq⟩ := cy.exists_pow_eq (Finset.mem_univ (φ 0)) (Finset.mem_univ (φ x))
    have m := (hf _ _).mp ((h.project 0 i).trans eq)
    rw [zmultiples_eq_closure] at m
    have t := additive_cycle D a (fun z => (Perm.SameCycle.refl D z).apply_right) m ((C^i) 0)
    rw [add_sub_cancel] at t
    obtain ⟨j,hj⟩ := t
    exact ⟨u^j*v^i,hj⟩
  have inj : Function.Injective eval := by
    intro r s he
    apply Subtype.ext
    ext x
    obtain ⟨z,rfl⟩ := onto x
    change eval (r*z) = eval (s*z)
    rw [mul_comm r,mul_comm s]
    exact congrArg z.val he
  have span (z : H) : ∃ i j : ℤ, z = u^i*v^j := by
    rcases z with ⟨z,hz⟩
    induction hz using Subgroup.closure_induction with
    | mem z hz =>
      rcases hz with rfl|rfl
      · exact ⟨1,0,by rw [zpow_one,zpow_zero,mul_one]⟩
      · exact ⟨0,1,by rw [zpow_zero,zpow_one,one_mul]⟩
    | one => exact ⟨0,0,by rw [zpow_zero,zpow_zero,mul_one]; rfl⟩
    | mul x y hx hy ih jh =>
      obtain ⟨i,j,e⟩ := ih
      obtain ⟨k,l,f⟩ := jh
      refine ⟨i+k,j+l,?_⟩
      change (⟨x,hx⟩ : H) * ⟨y,hy⟩ = _
      rw [e,f,zpow_add,zpow_add,mul_mul_mul_comm]
    | inv x hx ih =>
      obtain ⟨i,j,e⟩ := ih
      refine ⟨-i,-j,?_⟩
      change (⟨x,hx⟩ : H)⁻¹ = _
      rw [e,mul_inv,zpow_neg,zpow_neg]
  let _ : Fintype H := Fintype.ofFinite _
  exact ⟨Additive H,inferInstance,inferInstance,Equiv.ofBijective (fun x : Additive H => eval x.toMul) ⟨inj,onto⟩,
    Additive.ofMul u,Additive.ofMul v,
    fun x => span x.toMul,fun x => congrArg eval (mul_comm x.toMul u),
    fun x => congrArg eval (mul_comm x.toMul v)⟩

omit [Fintype A] in
lemma transport {H : Type} [Fintype H] {k : ℕ} {F : SimpleGraph H} {G : SimpleGraph A}
    (e : H ≃ A) (adj : ∀ x y, F.Adj x y ↔ G.Adj (e x) (e y))
    (h : PermDecomp F k) : PermDecomp G k := by
  obtain ⟨U,cy,ad,ds,cv⟩ := h
  let W := fun i => e.permCongrHom (U i)
  have app (R : Perm H) (x : H) : e.permCongrHom R (e x) = e (R x) := by
    change e.permCongr R (e x) = _
    rw [permCongr_apply,symm_apply_apply]
  have mv (i) (x : H) : W i (e x) = e (U i x) := app _ _
  refine ⟨W,?_,?_,?_,?_⟩
  · intro i
    have c : (U i).IsCycleOn (↑(Finset.univ : Finset H) : Set H) := by simpa using cy i
    let z := e.symm 0
    apply all_cycle _ (e z)
    intro y
    obtain ⟨w,rfl⟩ := e.surjective y
    obtain ⟨j,_,hj⟩ := c.exists_pow_eq (Finset.mem_univ z) (Finset.mem_univ w)
    refine ⟨(j:ℤ),?_⟩
    rw [zpow_natCast,show W i = e.permCongrHom (U i) from rfl,←map_pow,app,hj]
  · intro i x
    obtain ⟨z,rfl⟩ := e.surjective x
    rw [mv]
    exact (adj _ _).mp (ad _ _)
  · intro i j hij x
    obtain ⟨z,rfl⟩ := e.surjective x
    rw [mv,mv,show W i = e.permCongrHom (U i) from rfl,←map_inv,app]
    exact ⟨e.injective.ne (ds i j hij z).1,e.injective.ne (ds i j hij z).2⟩
  · intro f
    induction f using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨s,rfl⟩ := e.surjective x
      obtain ⟨t,rfl⟩ := e.surjective y
      rw [mem_edgeSet,←adj,adjacent_cover U ad cv]
      rintro ⟨i,rfl|rfl⟩
      · exact ⟨i,e s,by rw [mv]⟩
      · exact ⟨i,e t,by rw [mv,Sym2.eq_swap]⟩

def square (a : A) (C : Perm A) : SimpleGraph A :=
  fromRel fun x y => y = x+a ∨ y = C x

omit [Fintype A] in
lemma Cover.square_adj (h : Cover a φ C q) (hq : 4 ≤ Fintype.card Q)
    (ha : 3 ≤ addOrderOf a) (x y : A) :
    (square a C).Adj x y ↔ y=x+a ∨ x=y+a ∨ y=C x ∨ x=C y := by
  have h1 : x ≠ x+a := by simp [(HamTorus.nondegenerate ha).1]
  have h2 : C x ≠ x := fun e => (h.fresh hq x).1 (by rw [e])
  rw [square,fromRel_adj]
  grind

lemma Cover.four (h : Cover a φ C q) (hq : 4 ≤ Fintype.card Q)
    (ha : 3 ≤ addOrderOf a) (hf : ∀ x y, φ x = φ y ↔ y-x ∈ zmultiples a) :
    PermDecomp (square a C) 2 := by
  obtain ⟨H,g,t,e,u,v,span,du,dv⟩ := h.model hf
  have same (x) : φ (x+a) = φ x := by rw [eq_comm,hf,add_sub_cancel_left]; exact mem_zmultiples _
  have eu (x) : φ (e (x+u)) = φ (e x) := by rw [du,same]
  have ev (x) : φ (e (x+v)) ≠ φ (e x) := by rw [dv]; exact (h.fresh hq _).1
  have u2 : -u ≠ u := by
    intro he
    have z := neg_eq_iff_add_eq_zero.mp he
    have s := du u
    rw [z] at s
    have e0 : e u = e 0+a := by simpa using du 0
    rw [e0,add_assoc] at s
    exact (HamTorus.nondegenerate ha).2 (eq_neg_iff_add_eq_zero.mpr (by simpa using s.symm))
  have v2 : -v ≠ v := by
    intro he
    apply (h.fresh hq (e 0)).2
    rw [←dv,←dv,add_assoc,neg_eq_iff_add_eq_zero.mp he,add_zero]
  have d : u ≠ v := fun he => ev 0 (by rw [←he,eu])
  have d' : u ≠ -v := by
    intro he
    exact ev u (by rw [eq_neg_iff_add_eq_zero.mp he,←eu 0,zero_add])
  have hu := HamFour.order_ge_three u2
  have hv := HamFour.order_ge_three v2
  apply transport e _ (HamTorus.solveFour span hu hv d d')
  intro x y
  rw [pair_adj (HamTorus.nondegenerate hu).1 (HamTorus.nondegenerate hv).1,h.square_adj hq ha,
    ←du,←du,←dv,←dv]
  simp only [e.injective.eq_iff]

omit [Fintype A] [AddCommGroup A] in
lemma singleton (b : Perm A) (G R : SimpleGraph A) (hc : b.IsCycleOn Set.univ)
    (eq : ∀ x y, G.Adj x y ↔ y=b x ∨ x=b y ∨ R.Adj x y)
    (free : ∀ x, ¬R.Adj x (b x)) (rhs : PermDecomp R 2) : PermDecomp G 3 := by
  obtain ⟨P,hcy,had,hd,hcov⟩ := rhs
  have nf (i) (x) : P i x ≠ b x := fun e => free x (e ▸ had i x)
  have nb (i) (x) : x ≠ b (P i x) := by
    intro e
    apply free (P i x)
    rw [← e]
    exact (had i x).symm
  let T : Fin 3 → Perm A := Fin.cases b P
  refine ⟨T,?_,?_,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact hc
    | succ j => exact hcy j
  · intro i x
    rw [eq]
    cases i using Fin.cases with
    | zero => exact Or.inl rfl
    | succ j => exact Or.inr (Or.inr (had j x))
  · intro i j hij x
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (hij rfl).elim
      | succ j =>
        refine ⟨nf j x,fun e => nb j x ?_⟩
        change x = T 0 (T j.succ x)
        rw [e]; simp
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        refine ⟨(nf i x).symm,fun e => nb i ((P i)⁻¹ x) ?_⟩
        simp
        exact e.symm
      | succ j => exact hd i j (fun e => hij (congrArg Fin.succ e)) x
  · intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [mem_edgeSet,eq,adjacent_cover P had hcov]
      rintro (rfl|rfl|⟨i,rfl|rfl⟩)
      · exact ⟨0,x,rfl⟩
      · exact ⟨0,y,Sym2.eq_swap⟩
      · exact ⟨i.succ,x,rfl⟩
      · exact ⟨i.succ,y,Sym2.eq_swap⟩

variable {B : Perm A} {p : Perm Q} {G : SimpleGraph A}

structure Frame (a : A) (B C : Perm A) (G : SimpleGraph A) : Prop where
  sep : ∀ x, B x ≠ C x ∧ B x ≠ C⁻¹ x
  adj : ∀ x y, G.Adj x y ↔ y=x+a ∨ x=y+a ∨ y=B x ∨ x=B y ∨ y=C x ∨ x=C y

omit [Fintype A] in
lemma Frame.swap (w : Frame a B C G) : Frame a C B G := by
  refine ⟨fun x => ⟨(w.sep x).1.symm,?_⟩,fun x y => (w.adj x y).trans (by tauto)⟩
  intro e
  have et : B (C x) = x := by rw [e]; simp
  exact (w.sep (C x)).2 (by rw [et]; simp)

lemma Frame.one (w : Frame a B C G) (h : Cover a φ C q) (g : Cover a φ B p)
    (hq : 4 ≤ Fintype.card Q) (ha : 3 ≤ addOrderOf a)
    (hf : ∀ x y, φ x = φ y ↔ y-x ∈ zmultiples a)
    (cy : B.IsCycleOn Set.univ) : PermDecomp G 3 := by
  apply singleton B G (square a C) cy _ _ (h.four hq ha hf)
  · intro x y
    rw [w.adj,h.square_adj hq ha]
    tauto
  · intro x hy
    have keep (u) : φ (u+a) = φ u := by rw [eq_comm,hf,add_sub_cancel_left]; exact mem_zmultiples _
    rcases (h.square_adj hq ha _ _).mp hy with k|k|k|k
    · exact (g.fresh hq x).1 (by rw [k,keep])
    · exact (g.fresh hq x).1 ((keep _).symm.trans (congrArg φ k.symm))
    · exact (w.sep x).1 k
    · exact (w.sep x).2 (C.eq_symm_apply.mpr k.symm)
end LiftSix
section


namespace GridAux
variable {ℓ : ℕ} [NeZero ℓ]

abbrev Vec (ℓ : ℕ) := Fin ℓ → ℤ

def Uniform (v : Vec ℓ) (a : ℤ) := ∀ j, v j = a

structure Cap (j : Fin ℓ) (u v : Vec ℓ) : Prop where
  left : u j = u (j+1)
  right : v j = v (j+1)
  straight : ∀ i, i ≠ j → i ≠ j+1 → u i = v i

lemma Cap.rev {j : Fin ℓ} {u v : Vec ℓ} (h : Cap j u v) : Cap j v u where
  left := h.right
  right := h.left
  straight i h₁ h₂ := (h.straight i h₁ h₂).symm

lemma Cap.turn {i j : Fin ℓ} {u v x y : Vec ℓ}
    (h : Cap i u v) (a : Cap j v x) (b : Cap i x y)
    {s t r : Fin ℓ} (hst : s ≠ t) (hsr : s ≠ r) (htr : t ≠ r)
    (g : ∀ k, (k=i ∨ k=i+1) ↔ k=s ∨ k=t)
    (d : ∀ k, (k=j ∨ k=j+1) ↔ k=t ∨ k=r) :
    Cap i u y ∧ ∀ c, Uniform u c → Uniform y c → Uniform v c ∧ Uniform x c := by
  have es : v s = x s :=
    a.straight _ (by have := d s; grind) (by have := d s; grind)
  have er : u r = v r :=
    h.straight _ (by have := g r; grind) (by have := g r; grind)
  have er' : x r = y r :=
    b.straight _ (by have := g r; grind) (by have := g r; grind)
  have vst : v s = v t := by
    rcases (g s).mpr (.inl rfl) with e|e <;> rcases (g t).mpr (.inr rfl) with f|f <;>
      rw [e,f] <;> first | exact h.right | exact h.right.symm
  have xst : x s = x t := by
    rcases (g s).mpr (.inl rfl) with e|e <;> rcases (g t).mpr (.inr rfl) with f|f <;>
      rw [e,f] <;> first | exact b.left | exact b.left.symm
  have vtr : v t = v r := by
    rcases (d t).mpr (.inl rfl) with e|e <;> rcases (d r).mpr (.inr rfl) with f|f <;>
      rw [e,f] <;> first | exact a.left | exact a.left.symm
  have xtr : x t = x r := by
    rcases (d t).mpr (.inl rfl) with e|e <;> rcases (d r).mpr (.inr rfl) with f|f <;>
      rw [e,f] <;> first | exact a.right | exact a.right.symm
  refine ⟨⟨h.left,b.right,?_⟩,?_⟩
  · intro k e f
    by_cases kr : k=r
    · rw [kr,er,←vtr,←vst,es,xst,xtr,er']
    have h₁ := g k
    have h₂ := d k
    rw [h.straight k e f,a.straight k (by grind) (by grind),b.straight k e f]
  · intro c hu hy
    constructor
    · intro k
      have eq := hu r
      by_cases k0 : k=s ∨ k=t
      · grind
      exact (h.straight k (by have := g k; grind) (by have := g k; grind)).symm.trans (hu k)
    · intro k
      have eq := hy r
      by_cases k0 : k=s ∨ k=t
      · grind
      exact (b.straight k (by have := g k; grind) (by have := g k; grind)).trans (hy k)

lemma three_ne (hl : 3 ≤ ℓ) (i : Fin ℓ) :
    i ≠ i+1 ∧ i+1 ≠ i+1+1 ∧ i ≠ i+1+1 := by
  have ne : (1 : Fin ℓ) ≠ 0 := by
    intro h
    have e := congrArg Fin.val h
    rw [Fin.val_one',Nat.mod_eq_of_lt (by omega),Fin.val_zero] at e
    omega
  have ne' : (1 : Fin ℓ)+1 ≠ 0 := by
    intro h
    have e := congrArg Fin.val h
    rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < ℓ by omega),Nat.mod_eq_of_lt (by omega),Fin.val_zero] at e
    omega
  refine ⟨by simpa using ne.symm, by simpa using ne.symm, ?_⟩
  rw [add_assoc]
  simpa using ne'

lemma Cap.slide {i j : Fin ℓ} {u v x y : Vec ℓ}
    (h : Cap i u v) (a : Cap j v x) (b : Cap i x y)
    (hl : 3 ≤ ℓ) (e : j=i+1 ∨ i=j+1) :
    Cap i u y ∧ ∀ c, Uniform u c → Uniform y c → Uniform v c ∧ Uniform x c := by
  rcases e with rfl|rfl
  · obtain ⟨x,y,z⟩ := three_ne hl i
    exact h.turn a b x z y (fun _ => Iff.rfl) (fun _ => Iff.rfl)
  · obtain ⟨x,y,z⟩ := three_ne hl j
    exact h.turn a b y.symm z.symm x.symm (fun _ => or_comm) (fun _ => or_comm)

lemma has_turn {n : ℕ} (hp : 0 < n) (s : ℕ → ℤ) (he : s n = s 0)
    (step : ∀ i, i < n → s (i+1)=s i+1 ∨ s i=s (i+1)+1) :
    ∃ i, i+2 ≤ n ∧ s i=s (i+2) := by
  by_contra! h
  have same (i : ℕ) (hi : i < n) : s (i+1) - s i = s 1 - s 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have hh : s i ≠ s (i+1+1) := h i (by omega)
      have a := step i (by omega)
      have b := step (i+1) hi
      have := ih (by omega)
      omega
  have lin (i : ℕ) (hi : i ≤ n) : s i = s 0 + i * (s 1 - s 0) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show s (i+1) = s 1 - s 0 + s i by linarith [same i hi],ih (by omega),Nat.cast_succ]
      ring
  have e := lin n le_rfl
  rcases (show s 1=s 0+1 ∨ s 0=s 1+1 from step 0 hp) with h|h
  · rw [show s 1 - s 0 = 1 by omega,mul_one] at e
    omega
  · rw [show s 1 - s 0 = -1 by omega,mul_neg_one] at e
    omega

end GridAux

end

section

namespace GridAux
open scoped Fin.CommRing

variable {ℓ : ℕ} [NeZero ℓ]

def shorten {α : Type} (i : ℕ) (s : ℕ → α) (k : ℕ) :=
  if k ≤ i then s k else s (k+2)

lemma short_le {α : Type} {i k : ℕ} (s : ℕ → α) (h : k ≤ i) :
    shorten i s k = s k := ite_eq_left h

lemma short_gt {α : Type} {i k : ℕ} (s : ℕ → α) (h : i < k) :
    shorten i s k = s (k+2) := ite_eq_right (not_le.mpr h)

lemma short_r {α : Type} {i k : ℕ} (s : ℕ → α) (eq : s i = s (i+2)) (h : i ≤ k) :
    shorten i s k = s (k+2) := by
  rcases h.eq_or_lt with rfl | lt
  · rw [short_le _ le_rfl,eq]
  exact short_gt _ lt

lemma trace_close (hl : 3 ≤ ℓ) (n : ℕ) (s : ℕ → ℤ) (v : ℕ → Vec ℓ)
    (he : s n = s 0) (step : ∀ j, j < n → s (j+1)=s j+1 ∨ s j=s (j+1)+1)
    (a : ∀ j, j ≤ n → Cap (s j : Fin ℓ) (v j) (v (j+1))) :
    Cap (s 0 : Fin ℓ) (v 0) (v (n+1)) ∧
    ∀ c, Uniform (v 0) c → Uniform (v (n+1)) c → ∀ i, i ≤ n+1 → Uniform (v i) c := by
  induction n using Nat.strong_induction_on generalizing s v with
  | ind n ih =>
    by_cases z : n = 0
    · subst n
      refine ⟨a _ le_rfl,fun c h₁ h₂ i hi => ?_⟩
      rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> assumption
    obtain ⟨i,hi,turn⟩ := has_turn (Nat.pos_of_ne_zero z) s he step
    have middle : Cap (s i : Fin ℓ) (v (i+2)) (v (i+3)) := by
      rw [turn]
      exact a (i+2) hi
    have near : (s (i+1) : Fin ℓ) = (s i : Fin ℓ)+1 ∨ (s i : Fin ℓ) = (s (i+1) : Fin ℓ)+1 := by
      rcases step i (by omega) with eq|eq
      · exact .inl (by rw [eq,Int.cast_add,Int.cast_one])
      · exact .inr (by rw [eq,Int.cast_add,Int.cast_one])
    obtain ⟨small,expand⟩ := (a i (by omega)).slide (a (i+1) (by omega)) middle hl near
    have h0 : shorten i s (n-2) = shorten i s 0 := by
      rw [short_r _ turn (by omega),short_le _ (Nat.zero_le _),Nat.sub_add_cancel (by omega),he]
    have st (j : ℕ) (hj : j<n-2) :
        shorten i s (j+1) = shorten i s j + 1 ∨ shorten i s j = shorten i s (j+1) + 1 := by
      by_cases hji : j < i
      · rw [short_le _ hji,short_le _ hji.le]
        exact step j (by omega)
      · rw [short_r _ turn (by omega),short_r _ turn (by omega)]
        exact step (j+2) (by omega)
    have path (j : ℕ) (hj : j≤n-2) :
        Cap ((shorten i s j : ℤ) : Fin ℓ) (shorten i v j) (shorten i v (j+1)) := by
      rcases lt_trichotomy j i with lt|eq|gt
      · rw [short_le _ lt.le,short_le _ lt.le,short_le _ lt]
        exact a j (by omega)
      · subst j
        rw [short_le _ le_rfl,short_le _ le_rfl,short_gt _ (by omega)]
        exact small
      · rw [short_gt _ gt,short_gt _ gt,short_gt _ (by omega)]
        exact a (j+2) (by omega)
    have res := ih (n-2) (by omega) (shorten i s) (shorten i v) h0 st path
    rw [short_le _ (Nat.zero_le _),short_le _ (Nat.zero_le _),
      short_gt _ (show i<n-2+1 by omega),show n-2+1+2=n+1 by omega] at res
    refine ⟨res.1,?_⟩
    intro c u w j hj
    have hu := res.2 c u w
    have hl (p : ℕ) (hp : p ≤ i) : Uniform (v p) c := by
      rw [←short_le v hp]
      exact hu p (by omega)
    have hr (p : ℕ) (hp : i<p) (ht : p≤n-2+1) : Uniform (v (p+2)) c := by
      rw [←short_gt v hp]
      exact hu p ht
    by_cases left : j ≤ i
    · exact hl j left
    have inner := expand c (hl _ le_rfl) (hr (i+1) (by omega) (by omega))
    rcases (show j=i+1 ∨ j=i+2 ∨ i+2<j by omega) with rfl|rfl|h
    · exact inner.1
    · exact inner.2
    · have hh := hr (j-2) (by omega) (by omega)
      rwa [Nat.sub_add_cancel (by omega)] at hh

end GridAux

end


section
namespace GridAux
open HamDecomp SimpleGraph

variable {V C : Type} {G : SimpleGraph V}

structure Paint (G : SimpleGraph V) (C : Type) where
  color : V → V → C
  symm : ∀ x y, color x y = color y x
  two : ∀ i x, ∃ a b : V, a ≠ b ∧ ∀ y, (G.Adj x y ∧ color x y = i) ↔ y = a ∨ y = b

def Paint.factor (F : Paint G C) (i : C) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ F.color x y = i
  symm := ⟨fun x y h => ⟨h.1.symm,(F.symm y x).trans h.2⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma int_connected [Nonempty V]
    (h : ∀ f : V → ℤ, (∀ x y, G.Adj x y → f x = f y) → ∀ x y, f x = f y) :
    G.Connected := by
  classical
  apply (connected_iff _).mpr
  refine ⟨?_,inferInstance⟩
  intro x y
  let f : V → ℤ := fun z => if G.Reachable x z then 1 else 0
  have he (u v) (huv : G.Adj u v) : f u = f v := by
    have iff : G.Reachable x u ↔ G.Reachable x v :=
      ⟨fun g => g.trans huv.reachable,fun g => g.trans huv.symm.reachable⟩
    simp [f,iff]
  have e := h f he x y
  by_contra hn
  simp [f,hn] at e

end GridAux
end

section

namespace LiftSix
open Equiv
open scoped Fin.CommRing

variable {m n : ℕ} [NeZero m] {A Q : Type} [AddCommGroup A]

structure Board (a : A) (π : A → Q) (P : Perm A) (n m : ℕ) [NeZero m] where
  pos : ℕ → Fin m → A
  col : ℕ → Q
  twist : Fin m
  three : 3 ≤ n
  width : 3 ≤ m
  onto : ∀ x, ∃ i < n, ∃ j, pos i j = x
  proj : ∀ i j, π (pos i j) = col i
  inj : ∀ i j, i < n → j < n → col i = col j → i = j
  same : col n = col 0
  rows : ∀ i, Function.Injective (pos i)
  along : ∀ i j, P (pos i j) = pos (i+1) j
  up : ∀ i j, pos i j + a = pos i (j+1)
  seam : ∀ j, pos n j = pos 0 (j + twist)
  fibers : ∀ x y, π x = π y ↔ y-x ∈ AddSubgroup.zmultiples a


def LowLaw {m : ℕ} [NeZero m] (u : Fin m) (d : ℕ) : Prop :=
  ∀ j : Fin m, j ∈ AddSubgroup.zmultiples u ↔ d ∣ j.val
structure Cuts (n m : ℕ) [NeZero m] where
  d : ℕ
  dmin : 3 ≤ d
  dmax : d ≤ m
  odd : Odd d
  u : List ℕ
  sorted : u.Pairwise (· < ·)
  short : ∀ j ∈ u, j + 2 < n
  sign : Bool

namespace Cuts
variable (D : Cuts n m) {a : A} {π : A → Q} {P : Perm A}


def level (k : ℕ) : ℤ :=
  (if Even D.u.length then 0 else -1) + if Even k then 0 else if D.sign then 1 else -1

def pre (i : ℕ) (j : Fin m) : Prop :=
  ∃ k, ∃ h : k < D.u.length, D.u[k] = i ∧ j = (D.level k : Fin m)

def mark (i : ℕ) (j : Fin m) : Prop :=
  D.pre i j ∨ (i+2=n ∧ j.val+1<D.d ∧ Even j.val) ∨
    (i+1=n ∧ j.val+1<D.d ∧ Odd j.val)

def atPoint (L : Board a π P n m) (x : A) : Prop :=
  ∃ i j, D.mark i j ∧ L.pos i j = x

def hit (L : Board a π P n m) (x : A) : Prop :=
  ∃ i j, D.mark i j ∧ (L.pos i j = x ∨ L.pos (i+1) j = x)

def treeEdge (i : ℕ) : Prop := i ∈ D.u ∨ i+2=n ∨ i+1=n

end Cuts

def Horizontal (a : A) (P : Perm A) (M : A → Prop) : Prop :=
  ∀ f : A → ℤ, (∀ x, ¬ M x → ¬ M (x-a) → f x = f (P x)) →
    (∀ x, M x → f x = f (x+a)) → (∀ x, M x → f (P x) = f (P x+a)) →
    ∀ x y, f x = f y

def Vertical (a : A) (B C : Perm A) (M N : A → Prop) : Prop :=
  ∀ f : A → ℤ, (∀ x, ¬ M x → ¬ M (B⁻¹ x) → ¬ N x → ¬ N (C⁻¹ x) → f x = f (x+a)) →
    (∀ x, M x → f x = f (B x)) → (∀ x, M x → f (x+a) = f (B x+a)) →
    (∀ x, N x → f x = f (C x)) → (∀ x, N x → f (x+a) = f (C x+a)) →
    ∀ x y, f x = f y

def NoDup (P : Perm A) (M : A → Prop) : Prop := ∀ x, M x → ¬ M (P x)
end LiftSix

end

section

namespace LiftSix
open Equiv
open scoped Fin.CommRing

variable {m n : ℕ} [NeZero m] {A Q : Type} [AddCommGroup A]
    {a : A} {π : A → Q} {B C : Perm A}
    {L : Board a π B n m} {R : Board a π C n m} {D E : Cuts n m}

def Triple (L : Board a π B n m) (q : Q) : Prop :=
  q = L.col (n-2) ∨ q = L.col (n-1) ∨ q = L.col n

def SparseMeet (L : Board a π B n m) (R : Board a π C n m) : Prop :=
  ∀ x y, Triple L x → Triple R x → Triple L y → Triple R y → x=y

def Linked (D E : Cuts n m) (L : Board a π B n m) (R : Board a π C n m) : Prop :=
  ∀ f : Q → ℤ,
    (∀ i, D.treeEdge i → f (L.col i) = f (L.col (i+1))) →
    (∀ i, E.treeEdge i → f (R.col i) = f (R.col (i+1))) → ∀ x y, f x = f y

def Apart (D E : Cuts n m) (L : Board a π B n m) (R : Board a π C n m) : Prop :=
  ∀ x, D.hit L x → ¬ E.hit R x

structure Fits (D : Cuts n m) (L : Board a π B n m) : Prop where
  law : LowLaw L.twist D.d
  wrap : ∀ i j, D.pre i j → i = 0 → ∀ r : Fin m, r.val+1<D.d → Odd r.val → r+L.twist ≠ j

def TreeGoal : Prop :=
  ∀ {m n : ℕ} [NeZero m] {A Q : Type} [AddCommGroup A] [Fintype A] [Fintype Q]
    {a : A} {π : A → Q} {B C : Perm A}
    (D E : Cuts n m) (L : Board a π B n m) (R : Board a π C n m),
    n = Fintype.card Q → n = D.u.length + E.u.length + 5 →
    Fits D L → Fits E R → SparseMeet L R → Linked D E L R → Apart D E L R →
    (∀ x, D.atPoint L x → ¬D.atPoint L (B x)) →
    (∀ x, E.atPoint R x → ¬E.atPoint R (C x)) →
    Vertical a B C (D.atPoint L) (E.atPoint R)

namespace Board

lemma exact {i j : ℕ} {r s : Fin m} (L : Board a π B n m) (hi : i<n) (hj : j<n)
    (h : L.pos i r = L.pos j s) : i=j ∧ r=s := by
  have e := L.inj i j hi hj (by rw [←L.proj i r,h,L.proj])
  subst j
  exact ⟨rfl,L.rows _ h⟩

lemma col_step (L : Board a π B n m) (x : A) : π (x+a) = π x := by
  obtain ⟨i,hi,j,rfl⟩ := L.onto x
  rw [L.up,L.proj,L.proj]

lemma comm (L : Board a π B n m) (x : A) : B (x+a) = B x+a := by
  obtain ⟨i,hi,j,rfl⟩ := L.onto x
  rw [L.up,L.along,L.along,L.up]

lemma prev (L : Board a π B n m) (i) (j : Fin m) :
    L.pos i j - a = L.pos i (j-1) := by
  rw [sub_eq_iff_eq_add,L.up,sub_add_cancel]

end Board

namespace Cuts

lemma pre_lt {i} {j : Fin m} (h : D.pre i j) : i+2<n := by
  obtain ⟨k,hk,rfl,_⟩ := h
  exact D.short _ (List.getElem_mem _)

lemma lt {i} {j : Fin m} (h : D.mark i j) : i<n := by
  rcases h with h|h|h
  · have := pre_lt h; omega
  · omega
  · omega

lemma point_iff (L : Board a π B n m) (D : Cuts n m) {i} (h : i<n) (j : Fin m) :
    D.atPoint L (L.pos i j) ↔ D.mark i j := by
  constructor
  · rintro ⟨r,s,m,e⟩
    obtain ⟨rfl,rfl⟩ := L.exact (lt m) h e
    exact m
  · exact fun m => ⟨i,j,m,rfl⟩

lemma hit_iff (L : Board a π B n m) (D : Cuts n m) (x) :
    D.hit L x ↔ D.atPoint L x ∨ D.atPoint L (B⁻¹ x) := by
  constructor
  · rintro ⟨i,j,m,e|e⟩
    · exact Or.inl ⟨i,j,m,e⟩
    · exact Or.inr ⟨i,j,m,B.eq_symm_apply.mpr ((L.along _ _).trans e)⟩
  · rintro (⟨i,j,m,e⟩|⟨i,j,m,e⟩)
    · exact ⟨i,j,m,Or.inl e⟩
    · exact ⟨i,j,m,Or.inr ((L.along _ _).symm.trans (B.eq_symm_apply.mp e))⟩
end Cuts
end LiftSix

end

section

namespace LiftSix
open Finset
open scoped Fin.CommRing
variable {m n : ℕ} [NeZero m] {u : Fin m} {d : ℕ} {A : Fin m → ℤ}

lemma val_one (hm : 3 ≤ m) : (1 : Fin m).val = 1 := by
  rw [Fin.val_one',Nat.mod_eq_of_lt (by omega)]

lemma val_next {j : Fin m} (h : j.val+1 < m) : (j+1).val = j.val+1 := by
  rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < m by omega),Nat.mod_eq_of_lt h]

lemma val_two (hm : 3 ≤ m) : ((1 : Fin m)+1).val = 2 := by
  rw [val_next (by rw [val_one hm]; omega),val_one hm]

lemma at_low {i j : Fin m} (law : ∀ r : Fin m, r ∈ AddSubgroup.zmultiples u ↔ d ∣ r.val)
    (hi : i.val < d) (hj : j.val < d) (h : j-i ∈ AddSubgroup.zmultiples u) : i=j := by
  have test {r s : Fin m} (hs : s.val < d) (e : r<s) (mem : s-r ∈ AddSubgroup.zmultiples u) :
      False := by
    have dv := (law _).mp mem
    rw [Fin.sub_val_of_le e.le] at dv
    exact (not_le.mpr (show s.val-r.val < d by omega)) (Nat.le_of_dvd (by omega) dv)
  rcases lt_trichotomy i j with e|e|e
  · exact (test hj e h).elim
  · exact e
  exact (test hi e (by simpa using (AddSubgroup.zmultiples u).neg_mem h)).elim

lemma invariant (law : ∀ r : Fin m, r ∈ AddSubgroup.zmultiples u ↔ d ∣ r.val)
    (high : ∀ j : Fin m, d ≤ j.val → A j = A (j+u)) :
    Function.Periodic A u := by
  classical
  intro i
  by_cases hi : d ≤ i.val
  · exact (high i hi).symm
  let T := univ.filter fun j : Fin m => j-i ∈ AddSubgroup.zmultiples u
  have mem (j : Fin m) : j ∈ T ↔ j-i ∈ AddSubgroup.zmultiples u := by simp [T]
  have su : ∑ j ∈ T, A (j+u) = ∑ j ∈ T, A j := by
    apply sum_bijective (Equiv.addRight u) (Equiv.addRight u).bijective _ (fun j _ => rfl)
    intro j
    change j ∈ T ↔ j+u ∈ T
    rw [mem,mem,add_sub_right_comm]
    exact (add_mem_cancel_right (AddSubgroup.mem_zmultiples u)).symm
  have hz : ∑ j ∈ T, (A (j+u)-A j) = 0 := by rw [sum_sub_distrib,su,sub_self]
  rw [sum_eq_single i] at hz
  · exact sub_eq_zero.mp hz
  · intro j hj bad
    exact sub_eq_zero.mpr (high _ (by
      by_contra! h
      exact bad (at_low law (by omega) h ((mem _).mp hj)).symm)).symm
  · intro h
    exact (h (by simp [T])).elim

lemma transfer (per : Function.Periodic A u) {i j : Fin m}
    (h : j - i ∈ AddSubgroup.zmultiples u) : A j = A i := by
  obtain ⟨z,hz⟩ := AddSubgroup.mem_zmultiples_iff.mp h
  have := per.zsmul z i
  rw [hz,add_sub_cancel] at this
  exact this

lemma spread (hd : 3 ≤ d)
    (law : ∀ r : Fin m, r ∈ AddSubgroup.zmultiples u ↔ d ∣ r.val)
    (per : Function.Periodic A u)
    (step : ∀ i : Fin m, i.val + 1 < d → A i = A (i+1)) :
    ∀ j, A j = A 0 := by
  have low (j : Fin m) (h : j.val < d) : A j = A 0 := by
    obtain ⟨k,hk⟩ := j
    induction k with
    | zero => rfl
    | succ k ih =>
      have eq : (⟨k,Nat.lt_of_succ_lt hk⟩ : Fin m)+1 = ⟨k+1,hk⟩ := by
        ext
        rw [val_next hk]
      rw [←eq,←step _ h]
      exact ih (by omega) (by exact Nat.lt_of_succ_lt h)
  intro j
  let i : Fin m := ⟨Nat.mod j.val d,(Nat.mod_le _ _).trans_lt j.isLt⟩
  have h : j-i ∈ AddSubgroup.zmultiples u := by
    rw [law,Fin.sub_val_of_le (show i ≤ j from Nat.mod_le _ _)]
    exact Nat.dvd_sub_mod _
  exact (transfer per h).trans (low i (Nat.mod_lt _ (by omega)))

end LiftSix

end


section

namespace LiftSix
open scoped Fin.CommRing
open GridAux
variable {m n : ℕ} [NeZero m] {u : Fin m} {d : ℕ} {A B : Vec m}

def line (d : ℕ) (e : Bool) (j : Fin m) := j.val+1 < d ∧ (Even j.val ↔ e = true)

structure Stroke (d : ℕ) (e : Bool) (X Y : Vec m) : Prop where
  cross : ∀ i, ¬line d e i → ¬line d e (i-1) → X i = Y i
  both : ∀ i, line d e i → X i = X (i+1) ∧ Y i = Y (i+1)

namespace Stroke
variable {e : Bool}

lemma cross_high (s : Stroke d e A B) (hd : 3 ≤ d) (i : Fin m) (hi : d ≤ i.val) :
    A i = B i := by
  apply s.cross
  · intro h; have := h.1; omega
  · intro h
    have := h.1
    rw [Fin.val_sub_one_of_ne_zero (by intro h; rw [h] at hi; simp at hi; omega)] at this
    omega

lemma plain (h : ∀ i : Fin m, i.val+1 < d → B i = B (i+1)) (j : Fin m)
    (hj : j.val < d) : B j = B 0 := by
  obtain ⟨k,hk⟩ := j
  induction k with
  | zero => rfl
  | succ k ih =>
    have eq : (⟨k,Nat.lt_of_succ_lt hk⟩ : Fin m)+1 = ⟨k+1,hk⟩ := by
      ext
      rw [val_next hk]
    rw [←eq,←h _ hj]
    exact ih _ (Nat.lt_of_succ_lt hj)

lemma all (hm : 3 ≤ m) (hd : 3 ≤ d) (hm' : d ≤ m)
    (law : LowLaw u d) (h : Stroke d true A B) (g : Stroke d false B (fun i => A (i+u))) :
    Uniform A (A 0) ∧ Uniform B (A 0) := by
  have high (j : Fin m) (hj : d ≤ j.val) : A j = A (j+u) :=
    (h.cross_high hd _ hj).trans (g.cross_high hd _ hj)
  have mid (i : Fin m) (hi : i.val+1 < d) : B i = B (i+1) := by
    by_cases he : Even i.val
    · exact (h.both _ ⟨hi,iff_of_true he rfl⟩).2
    · exact (g.both _ ⟨hi,iff_of_false he Bool.false_ne_true⟩).1
  have last := g.cross 0 (by simp [line]) (by
    have vv : ((0:Fin m)-1).val = m-1 := by
      rw [Fin.val_sub,val_one hm,Fin.val_zero,add_zero,Nat.mod_eq_of_lt (by omega)]
    intro e; have := e.1; omega)
  have ha : Uniform A (A 0) := by
    have l := law
    · have per := invariant l high
      apply spread hd l per
      intro i hi
      by_cases he : Even i.val
      · exact (h.both _ ⟨hi,iff_of_true he rfl⟩).1
      · have z := (g.both _ ⟨hi,iff_of_false he Bool.false_ne_true⟩).2
        change A (i+u) = A (i+1+u) at z
        simpa only [per _] using z
  refine ⟨ha,?_⟩
  intro i
  by_cases lo : i.val < d
  · exact (plain mid i lo).trans (last.trans (ha _))
  exact (h.cross_high hd i (not_lt.mp lo)).symm.trans (ha i)
end Stroke
end LiftSix


namespace LiftSix
open scoped Fin.CommRing
open GridAux Finset
variable {m d : ℕ} [NeZero m] {u : Fin m} {X A B : Vec m}

lemma minus_one_val (hm : 3 ≤ m) : (-1:Fin m).val = m-1 := by
  rw [←zero_sub,Fin.val_sub,val_one hm,Fin.val_zero,add_zero,Nat.mod_eq_of_lt (by omega)]

lemma low_miss (_hm : 3 ≤ m) (hd : d ≤ m) (law : LowLaw u d)
    {i : Fin m} (hi : i.val+1<d) : (-1:Fin m)-i ∉ AddSubgroup.zmultiples u := by
  intro e
  have z := (AddSubgroup.zmultiples u).neg_mem e
  rw [neg_sub,sub_neg_eq_add,law,val_next (by omega)] at z
  exact (not_le.mpr hi) (Nat.le_of_dvd (by omega) z)

lemma most (hm : 3 ≤ m) (hd : d ≤ m) (law : LowLaw u d)
    (high : ∀ j : Fin m, d ≤ j.val → j ≠ -1 → X j = X (j+u))
    (i : Fin m) (hi : i.val+1<d) : X (i+u) = X i := by
  classical
  let T := univ.filter fun j : Fin m => j-i ∈ AddSubgroup.zmultiples u
  have mem (j : Fin m) : j ∈ T ↔ j-i ∈ AddSubgroup.zmultiples u := by simp [T]
  have su : ∑ j ∈ T, X (j+u) = ∑ j ∈ T, X j := by
    apply sum_bijective (Equiv.addRight u) (Equiv.addRight u).bijective _ (fun j _ => rfl)
    intro j
    change j ∈ T ↔ j+u ∈ T
    rw [mem,mem,add_sub_right_comm]
    exact (add_mem_cancel_right (AddSubgroup.mem_zmultiples u)).symm
  have hz : ∑ j ∈ T, (X (j+u)-X j) = 0 := by rw [sum_sub_distrib,su,sub_self]
  rw [sum_eq_single i] at hz
  · exact sub_eq_zero.mp hz
  · intro j hj bad
    exact sub_eq_zero.mpr (high _ (by
      by_contra! h
      exact bad (at_low law (by omega) h ((mem _).mp hj)).symm) (by rintro rfl; exact low_miss hm hd law hi ((mem _).mp hj))).symm
  · intro h
    exact (h (by simp [T])).elim

lemma Stroke.odd_start (hm : 3 ≤ m) (hd : 3 ≤ d) (dm : d ≤ m) (od : Odd d)
    (law : LowLaw u d) (cap : Cap (-1) X A) (h : Stroke d true A B)
    (g : Stroke d false B (fun i => X (i+u))) :
    Uniform X (X 0) ∧ Uniform A (X 0) ∧ Uniform B (X 0) := by
  have neg := minus_one_val hm
  have e : X (-1) = X 0 := by simpa using cap.left
  have f : A (-1) = A 0 := by simpa using cap.right
  have eq (i : Fin m) (ne : i ≠ -1) (nz : 0 < i.val) : X i = A i :=
    cap.straight _ ne (by simpa using Fin.pos_iff_ne_zero.mp nz)
  have far (i : Fin m) (hi : d ≤ i.val) : A i = X (i+u) :=
    (h.cross_high hd _ hi).trans (g.cross_high hd _ hi)
  have high (i : Fin m) (hi : d ≤ i.val) (ne : i ≠ -1) : X i = X (i+u) :=
    (eq i ne (by omega)).trans (far i hi)
  have lo := most hm dm law high
  have mid (i : Fin m) (hi : i.val+1 < d) : B i = B (i+1) := by
    by_cases he : Even i.val
    · exact (h.both _ ⟨hi,iff_of_true he rfl⟩).2
    · exact (g.both _ ⟨hi,iff_of_false he Bool.false_ne_true⟩).1
  have b0 : B 0 = X 0 := (g.cross 0 (by simp [line]) (by
    rw [zero_sub]; intro h; have := h.1; omega)).trans (lo _ (by simp; omega))
  have row (i : Fin m) (hi : i.val+2 < d) : A i = A (i+1) := by
    by_cases he : Even i.val
    · exact (h.both _ ⟨by omega,iff_of_true he rfl⟩).1
    have hv := val_next (j:=i) (by omega)
    have k := (g.both i ⟨by omega,iff_of_false he Bool.false_ne_true⟩).2
    change X (i+u) = X (i+1+u) at k
    have a : 0 < i.val := Nat.pos_of_ne_zero (by intro h; apply he; rw [h]; decide)
    rw [lo i (by omega),lo (i+1) (by omega),eq _ (by omega) a,eq _ (by omega) (by omega)] at k
    exact k
  have ra (i : Fin m) (hi : i.val+1<d) : A i = A 0 :=
    plain (d:=d-1) (fun j hj => row _ (by omega)) _ (by omega)
  let t : Fin m := ⟨d-1,by omega⟩
  have tv : t.val = d-1 := rfl
  have tv' : (t-1).val = d-2 := by rw [Fin.val_sub_one_of_ne_zero (by rw [Ne,Fin.ext_iff,tv,Fin.val_zero]; omega),tv]; omega
  have edge : X (t+u) = A 0 := by
    have z := (g.both (t-1) ⟨by omega,iff_of_false (by
      rw [Nat.even_iff]; rw [Nat.odd_iff] at od; omega) Bool.false_ne_true⟩).2
    change X (t-1+u) = X (t-1+1+u) at z
    rw [sub_add_cancel,lo _ (by omega),eq (t-1) (by omega) (by omega),ra _ (by omega)] at z
    exact z.symm
  have endval : A t = X 0 := by
    refine (h.cross t (fun z => by have := z.1; omega) (fun z => ?_)).trans
      ((plain mid t (by omega)).trans b0)
    have e := z.2.mpr rfl
    rw [Nat.even_iff] at e
    rw [Nat.odd_iff] at od
    omega
  have base : A 0 = X 0 := by
    by_cases same : t = -1
    · rw [same,f] at endval; exact endval
    have tx := (eq t same (by omega)).trans endval
    have nx : X (-1+u) = A 0 := (far _ (by omega)).symm.trans f
    have calcDiff (i : Fin m) :
        X (i+u)-X i = (if i=t then A 0-X 0 else 0) + (if i= -1 then A 0-X 0 else 0) := by
      by_cases it : i=t
      · subst i; simp [same,tx,edge]
      by_cases ineg : i= -1
      · subst i; simp [it,e,nx]
      rw [ite_eq_right it,ite_eq_right ineg,add_zero,sub_eq_zero]
      by_cases lh : i.val+1 < d
      · exact lo i lh
      exact (high i (by omega) ineg).symm
    have s : ∑ i, (X (i+u)-X i) = 0 := by
      rw [sum_sub_distrib,sub_eq_zero]
      exact Equiv.sum_comp (Equiv.addRight u) X
    simp_rw [calcDiff] at s
    rw [sum_add_distrib] at s
    simp at s
    omega
  have same : X = A := by
    funext i
    by_cases b : i = -1
    · rw [b,e,f,base]
    by_cases b : i = 0
    · rw [b,base]
    exact eq _ ‹i ≠ -1› (Fin.pos_iff_ne_zero.mpr b)
  subst A
  have ha := all hm hd dm law h g
  exact ⟨ha.1,ha⟩
end LiftSix

section

namespace LiftSix
open Equiv GridAux
open scoped Fin.CommRing
variable {m n : ℕ} [NeZero m] {D : Cuts n m} {F : ℕ → Vec m}

structure Route (D : Cuts n m) (F : ℕ → Vec m) : Prop where
  pass : ∀ i, i < n → ∀ j, ¬ D.mark i j → ¬ D.mark i (j-1) → F i j = F (i+1) j
  side : ∀ i j, D.mark i j → F i j = F i (j+1) ∧ F (i+1) j = F (i+1) (j+1)

namespace Cuts
def pick (D : Cuts n m) (k : ℕ) := if h : k < D.u.length then D.u[k] else n-2

lemma pick_lt {k : ℕ} (h : k < D.u.length) : D.pick k = D.u[k] := dite_eq_left h
lemma pick_end (D : Cuts n m) : D.pick D.u.length = n-2 := dite_eq_right (by omega)

lemma chain {i j : ℕ} (hi : i<j) (hj : j ≤ D.u.length) : D.pick i < D.pick j := by
  have ei := pick_lt (D:=D) (k:=i) (by omega)
  rw [ei]
  rcases hj.eq_or_lt with rfl|t
  · rw [pick_end]
    have := D.short D.u[i] (List.getElem_mem _)
    omega
  rw [pick_lt t]
  exact List.pairwise_iff_getElem.mp D.sorted _ _ _ _ hi

lemma inj {i j : ℕ} (hi : i ≤ D.u.length) (hj : j ≤ D.u.length)
    (he : D.pick i = D.pick j) : i=j := by
  rcases lt_trichotomy i j with t|t|t
  · exact (chain t hj).ne he |>.elim
  · exact t
  · exact (chain t hi).ne he.symm |>.elim

lemma bound (D : Cuts n m) (k : ℕ) : D.pick k ≤ n-2 := by
  unfold pick
  split
  next h => have := D.short D.u[k] (List.getElem_mem _); omega
  exact le_rfl

lemma step_level (D : Cuts n m) (k : ℕ) :
    D.level (k+1) = D.level k + 1 ∨ D.level k = D.level (k+1) + 1 := by
  cases e : D.sign <;> by_cases hk : Even k <;> simp [level,Nat.even_add_one,hk,e]

lemma unique_pre {k : ℕ} (hk : k < D.u.length) (j : Fin m) :
    D.mark D.u[k] j ↔ j = (D.level k : Fin m) := by
  have := D.short D.u[k] (List.getElem_mem _)
  constructor
  · rintro (⟨l,hl,e,z⟩|h|h)
    · have h := inj (D:=D) hl.le hk.le (by rw [pick_lt hl,pick_lt hk,e])
      subst l
      exact z
    · omega
    · omega
  exact fun e => Or.inl ⟨k,hk,rfl,e⟩

lemma first (D : Cuts n m) (hn : 3 ≤ n) (j : Fin m) :
    D.mark (n-2) j ↔ line D.d true j := by
  have hp : ¬D.pre (n-2) j := fun h => by have := pre_lt h; omega
  simp [mark,hp,line,show n-2+2=n by omega,show n-2+1≠n by omega]

lemma second (D : Cuts n m) (hn : 3 ≤ n) (j : Fin m) :
    D.mark (n-1) j ↔ line D.d false j := by
  have hp : ¬D.pre (n-1) j := fun h => by have := pre_lt h; omega
  simp [mark,hp,line,show n-1+2≠n by omega,show n-1+1=n by omega]
end Cuts
namespace Route
variable (h : Route D F)
include h

lemma no_change {i : ℕ} (hi : i+2 < n) (e : i ∉ D.u) : F i = F (i+1) := by
  have nm (j : Fin m) : ¬ D.mark i j := by
    rintro (⟨k,hk,rfl,_⟩|t|t)
    · exact e (List.getElem_mem _)
    · omega
    · omega
  exact funext (fun j => h.pass _ (by omega) _ (nm j) (nm _))

lemma gap {i j : ℕ} (hi : i ≤ j) (hj : j ≤ n-2)
    (he : ∀ l, i ≤ l → l < j → l ∉ D.u) : F i = F j := by
  induction j, hi using Nat.le_induction with
  | base => rfl
  | succ j h₁ ih =>
    rw [←h.no_change (i:=j) (by omega) (he j h₁ (by omega))]
    exact ih (by omega) (fun l a b => he _ a (by omega))

lemma enter : F 0 = F (D.pick 0) := by
  apply h.gap (Nat.zero_le _) (D.bound _)
  intro j hj ej hmem
  obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hmem
  rw [←Cuts.pick_lt hk] at ej
  rcases Nat.eq_zero_or_pos k with rfl|hp
  · omega
  have := Cuts.chain hp hk.le
  omega

lemma advance {k : ℕ} (hk : k < D.u.length) : F (D.u[k]+1) = F (D.pick (k+1)) := by
  have inc := Cuts.chain (show k<k+1 by omega) hk
  rw [Cuts.pick_lt hk] at inc
  apply h.gap inc (D.bound _)
  intro j hj ej hmem
  obtain ⟨l,hl,rfl⟩ := List.getElem_of_mem hmem
  rw [←Cuts.pick_lt hl] at ej
  rw [←Cuts.pick_lt hl,←Cuts.pick_lt hk] at hj
  by_cases e : l < k+1
  · rcases (show l=k ∨ l<k by omega) with rfl|t
    · omega
    have := Cuts.chain t hk.le; omega
  · rcases (show l=k+1 ∨ k+1<l by omega) with rfl|t
    · omega
    have := Cuts.chain t hl.le; omega

lemma extra {k : ℕ} (hk : k < D.u.length) :
    Cap (D.level k : Fin m) (F (D.pick k)) (F (D.pick (k+1))) := by
  rw [Cuts.pick_lt hk,←h.advance hk]
  have u := h.side _ _ ((Cuts.unique_pre hk _).mpr rfl)
  refine ⟨u.1,u.2,?_⟩
  intro j e g
  apply h.pass _ (by have := D.short _ (List.getElem_mem hk); omega)
  · rwa [Cuts.unique_pre hk]
  · rwa [Cuts.unique_pre hk,sub_eq_iff_eq_add]

end Route
end LiftSix

end

section

namespace LiftSix
open Equiv GridAux
open scoped Fin.CommRing
variable {m n : ℕ} [NeZero m] {D : Cuts n m} {F : ℕ → Vec m}

namespace Route
variable (h : Route D F)
include h

lemma headstroke (hn : 3 ≤ n) : Stroke D.d true (F (n-2)) (F (n-1)) := by
  have z : n-1 = n-2+1 := by omega
  rw [z]
  constructor
  · intro i e f
    apply h.pass _ (by omega)
    · rwa [D.first hn]
    · rwa [D.first hn]
  · intro i e
    exact h.side _ _ ((D.first hn _).mpr e)

lemma tailstroke (hn : 3 ≤ n) : Stroke D.d false (F (n-1)) (F n) := by
  have z : n-1+1 = n := by omega
  constructor
  · intro i e f
    have w := h.pass (n-1) (by omega) i (by rwa [D.second hn]) (by rwa [D.second hn])
    rwa [z] at w
  · intro i e
    have := h.side _ _ ((D.second hn _).mpr e)
    rwa [z] at this

lemma early {c : ℤ} (a : ∀ k ≤ D.u.length, Uniform (F (D.pick k)) c) :
    ∀ i ≤ n-2, Uniform (F i) c := by
  intro i hi
  induction i with
  | zero => rw [h.enter]; exact a _ (Nat.zero_le _)
  | succ i ih =>
    by_cases he : i ∈ D.u
    · obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem he
      rw [h.advance hk]
      exact a _ hk
    rw [←h.no_change (by omega) he]
    exact ih (by omega)

lemma compress (even : Even D.u.length) (hm : 3 ≤ m) (hn : 3 ≤ n) :
    F 0 0 = F 0 1 ∧ (∀ j, j≠0 → j≠1 → F 0 j = F (n-2) j) ∧
      ∀ c, Uniform (F 0) c → ∀ i ≤ n-2, Uniform (F i) c := by
  let W : Vec m := fun j => if j=0 ∨ j=1 then F 0 0 else F (n-2) j
  let r := D.u.length
  let V : ℕ → Vec m := fun i => if i ≤ r then F (D.pick i) else W
  have v0 : V 0 = F 0 := by simp [V,←h.enter]
  have vr : V r = F (n-2) := by simp [V,r,Cuts.pick_end]
  have ve : V (r+1) = W := ite_eq_right (by omega)
  have step (i : ℕ) (hi : i ≤ r) : Cap (D.level i : Fin m) (V i) (V (i+1)) := by
    rcases hi.eq_or_lt with rfl|e
    · rw [vr,ve,show D.level r = 0 by simp [Cuts.level,r,even],Int.cast_zero]
      have ha := (h.headstroke hn).both 0 (by simp [line]; have := D.dmin; omega)
      refine ⟨ha.1,?_,?_⟩
      · simp [W]
      · intro j a b
        rw [zero_add] at b
        simp [W,a,b]
    · simp only [V,ite_eq_left e.le,ite_eq_left (show i+1≤r from e)]
      exact h.extra e
  obtain ⟨cap,restore⟩ := trace_close hm r D.level V
    (by simp [Cuts.level,r,even]) (fun i _ => D.step_level i) step
  rw [v0,ve,show D.level 0 = 0 by simp [Cuts.level,even],Int.cast_zero] at cap
  rw [v0,ve] at restore
  have eq (j : Fin m) (h₁ : j ≠ 0) (h₂ : j ≠ 1) : F 0 j = F (n-2) j := by
    rw [cap.straight _ h₁ (by simpa using h₂)]
    simp [W,h₁,h₂]
  refine ⟨by simpa using cap.left,eq,?_⟩
  intro c hc
  have hw : Uniform W c := by
    intro j
    unfold W
    split
    · exact hc _
    next e => exact (eq _ (not_or.mp e).1 (not_or.mp e).2).symm.trans (hc _)
  apply h.early
  intro k hk
  have := restore c hc hw k (by unfold r; omega)
  exact (show V k = F (D.pick k) from ite_eq_left hk) ▸ this

lemma compressed (even : Even D.u.length) (hm : 3 ≤ m) (hn : 3 ≤ n) : Stroke D.d true (F 0) (F (n-1)) := by
  obtain ⟨e,same,_⟩ := h.compress even hm hn
  have low : line D.d true (0:Fin m) := by simp [line]; have := D.dmin; omega
  have a := h.headstroke hn
  constructor
  · intro i h₁ h₂
    rw [same i (fun e => h₁ (e.symm ▸ low)) (by intro w; apply h₂; rwa [w,sub_self])]
    exact a.cross i h₁ h₂
  · intro i act
    have b := a.both _ act
    refine ⟨?_,b.2⟩
    by_cases he : i=0
    · simpa [he] using e
    have pos : 0 < i.val := Fin.pos_iff_ne_zero.mpr he
    have ev := act.2.mpr rfl
    rw [Nat.even_iff] at ev
    have := D.dmax
    have := act.1
    have v := val_next (j:=i) (by omega)
    have o := val_one hm
    rw [same i he (by omega),same (i+1) (by rw [Ne,Fin.ext_iff,v,Fin.val_zero]; omega) (by rw [Ne,Fin.ext_iff,v,o]; omega)]
    exact b.1
end Route
end LiftSix

end

section

namespace LiftSix
open Equiv GridAux
open scoped Fin.CommRing
variable {m n : ℕ} [NeZero m] {D : Cuts n m} {A Q : Type} [AddCommGroup A]
    {a : A} {π : A → Q} {B : Perm A} {L : Board a π B n m}

lemma Fits.horizontal (w : Fits D L) : Horizontal a B (D.atPoint L) := by
  intro f pass l r
  let F (i : ℕ) : Vec m := fun j => f (L.pos i j)
  have h : Route D F := by
    constructor
    · intro i hi j u v
      dsimp [F]
      rw [← L.along]
      apply pass
      · rwa [Cuts.point_iff _ _ hi]
      · rwa [L.prev,Cuts.point_iff _ _ hi]
    · intro i j x
      have h : D.atPoint L (L.pos i j) := ⟨i,j,x,rfl⟩
      have y := l _ h
      have z := r _ h
      rw [L.up] at y
      rw [L.along,L.up] at z
      exact ⟨y,z⟩
  have hs : F n = fun j => F 0 (j + L.twist) := funext fun j => congrArg f (L.seam j)
  have ht := h.tailstroke L.three
  rw [hs] at ht
  by_cases e : Even D.u.length
  · obtain ⟨top,endrow⟩ := Stroke.all L.width D.dmin D.dmax w.law
      (h.compressed e L.width L.three) ht
    have unif : ∀ x, f x = F 0 0 := by
      intro x
      obtain ⟨i,hi,j,rfl⟩ := L.onto x
      rcases (show i=n-1 ∨ i ≤ n-2 by omega) with rfl|z
      · exact endrow j
      exact (h.compress e L.width L.three).2.2 _ top i z j
    exact fun x y => (unif x).trans (unif y).symm
  have odd := Nat.not_even_iff_odd.mp e
  let k := D.u.length-1
  have endk : k+1 = D.u.length := by rw [Nat.odd_iff] at odd; unfold k; omega
  have ke : Even k := by rw [← endk,Nat.odd_add_one,Nat.not_odd_iff_even] at odd; exact odd
  let V := fun i => F (D.pick i)
  have ve : V (k+1) = F (n-2) := by simp [V,endk,Cuts.pick_end]
  have vs : V 0 = F 0 := h.enter.symm
  obtain ⟨cap,restore⟩ := trace_close L.width k D.level V
    (by simp [Cuts.level,ke]) (fun i _ => D.step_level i)
      (fun i hi => h.extra (show i < D.u.length by omega))
  rw [vs,ve,show D.level 0 = -1 by simp [Cuts.level,e],Int.cast_neg,Int.cast_one] at cap
  rw [vs,ve] at restore
  obtain ⟨top,beg,endrow⟩ := Stroke.odd_start L.width D.dmin D.dmax D.odd w.law
    cap (h.headstroke L.three) ht
  have unif : ∀ x, f x = F 0 0 := by
    intro x
    obtain ⟨i,hi,j,rfl⟩ := L.onto x
    rcases (show i=n-1 ∨ i ≤ n-2 by omega) with rfl|z
    · exact endrow j
    exact h.early (fun l hl => restore _ top beg l (by omega)) i z j
  exact fun x y => (unif x).trans (unif y).symm
namespace Cuts
lemma pre_unique {i : ℕ} {j r : Fin m} (hj : D.pre i j) (hr : D.pre i r) : j=r := by
  obtain ⟨k,hk,rfl,rfl⟩ := hj
  exact ((unique_pre hk _).mp (Or.inl hr)).symm

lemma no_stack {i : ℕ} {j : Fin m} (hm : 3 ≤ m) (h : D.mark i j) :
    ¬ D.mark i (j+1) := by
  have o : j ≠ j+1 := (three_ne hm j).1
  rcases h with h|(⟨x,y,z⟩|⟨x,y,z⟩)
  · have := pre_lt h
    rintro (e|e|e)
    · exact o (pre_unique h e)
    · omega
    · omega
  · have := val_next (j:=j) (y.trans_le D.dmax)
    rw [Nat.even_iff] at z
    rintro (e|⟨_,_,e⟩|e)
    · have := pre_lt e; omega
    · rw [Nat.even_iff] at e; omega
    · omega
  · have := val_next (j:=j) (y.trans_le D.dmax)
    rw [Nat.odd_iff] at z
    rintro (e|e|⟨_,_,e⟩)
    · have := pre_lt e; omega
    · omega
    · rw [Nat.odd_iff] at e; omega

lemma vertical_free (D : Cuts n m) (L : Board a π B n m) (x : A) (h : D.atPoint L x) :
    ¬ D.atPoint L (x+a) := by
  obtain ⟨i,j,hm,rfl⟩ := h
  rw [L.up,point_iff _ _ (Cuts.lt hm)]
  exact no_stack L.width hm

lemma neighbor {k i : ℕ} (hk : k < D.u.length) (hi : i < D.u.length)
    (e : D.u[k]+1 = D.u[i]) : i = k+1 := by
  rw [←pick_lt hk,←pick_lt hi] at e
  rcases lt_trichotomy i k with t|t|t
  · have := chain t hk.le; omega
  · subst i; omega
  by_contra ne
  have := chain (show k<k+1 by omega) hk
  have := chain (show k+1 < i by omega) hi.le
  omega

lemma last_extra {k : ℕ} (hk : k < D.u.length) (h : D.u[k]+3=n) :
    k+1 = D.u.length := by
  by_contra ne
  have := chain (D:=D) (i:=k) (j:=k+1) (by omega) hk
  rw [pick_lt hk,pick_lt (show k+1 < D.u.length by omega)] at this
  have := D.short D.u[k+1] (List.getElem_mem _)
  omega

lemma adjacent {i : ℕ} {j : Fin m} (hm : 3 ≤ m) (h : D.mark i j) :
    ¬ D.mark (i+1) j := by
  rintro g
  rcases h with ⟨k,hk,rfl,rfl⟩|⟨e,w,p⟩|⟨e,w,p⟩
  · rcases g with ⟨l,hl,eq,d⟩|⟨x,y,z⟩|⟨x,y,z⟩
    · have := neighbor hk hl eq.symm
      subst l
      have one : (1:Fin m) ≠ 0 := by rw [Ne,Fin.ext_iff,val_one hm,Fin.val_zero]; omega
      rcases D.step_level k with a|a
      · rw [a,Int.cast_add,Int.cast_one] at d; simp [one] at d
      · rw [a,Int.cast_add,Int.cast_one] at d; simp [one] at d
    · have q := last_extra hk x
      have e : D.level k = 1 ∨ D.level k = -1 := by
        cases d : D.sign <;> by_cases p : Even k <;> norm_num [level,←q,Nat.even_add_one,p,d]
      rcases e with e|e
      · rw [e,Int.cast_one,val_one hm] at z; simp at z
      · have mval : ((-1:ℤ) : Fin m).val = m-1 := by
          rw [Int.cast_neg,Int.cast_one,←zero_sub,Fin.val_sub,val_one hm,Fin.val_zero,add_zero,
            Nat.mod_eq_of_lt (by omega)]
        rw [e,mval] at y
        have := D.dmax; omega
    · have := D.short D.u[k] (List.getElem_mem _); omega
  · rcases g with g|g|⟨_,_,z⟩
    · have := pre_lt g; omega
    · omega
    exact (Nat.not_even_iff_odd.mpr z) p
  · have := Cuts.lt g; omega

end Cuts

lemma Fits.same_free (w : Fits D L) (x : A) (h : D.atPoint L x) : ¬D.atPoint L (B x) := by
  obtain ⟨i,j,h,rfl⟩ := h
  rw [L.along]
  have hn := L.three
  rcases (show i+1 ≤ n from Cuts.lt h).eq_or_lt with e|t
  · rw [e,L.seam,Cuts.point_iff _ _ (show 0<n by omega)]
    rcases h with h|h|⟨_,x,y⟩
    · have := Cuts.pre_lt h; omega
    · omega
    rintro (g|g|g)
    · exact w.wrap _ _ g rfl _ x y rfl
    · omega
    · omega
  rw [Cuts.point_iff _ _ t]
  exact Cuts.adjacent L.width h
end LiftSix

end

section

namespace LiftSix
open Equiv AddSubgroup
open scoped Fin.CommRing
variable {A Q : Type} [AddCommGroup A] {m n : ℕ} [NeZero m] {a b : A}

def rung (h : m = addOrderOf a) : Fin m →+ A where
  toFun j := j.val • a
  map_zero' := zero_smul _ _
  map_add' := by
    intro x y
    rw [←add_smul,nsmul_eq_nsmul_iff_modEq,←h,Fin.val_add,Nat.ModEq,Nat.mod_mod]

lemma rung_one (h : m = addOrderOf a) (hm : 3 ≤ m) : rung h 1 = a := by
  change (1 : Fin m).val • a = a
  rw [Fin.val_one',Nat.mod_eq_of_lt (by omega),one_smul]

lemma rung_inj (h : m = addOrderOf a) : Function.Injective (rung h) := by
  intro i j e
  exact Fin.ext (nsmul_injOn_Iio_addOrderOf (x:=a) (show i.val < addOrderOf a by rw [←h]; omega)
    (show j.val < addOrderOf a by rw [←h]; omega) e)

lemma rung_mem (h : m = addOrderOf a) (j) : rung h j ∈ zmultiples a :=
  (zmultiples a).nsmul_mem (mem_zmultiples a) j.val

lemma rung_full (h : m = addOrderOf a) (hm : 3 ≤ m) {x : A} (hx : x ∈ zmultiples a) :
    ∃ j, rung h j = x := by
  obtain ⟨z,hz⟩ := mem_zmultiples_iff.mp hx
  exact ⟨z • (1:Fin m),by rw [map_zsmul,rung_one h hm,hz]⟩

end LiftSix
end

section

namespace LiftSix
open Equiv AddSubgroup
open scoped Fin.CommRing
variable {A Q : Type} [AddCommGroup A] {m n : ℕ} [NeZero m] {a b : A} {π : A → Q}
    {P : Perm A} {p : Perm Q}

structure Fibers (a : A) (π : A → Q) (m : ℕ) : Prop where
  width : 3 ≤ m
  size : m = addOrderOf a
  onto : Function.Surjective π
  eq : ∀ x y, π x = π y ↔ y-x ∈ zmultiples a

lemma Fibers.keep (h : Fibers a π m) (x : A) (j : Fin m) :
    π (x + rung h.size j) = π x := by
  symm
  rw [h.eq,add_sub_cancel_left]
  exact rung_mem h.size j

lemma Fibers.reach (h : Fibers a π m) (x y : A) (hx : π x = π y) :
    ∃ j, x + rung h.size j = y := by
  obtain ⟨j,hj⟩ := rung_full h.size h.width ((h.eq x y).mp hx)
  exact ⟨j, by rw [hj,add_sub_cancel]⟩

lemma Cover.walk (h : Cover a π P p) (x : A) (k : ℕ) :
    P (x + k • a) = P x + k • a := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul,←add_assoc,h.step,ih,add_assoc]

variable [Fintype Q]

lemma circ (hp : p.IsCycleOn Set.univ) :
    p.IsCycleOn (↑(Finset.univ : Finset Q) : Set Q) := by simpa

lemma Cover.turn (h : Cover a π P p) (f : Fibers a π m) (hn : n = Fintype.card Q)
    (o : A) : ∃ u, (P^n) o = o + rung f.size u := by
  have he : π o = π ((P^n) o) := by
    rw [h.project,hn,←Finset.card_univ,(circ h.cyc).pow_card_apply (Finset.mem_univ _)]
  obtain ⟨u,hu⟩ := f.reach _ _ he
  exact ⟨u,hu.symm⟩

lemma Cover.build (h : Cover a π P p) (f : Fibers a π m) (hn : n = Fintype.card Q)
    (hn3 : 3 ≤ n) (o : A) {u : Fin m} (hu : (P^n) o = o + rung f.size u) :
    ∃ L : Board a π P n m, L.twist = u ∧
      (∀ i j, L.pos i j = (P^i) o + rung f.size j) ∧ (∀ i, L.col i = (p^i) (π o)) := by
  have ho : π o ∈ (Finset.univ : Finset Q) := Finset.mem_univ _
  have hc : n = (Finset.univ : Finset Q).card := hn.trans Finset.card_univ.symm
  refine ⟨⟨fun i j => (P^i) o + rung f.size j,fun i => (p^i) (π o),u,hn3,f.width,
    ?_,?_,?_,?_,?_,?_,?_,?_,f.eq⟩,rfl,fun _ _ => rfl,fun _ => rfl⟩
  · intro x
    obtain ⟨i,hi,e⟩ := (circ h.cyc).exists_pow_eq ho (Finset.mem_univ (π x))
    refine ⟨i,hc.symm ▸ hi,?_⟩
    exact f.reach _ _ (by rw [h.project,e])
  · intro i j
    rw [f.keep,h.project]
  · intro i j hi hj he
    rw [hc] at hi hj
    exact (circ h.cyc).injOn_pow_apply ho hi hj he
  · rw [hc,(circ h.cyc).pow_card_apply ho]
    simp
  · intro i j r e
    exact rung_inj f.size (add_left_cancel e)
  · intro i j
    rw [pow_succ',Perm.mul_apply]
    exact h.walk _ _
  · intro i j
    rw [map_add,rung_one f.size f.width,add_assoc]
  · intro j
    rw [hu,map_add,pow_zero,Perm.one_apply]
    abel
end LiftSix

end

section

namespace LiftSix
open Equiv AddSubgroup
open scoped Fin.CommRing

end LiftSix
end
namespace LiftSix
open Equiv AddSubgroup
open scoped Fin.CommRing
variable {A Q : Type} [AddCommGroup A] {m n : ℕ} [NeZero m] {a : A} {π : A → Q}
    {P : Perm A} {p : Perm Q}

lemma Cover.steps (h : Cover a π P p) (x : A) (k l : ℕ) :
    (P^l) (x+k • a) = (P^l) x + k • a := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ',Perm.mul_apply,ih,h.walk,Perm.mul_apply]

variable [Fintype Q]

lemma Cover.orbit (h : Cover a π P p) (f : Fibers a π m) (hn : n = Fintype.card Q)
    (hn3 : 3 ≤ n) (o : A) {u : Fin m} (hu : (P^n) o = o + rung f.size u) (x : A) :
    (P^n) x = x + rung f.size u := by
  obtain ⟨L,_,e,_⟩ := h.build f hn hn3 o hu
  obtain ⟨i,hi,j,rfl⟩ := L.onto x
  rw [e]
  change (P^n) ((P^i) o + j.val • a) = (P^i) o + j.val • a + u.val • a
  rw [h.steps,← Perm.mul_apply,←pow_add,add_comm n i,pow_add,Perm.mul_apply,hu]
  rw [show rung f.size u = u.val • a from rfl,h.steps,add_right_comm]

end LiftSix
namespace LiftSix
open Equiv
open scoped Fin.CommRing
variable {A Q : Type} [AddCommGroup A] {m n : ℕ} [NeZero m] {a : A} {π : A → Q}
    {B C : Perm A} {L : Board a π B n m} {R : Board a π C n m}
    {x y z : ℕ}

lemma Board.iter (L : Board a π B n m) (i : ℕ) (j : Fin m) (k : ℕ) :
    L.pos i (j + k) = L.pos i j + k • a := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ,←add_assoc,←L.up,ih,succ_nsmul,add_assoc]

lemma Board.progress (L : Board a π B n m) (i : ℕ) (j : Fin m) :
    L.pos i j = L.pos i 0 + j.val • a := by
  simpa only [zero_add,Fin.cast_val_eq_self] using L.iter i 0 j.val

end LiftSix
namespace LiftSix
open Equiv HamDecomp SimpleGraph Finset GridAux
open Classical
noncomputable section
variable {V : Type}

def ind (p : Prop) : ℕ := if p then 1 else 0

def near (d : Fin 3 → Perm V) (x : V) (z : Fin 3 × Bool) :=
  if z.2 then d z.1 x else (d z.1)⁻¹ x

def ink (d : Fin 3 → Perm V) (k : Fin 3 → V → Fin 3) (x : V) (z : Fin 3 × Bool) :=
  k z.1 (if z.2 then x else (d z.1)⁻¹ x)

theorem color [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (d : Fin 3 → Perm V) (k : Fin 3 → V → Fin 3)
    (cov : ∀ x y, G.Adj x y ↔ ∃ i, y=d i x ∨ x=d i y)
    (inj : ∀ i j x, d i x = d j x → i=j)
    (back : ∀ i j x, d i (d j x) ≠ x)
    (deg : ∀ x i, ∑ j, (ind (k j x = i) + ind (k j ((d j)⁻¹ x) = i)) = 2)
    (conn : ∀ i (f : V → ℤ), (∀ j x, k j x=i → f x=f (d j x)) → ∀ x y, f x=f y) :
    PermDecomp G 3 := by
  have hn (x : V) : Function.Injective (near d x) := by
    rintro ⟨i,_|_⟩ ⟨j,_|_⟩ e <;> simp only [near,Bool.false_eq_true,ite_false,ite_true] at e
    · have ei := inj i j ((d i)⁻¹ x) (by rw [show d i ((d i)⁻¹ x) = x by simp]; rw [e]; simp)
      rw [ei]
    · exact (back i j x (by rw [←e]; simp)).elim
    · exact (back j i x (by rw [e]; simp)).elim
    rw [inj i j x e]
  let R (i : Fin 3) (x y : V) := ∃ z, y=near d x z ∧ ink d k x z=i
  have rc (i) (x y : V) :
      R i x y ↔ ∃ j, (y=d j x ∧ k j x=i) ∨ (x=d j y ∧ k j y=i) := by
    constructor
    · rintro ⟨⟨j,_|_⟩,rfl,e⟩
      · exact ⟨j,.inr ⟨(by simp [near]),e⟩⟩
      · exact ⟨j,.inl ⟨rfl,e⟩⟩
    rintro ⟨j,⟨rfl,h⟩|⟨rfl,h⟩⟩
    · exact ⟨(j,true),rfl,h⟩
    exact ⟨(j,false),by simp [near],by simp [ink,h]⟩
  have all (x y : V) : G.Adj x y ↔ ∃ i, R i x y := by
    simp only [cov,rc]
    grind
  let H (i : Fin 3) : SimpleGraph V :=
    { Adj := R i
      symm := ⟨by intro x y; simp only [rc]; grind⟩
      loopless := ⟨fun x h => ((all x x).mpr ⟨i,h⟩).ne rfl⟩ }
  apply factorDecomp H _ _ all
  · intro i j hij x y hi hj
    obtain ⟨z,rfl,hz⟩ := hi
    obtain ⟨w,hw,q⟩ := hj
    exact hij (hz.symm.trans ((congrArg (ink d k x) (hn x hw)).trans q))
  · intro i
    apply int_connected
    intro f hf
    exact conn i f (fun j x h => hf _ _ ((rc i x _).mpr ⟨j,.inl ⟨rfl,h⟩⟩))
  · intro i x
    let t := univ.filter (fun z => ink d k x z=i)
    have hc : t.card = 2 := by
      unfold t
      rw [Finset.card_filter,Fintype.sum_prod_type]
      simp only [Fintype.sum_bool,ink,ite_true,Bool.false_eq_true,ite_false]
      have e := deg x i
      unfold ind at e
      convert e using 3 <;> congr 1
    obtain ⟨u,v,ne,e⟩ := Finset.card_eq_two.mp hc
    refine ⟨near d x u,near d x v,(hn x).ne ne,?_⟩
    intro y
    have h (z) : ink d k x z=i ↔ z=u ∨ z=v := by
      have : z ∈ t ↔ z=u ∨ z=v := by simp [e]
      simpa [t] using this
    change (∃ z, y=near d x z ∧ ink d k x z=i) ↔ _
    simp only [h]
    grind
variable {A Q : Type} [AddCommGroup A] {a : A} {B C : Perm A}
    {G : SimpleGraph A} {π : A → Q} {p q : Perm Q}

def Paid (a : A) (B : Perm A) (D T : A → Prop) : Prop :=
  ∀ x, ind (T x) + ind (T (x-a)) = ind (D x) + ind (D (B⁻¹ x))

def Whole (a : A) (B : Perm A) (D T : A → Prop) : Prop :=
  ∀ f : A → ℤ, (∀ x, ¬ D x → f x=f (B x)) → (∀ x, T x → f x=f (x+a)) →
    ∀ x y, f x=f y

def tint (r s : Prop) : Fin 3 := if r then 1 else if s then 2 else 0
def hide (i : Fin 3) (r : Prop) : Fin 3 := if r then 0 else i

lemma charges {r s : Prop} (d : r → ¬ s) :
    ind (tint r s=0) + ind r + ind s = 1 ∧
    ind (tint r s=1) = ind r ∧ ind (tint r s=2) = ind s := by
  by_cases h : r
  · simp [tint,ind,h,d h]
  by_cases k : s <;> simp [tint,ind,h,k]

lemma prices (r : Prop) :
    ind (hide 1 r=0)=ind r ∧ ind (hide 2 r=0)=ind r ∧
    ind (hide 1 r=1)+ind r=1 ∧ ind (hide 2 r=2)+ind r=1 ∧
    ind (hide 1 r=2)=0 ∧ ind (hide 2 r=1)=0 := by
  by_cases h : r <;> simp [hide,ind,h]

theorem exchange [Fintype A] [Fintype Q] (w : Frame a B C G)
    (l : Cover a π B p) (r : Cover a π C q) (hq : 4 ≤ Fintype.card Q)
    (hc : ∀ x, π (x+a) = π x) (ht : ∀ x, x+a+a ≠ x)
    (D E T U : A → Prop) (dt : Paid a B D T) (eu : Paid a C E U)
    (dis : ∀ x, T x → ¬ U x) (bl : Whole a B D T) (gr : Whole a C E U)
    (red : ∀ f : A → ℤ, (∀ x, ¬T x → ¬U x → f x=f (x+a)) →
      (∀ x, D x → f x=f (B x)) → (∀ x, E x → f x=f (C x)) → ∀ x y, f x=f y) :
    PermDecomp G 3 := by
  let d : Fin 3 → Perm A := ![Equiv.addRight a,B,C]
  let k : Fin 3 → A → Fin 3 := ![fun x => tint (T x) (U x),fun x => hide 1 (D x),fun x => hide 2 (E x)]
  apply color d k
  · intro x y
    rw [w.adj]
    constructor
    · rintro (e|e|e|e|e|e)
      · exact ⟨0,.inl e⟩
      · exact ⟨0,.inr e⟩
      · exact ⟨1,.inl e⟩
      · exact ⟨1,.inr e⟩
      · exact ⟨2,.inl e⟩
      · exact ⟨2,.inr e⟩
    rintro ⟨j,h⟩
    fin_cases j <;> simp [d] at h <;> tauto
  · intro i j x e
    have n := l.fresh hq x
    have z := r.fresh hq x
    have t := w.sep x
    fin_cases i <;> fin_cases j <;> simp [d] at e ⊢ <;> grind
  · intro i j x
    have n := l.fresh hq x
    have z := r.fresh hq x
    have n' := l.fresh hq (x+a)
    have z' := r.fresh hq (x+a)
    have hb : C (B x) ≠ x := fun e => (w.sep x).2 (C.eq_symm_apply.mpr e)
    have hb' : B (C x) ≠ x := fun e => (w.swap.sep x).2 (B.eq_symm_apply.mpr e)
    fin_cases i <;> fin_cases j <;> simp [d] <;> grind
  · intro x i
    have h1 := charges (dis x)
    have h2 := charges (dis (x-a))
    have h3 := prices (D x)
    have h4 := prices (D (B⁻¹ x))
    have h5 := prices (E x)
    have h6 := prices (E (C⁻¹ x))
    have hd := dt x
    have he := eu x
    rw [Fin.sum_univ_three]
    rw [show (d 0)⁻¹ x=x-a by simp [d,sub_eq_add_neg]]
    change ind (tint (T x) (U x)=i) + ind (tint (T (x-a)) (U (x-a))=i) +
      (ind (hide 1 (D x)=i) + ind (hide 1 (D (B⁻¹ x))=i)) +
      (ind (hide 2 (E x)=i) + ind (hide 2 (E (C⁻¹ x))=i)) = 2
    rcases (show i=0 ∨ i=1 ∨ i=2 from by omega) with rfl|rfl|rfl <;> omega
  · intro i f h
    fin_cases i
    · exact red f (fun x ht hu => h 0 x (by simp [k,tint,ht,hu]))
        (fun x h' => h 1 x (by simp [k,hide,h'])) (fun x h' => h 2 x (by simp [k,hide,h']))
    · exact bl f (fun x h' => h 1 x (by simp [k,hide,h']))
        (fun x h' => h 0 x (by simp [k,tint,h']))
    · exact gr f (fun x h' => h 2 x (by simp [k,hide,h']))
        (fun x h' => h 0 x (by simp [k,tint,h',show ¬T x from fun t => dis x t h']))

variable {m n : ℕ} [NeZero m]

structure Stripe (a : A) (B : Perm A) (s : A → Prop) : Prop where
  flip : ∀ x, s (x+a) ↔ ¬ s x
  flat : ∀ x, s (B x) ↔ s x

variable {s r : A → Prop} {X Y : Q}

lemma Stripe.mul (h : Stripe a B s) {x : A} (hx : s x) (k : ℕ) : s (x+k • a) ↔ Even k := by
  induction k with
  | zero => simp [hx]
  | succ k ih =>
    rw [succ_nsmul,←add_assoc,h.flip,ih,Nat.even_iff,Nat.even_iff]
    omega

structure Gate (a : A) (π : A → Q) (B : Perm A) (s : A → Prop) (X Y : Q) : Prop where
  strip : Stripe a B s
  fixed : ∀ x, π (x+a) = π x
  step : ∀ x, π x=X ↔ π (B x)=Y
  diff : X ≠ Y

def bar (π : A → Q) (s : A → Prop) (X Y : Q) (x : A) :=
  (π x=X ∧ ¬s x) ∨ (π x=Y ∧ s x)

lemma Gate.paid (g : Gate a π B s X Y) : Paid a B (fun x => π x=X) (bar π s X Y) := by
  intro x
  have v : π (x-a) = π x := by simpa using (g.fixed (x-a)).symm
  have z : s (x-a) ↔ ¬ s x := by
    have hy : s x ↔ ¬ s (x-a) := by simpa using g.strip.flip (x-a)
    tauto
  have e : π (B⁻¹ x)=X ↔ π x=Y := by simpa using g.step (B⁻¹ x)
  have d := g.diff
  simp only [ind,bar,v,z,e]
  split_ifs <;> grind

lemma Fibers.uniform (f : Fibers a π m) {g : A → ℤ}
    (h : ∀ x, g x=g (x+a)) {x y : A} (e : π x = π y) : g x=g y := by
  obtain ⟨j,hj⟩ := f.reach x y e
  have aux (k : ℕ) : g x = g (x+k • a) := by
    induction k with
    | zero => simp
    | succ k ih => rw [succ_nsmul,←add_assoc,←h,←ih]
  rw [←hj]
  exact aux j.val

lemma Gate.whole [Fintype Q] (g : Gate a π B s X Y) (f : Fibers a π m)
    (b : Cover a π B p) : Whole a B (fun x => π x=X) (bar π s X Y) := by
  intro F leg cap
  have py : p X = Y := by
    obtain ⟨x,hx⟩ := f.onto X
    rw [← hx,←b.proj]
    exact (g.step x).mp hx
  let u := (Finset.univ : Finset Q)
  have ht : p.IsCycleOn (u : Set Q) := circ b.cyc
  have hu : Y ∈ u := mem_univ _
  have hc : 0 < u.card := card_pos.mpr ⟨_,hu⟩
  have endp : (p^(u.card-1)) Y = X := by
    apply p.injective
    rw [←Perm.mul_apply,←pow_succ',Nat.sub_add_cancel hc,ht.pow_card_apply hu,py]
  have path (x : A) (hx : π x=Y) (i : ℕ) (hi : i < u.card) : F x=F ((B^i) x) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',Perm.mul_apply]
      apply (ih (by omega)).trans
      apply leg
      intro e
      rw [b.project,hx,← endp] at e
      have : i=u.card-1 := ht.injOn_pow_apply hu
        (show i ∈ Set.Iio u.card from by change i < u.card; omega)
        (show u.card-1 ∈ Set.Iio u.card from by change u.card-1 < u.card; omega) e
      omega
  have rise (x : A) (hx : π x=Y) : F x=F (x+a) := by
    by_cases hs : s x
    · exact cap _ (.inr ⟨hx,hs⟩)
    have ns (i : ℕ) : ¬ s ((B^i) x) := by
      induction i with
      | zero => simpa
      | succ i ih => rw [pow_succ',Perm.mul_apply,g.strip.flat]; exact ih
    have h₁ := path x hx (u.card-1) (by omega)
    have h₂ := path (x+a) ((g.fixed x).trans hx) (u.card-1) (by omega)
    have z (i : ℕ) : (B^i) (x+a)=(B^i) x+a := by
      simpa using b.steps x 1 i
    rw [h₁,h₂,z]
    exact cap _ (.inl ⟨by rw [b.project,hx,endp],ns _⟩)
  obtain ⟨w,hw⟩ := f.onto Y
  have same (x : A) : F x=F w := by
    obtain ⟨i,hi,he⟩ := ht.exists_pow_eq hu (mem_univ (π x))
    have e : π ((B^i) w) = π x := by rw [b.project,hw,he]
    obtain ⟨j,hj⟩ := f.reach _ _ e
    have k : F w = F (w+rung f.size j) := by
      suffices aux : ∀ l : ℕ, F w = F (w+l • a) from aux j.val
      intro l
      induction l with
      | zero => simp
      | succ l ih =>
        rw [succ_nsmul,←add_assoc]
        apply ih.trans
        apply rise
        rw [←hw,f.eq,sub_eq_neg_add]
        simp [add_comm]
    have h := path (w+rung f.size j) ((f.keep w j).trans hw) i hi
    change F _ = F ((B^i) (w+j.val • a)) at h
    rw [b.steps] at h
    rw [←hj]
    exact (k.trans h).symm
  intro x y
  rw [same x,same y]
def lost (a : A) (D M : A → Prop) (x : A) := D x ∨ M x ∨ M (x-a)
def used (B : Perm A) (T M : A → Prop) (x : A) := T x ∨ M x ∨ M (B⁻¹ x)

lemma ind_union {r s t : Prop} (h : r → ¬s ∧ ¬t) (w : s → ¬t) :
    ind (r ∨ s ∨ t) = ind r + ind s + ind t := by
  unfold ind
  split_ifs <;> grind

lemma add_marks {D T M : A → Prop} (h : Paid a B D T)
    (b : ∀ x, B (x+a) = B x+a)
    (hd : ∀ x, M x → ¬D x ∧ ¬D (x+a) ∧ ¬M (x+a))
    (ht : ∀ x, M x → ¬T x ∧ ¬T (B x) ∧ ¬M (B x)) :
    Paid a B (lost a D M) (used B T M) := by
  have l (x) : ind (lost a D M x)=ind (D x)+ind (M x)+ind (M (x-a)) := by
    refine ind_union (fun dx => ⟨fun m => (hd x m).1 dx,fun m => (hd _ m).2.1 ?_⟩)
      (fun m n => (hd _ n).2.2 ?_) <;> simpa
  have u (x) : ind (used B T M x)=ind (T x)+ind (M x)+ind (M (B⁻¹ x)) := by
    refine ind_union (fun tx => ⟨fun m => (ht x m).1 tx,fun m => (ht _ m).2.1 ?_⟩)
      (fun m n => (ht _ n).2.2 ?_) <;> simpa
  have e (x) : B⁻¹ (x-a) = B⁻¹ x-a := by
    rw [eq_sub_iff_add_eq]
    apply B.injective
    rw [b]
    simp
  intro x
  have he := h x
  rw [l,l,u,u,e]
  omega

open scoped Fin.CommRing

lemma no_one_jump (v : Vec m) (k : Fin m) (h : ∀ j, j ≠ k → v j=v (j+1)) (j : Fin m) :
    v j=v (j+1) := by
  by_cases e : j=k
  · subst j
    have z : (∑ l : Fin m, (v l-v (l+1)))=0 := by
      rw [sum_sub_distrib,sub_eq_zero]
      exact (Equiv.sum_comp (Equiv.addRight 1) v).symm
    rw [sum_eq_single k] at z
    · exact sub_eq_zero.mp z
    · exact fun j _ hj => sub_eq_zero.mpr (h j hj)
    · simp
  exact h j e

lemma const_vec {v : Vec m} (h : ∀ j : Fin m, j.val+1 < m → v j=v (j+1)) :
    Uniform v (v 0) := by
  intro j
  cases m with
  | zero => exact (Fin.elim0 j)
  | succ n =>
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih =>
      have hj : j.castSucc+1=j.succ := by
        ext
        simp
      rw [←hj,←h _ (by simp),ih]
  
lemma Stripe.inverse (h : Stripe a B s) : Stripe a B⁻¹ s :=
  ⟨h.flip,fun x => by simpa using (h.flat (B⁻¹ x)).symm⟩

lemma Cover.inverse (b : Cover a π B p) : Cover a π B⁻¹ p⁻¹ := by
  refine ⟨b.cyc.inv,fun x => ?_,fun x => ?_⟩
  · apply p.injective
    rw [←b.proj]
    simp
  apply B.injective
  rw [b.step]
  simp

lemma Frame.rev (w : Frame a B C G) : Frame a B⁻¹ C G := by
  constructor
  · intro x
    constructor
    · intro e
      exact (w.swap.sep x).2 e.symm
    · intro e
      have y : B (B⁻¹ x) = C (B⁻¹ x) := by rw [show C (B⁻¹ x)=x by rw [e]; simp]; simp
      exact (w.sep _).1 y
  intro x y
  have e1 : y=B⁻¹ x ↔ x=B y := by rw [eq_comm]; exact B.symm_apply_eq
  have e2 : x=B⁻¹ y ↔ y=B x := by rw [eq_comm]; exact B.symm_apply_eq
  rw [w.adj,e1,e2]
  tauto

lemma Stripe.move (h : Stripe a B s) (x : A) (i : ℕ) : s ((B^i) x) ↔ s x := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ',Perm.mul_apply,h.flat,ih]

lemma Stripe.compare (h : Stripe a B s) (k : Stripe a C r) (fib : Fibers a π m)
    {x y : A} (e : π x=π y) (hx : s x) (hy : s y) : r x ↔ r y := by
  obtain ⟨j,eq⟩ := fib.reach _ _ e
  rw [←eq,show rung fib.size j=j.val • a from rfl] at hy ⊢
  obtain ⟨u,hu⟩ := (h.mul hx j.val).mp hy
  rw [hu]
  clear hu
  induction u with
  | zero => simp
  | succ u ih =>
    rw [show u+1+(u+1)=u+u+1+1 by omega,succ_nsmul,←add_assoc,k.flip,succ_nsmul,
      ←add_assoc,k.flip,not_not,ih]

variable {D : Cuts n m} {L : Board a π B n m} {f : A → ℤ}
    {i k : ℕ} {j : Fin m}
def jump (a : A) (f : A → ℤ) (x : A) : ℤ := f (x+a) - f x

structure Rule (D : Cuts n m) (L : Board a π B n m) (f : A → ℤ) : Prop where
  lo : ∀ x, D.atPoint L x → f x = f (B x)
  hi : ∀ x, D.atPoint L x → f (x+a) = f (B x+a)
  sep : ∀ x, D.atPoint L x → ¬ D.atPoint L (B x)

def Fan (n i : ℕ) : Prop := i+2=n ∨ i+1=n

def opposite (n i : ℕ) := if i+2=n then n else n-2

lemma Rule.low (h : Rule D L f) (u : D.mark i j) :
    f (L.pos i j) = f (L.pos (i+1) j) := by
  rw [←L.along]
  exact h.lo _ ⟨i,j,u,rfl⟩

lemma Rule.high (h : Rule D L f) (u : D.mark i j) :
    f (L.pos i (j+1)) = f (L.pos (i+1) (j+1)) := by
  rw [←L.up,←L.up,←L.along]
  exact h.hi _ ⟨i,j,u,rfl⟩

lemma Rule.flat (h : Rule D L f) (h1 : 0 < j.val) (h2 : j.val+1 < D.d) :
    f (L.pos (n-2) j) = f (L.pos (n-1) j) ∧
    f (L.pos (n-1) j) = f (L.pos n j) := by
  have := L.three
  have e1 : n-2+1=n-1 := by omega
  have e2 : n-1+1=n := by omega
  have j0 : j ≠ 0 := by intro e; subst j; simp at h1
  have v := Fin.val_sub_one_of_ne_zero j0
  by_cases hj : Even j.val
  · have l : D.mark (n-2) j := Or.inr (.inl ⟨by omega,h2,hj⟩)
    have r : D.mark (n-1) (j-1) := by
      rw [Nat.even_iff] at hj
      exact Or.inr (.inr ⟨e2,by omega, Nat.odd_iff.mpr (by omega)⟩)
    simpa only [e1,e2,sub_add_cancel] using And.intro (h.low l) (h.high r)
  · rw [Nat.even_iff] at hj
    have l : D.mark (n-2) (j-1) :=
      Or.inr (.inl ⟨by omega,by omega,Nat.even_iff.mpr (by omega)⟩)
    have r : D.mark (n-1) j := Or.inr (.inr ⟨e2,h2,Nat.odd_iff.mpr (by omega)⟩)
    simpa only [e1,e2,sub_add_cancel] using And.intro (h.high l) (h.low r)

lemma Rule.middle (h : Rule D L f) (hi : Fan n i) (h1 : 0 < j.val) (h2 : j.val+2 < D.d) :
    jump a f (L.pos i j) = jump a f (L.pos (opposite n i) j) := by
  have := L.width
  have := D.dmax
  have v : (j+1).val = j.val+1 := by
    rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < m by omega),
      Nat.mod_eq_of_lt (by omega)]
  obtain ⟨e1,e2⟩ := h.flat h1 (by omega)
  obtain ⟨e3,e4⟩ := h.flat (j:=j+1) (by omega) (by omega)
  rw [jump,jump,L.up,L.up,opposite]
  rcases hi with hi|hi
  · rw [ite_eq_left hi,show i=n-2 by omega,e1,e2,e3,e4]
  · rw [ite_eq_right (show i+2 ≠ n by omega),show i=n-1 by omega,e1,e3]

lemma fan_mark (hi : Fan n i) (u : D.mark i j) :
    j.val+1 < D.d ∧ ((i+2=n ∧ j.val % 2=0) ∨ (i+1=n ∧ j.val % 2=1)) := by
  rcases u with u|⟨e,v,p⟩|⟨e,v,p⟩
  · have := Cuts.pre_lt u
    unfold Fan at hi
    omega
  · exact ⟨v,Or.inl ⟨e,Nat.even_iff.mp p⟩⟩
  · exact ⟨v,Or.inr ⟨e,Nat.odd_iff.mp p⟩⟩

lemma fan_end {r : Fin m} (hi : Fan n i) (u : D.mark i j) (w : D.mark i r)
    (h1 : ¬(0 < j.val ∧ j.val+2 < D.d)) (h2 : ¬(0 < r.val ∧ r.val+2 < D.d)) :
    r=j := by
  have hj := fan_mark hi u
  have hr := fan_mark hi w
  have := Nat.odd_iff.mp D.odd
  apply Fin.ext
  omega

variable {t : ℕ}

def stepAt (t k : ℕ) := if k+1<t then k+1 else k+2

lemma jump_up (t : ℕ) : StrictMono (stepAt t) := by
  intro i j h
  unfold stepAt
  split_ifs <;> omega

structure Pace (D : Cuts n m) (t : ℕ) : Prop where
  big : 5 ≤ n
  odd : Odd n
  lo : 0 < t
  hi : t+2<n
  list : D.u=(List.range (n-4)).map (stepAt t)
  sign : D.sign=true

lemma Pace.sz (h : Pace D t) : D.u.length=n-4 := by simp [h.list]
lemma Pace.atK (h : Pace D t) (k) (hk : k<D.u.length) : D.u[k]=stepAt t k := by
  simp [h.list]

lemma Pace.missing (h : Pace D t) {i : ℕ} (hi : i+2<n) :
    i ∈ D.u ↔ i≠0 ∧ i≠t := by
  rw [h.list,List.mem_map]
  simp only [List.mem_range]
  constructor
  · rintro ⟨k,_,rfl⟩
    unfold stepAt; split <;> omega
  intro he
  have := h.lo
  by_cases lo : i<t
  · exact ⟨i-1,by have := h.hi;omega,by unfold stepAt;split <;> omega⟩
  exact ⟨i-2,by omega,by unfold stepAt;split <;> omega⟩

lemma Pace.level (h : Pace D t) (k : ℕ) : (D.level k : Fin m) = if Even k then -1 else 0 := by
  have o : ¬Even D.u.length := by
    rw [Nat.even_iff,h.sz]
    have := Nat.odd_iff.mp h.odd
    have := h.big;omega
  by_cases he : Even k <;> simp [Cuts.level,o,h.sign,he]

lemma Pace.none (h : Pace D t) {i : ℕ} (e : i=0 ∨ i=t) (j : Fin m) : ¬D.mark i j := by
  have lo := h.hi
  have sz := h.big
  rintro (⟨k,hk,rfl,_⟩|h|h)
  · rw [h.atK k hk] at e
    unfold stepAt at e; split at e <;> omega
  · omega
  · omega

lemma Pace.good (h : Pace D t) (law : LowLaw L.twist D.d) : Fits D L := by
  refine ⟨law,?_⟩
  rintro _ _ u rfl
  exact (h.none (.inl rfl) _ (.inl u)).elim

lemma make_pace (_L : Board a π B n m) (hn : 5 ≤ n) (ho : Odd n)
    (lo : 0<t) (hi : t+2<n) {d} (hd : 3 ≤ d) (dm : d≤ m) (od : Odd d) :
    ∃ D : Cuts n m, D.d=d ∧ Pace D t := by
  let u := (List.range (n-4)).map (stepAt t)
  have mono : u.Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact (List.pairwise_lt_range).imp (fun h => jump_up _ h)
  have short : ∀ i ∈ u, i+2<n := by
    intro i h
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
    rw [List.mem_range] at hk
    unfold stepAt; split <;> omega
  exact ⟨⟨d,hd,dm,od,u,mono,short,true⟩,rfl,⟨hn,ho,lo,hi,rfl,rfl⟩⟩

structure Junction (D : Cuts n m) (L : Board a π B n m) (C : Perm A)
    (r : A → Prop) (t : ℕ) : Prop where
  pace : Pace D t
  fits : Fits D L
  gate : Gate a π C r (L.col 0) (L.col t)
  top : ¬r (L.pos n 0)
  cross : r (L.pos t 0) ↔ Even t

lemma Junction.clear (h : Junction D L C r t) (x : A) (hh : D.hit L x) :
    ¬ bar π r (L.col 0) (L.col t) x := by
  have mn := L.width
  have o := h.pace.lo
  have u := h.pace.hi
  have nf (i : ℕ) (hi : i<n) (j : Fin m) (ne : i≠0) (nt : i≠t) :
      ¬bar π r (L.col 0) (L.col t) (L.pos i j) := by
    have s : L.col i ≠ L.col 0 := fun e => ne (L.inj _ _ hi (by omega) e)
    have w : L.col i ≠ L.col t := fun e => nt (L.inj _ _ hi (by omega) e)
    simp [bar,L.proj,s,w]
  obtain ⟨i,j,v,e⟩ := hh
  have lt := Cuts.lt v
  rcases e with rfl|rfl
  · exact nf _ lt _ (fun e => h.pace.none (.inl e) _ v) (fun e => h.pace.none (.inr e) _ v)
  by_cases n1 : i+1=n
  · have oj : Odd j.val := by
      rcases v with v|v|v
      · have := Cuts.pre_lt v;omega
      · omega
      exact v.2.2
    have rn : r (L.pos n j) := by
      have g : Stripe a C (fun y => ¬r y) := ⟨fun y => not_congr (h.gate.strip.flip y),
        fun y => not_congr (h.gate.strip.flat y)⟩
      by_contra ne
      rw [L.progress] at ne
      exact (Nat.not_even_iff_odd.mpr oj) ((g.mul h.top j.val).mp ne)
    rw [n1]
    simp [bar,L.proj,L.same,rn,h.gate.diff]
  by_cases z : i+1=t
  · have lv : j = if Even t then -1 else 0 := by
      rcases v with ⟨k,hk,e,rfl⟩|v|v
      · rw [h.pace.atK k hk] at e
        rw [h.pace.level]
        unfold stepAt at e
        split at e
        · have he : Even k ↔ Even t := by rw [Nat.even_iff,Nat.even_iff];omega
          simp only [he]
        omega
      · omega
      · omega
    have nr : ¬r (L.pos t j) := by
      rw [lv]
      split
      next he =>
        intro bad
        have f := h.gate.strip.flip (L.pos t (-1))
        rw [L.up,neg_add_cancel] at f
        exact (f.mp (h.cross.mpr he)) bad
      next he => exact fun bad => he (h.cross.mp bad)
    rw [z]
    simp [bar,L.proj,nr,h.gate.diff.symm]
  exact nf _ (by omega) _ (by omega) z

def gift (D : Cuts n m) (L : Board a π B n m) (x : A) := D.atPoint L x ∨ D.atPoint L (B⁻¹ x)
def sent (D : Cuts n m) (L : Board a π B n m) (x : A) := D.atPoint L x ∨ D.atPoint L (x-a)

lemma Junction.bill (h : Junction D L C r t) : Paid a B (sent D L) (gift D L) := by
  have pay : Paid a B (fun _ => False) (fun _ => False) := fun _ => rfl
  have u := add_marks (M:=D.atPoint L) pay L.comm
    (fun x hx => ⟨id,id,D.vertical_free L x hx⟩) (fun x hx => ⟨id,id,h.fits.same_free x hx⟩)
  simpa only [Paid,lost,used,false_or,sent,gift] using u

lemma almost (v : Vec m) (h : ∀ i j, v i ≠ v (i+1) → v j ≠ v (j+1) → i=j) :
    ∀ j, v j=v (j+1) := by
  by_cases e : ∀ j, v j=v (j+1)
  · exact e
  push Not at e
  obtain ⟨i,hi⟩ := e
  apply no_one_jump v i
  exact fun j hj => by_contra (fun hn => hj (h j i hn hi))

lemma Junction.red (h : Junction D L C r t) (c : Cover a π C q)
    (F : A → ℤ)
    (stay : ∀ x, ¬ gift D L x → ¬ bar π r (L.col 0) (L.col t) x → F x = F (x+a))
    (bl : ∀ x, sent D L x → F x = F (B x)) (gr : ∀ x, π x=L.col 0 → F x=F (C x)) :
    ∀ x y, F x=F y := by
  have small := h.pace.lo
  have big := h.pace.hi
  have five := h.pace.big
  have kn : n-1+1=n := by omega
  have ks : n-2+1=n-1 := by omega
  have z : Rule D L F := by
    refine ⟨fun x hx => bl _ (.inl hx),?_,h.fits.same_free⟩
    intro x hx
    rw [←L.comm]
    exact bl _ (.inr (by simpa))
  let V (i : ℕ) (j : Fin m) := F (L.pos i j)
  let flat (i : ℕ) (j : Fin m) := V i j=V i (j+1)
  have eq (i j) (u : D.mark i j) : flat i j ↔ flat (i+1) j := by
    unfold flat V
    rw [z.low u,z.high u]
  have jump0 (i j) : flat i j ↔ jump a F (L.pos i j)=0 := by
    rw [jump,L.up,sub_eq_zero,eq_comm]
  have no (i : ℕ) (j : Fin m) (hi : i<n) (hi' : i≠0) (ht : i≠t) :
      ¬bar π r (L.col 0) (L.col t) (L.pos i j) := by
    have x0 : L.col i ≠ L.col 0 := fun e => hi' (L.inj _ _ hi (by omega) e)
    have xt : L.col i ≠ L.col t := fun e => ht (L.inj _ _ hi (by omega) e)
    simp [bar,L.proj,x0,xt]
  have leak (i : ℕ) (hi : i<n) (j : Fin m)
      (v : ¬bar π r (L.col 0) (L.col t) (L.pos (i+1) j))
      (u : ¬D.atPoint L (L.pos (i+1) j))
      (ne : ¬ flat (i+1) j) : D.mark i j := by
    by_contra bad
    apply ne
    unfold flat V
    rw [←L.up]
    refine stay _ (fun q => q.elim u ?_) v
    rw [←L.along]
    have e : B⁻¹ (B (L.pos i j))=L.pos i j := by simp
    rw [e,Cuts.point_iff L D hi]
    exact bad
  have forward (i : ℕ) (hi : 0 < i) (ub : i+2≤n) (j : Fin m)
      (v : ¬bar π r (L.col 0) (L.col t) (L.pos i j)) (u : ¬D.mark i j) : flat i j := by
    induction i using Nat.strong_induction_on generalizing j with
    | ind i ih =>
      cases i with
      | zero => omega
      | succ i =>
        by_contra ne
        have a1 := leak i (by omega) j v (by rwa [Cuts.point_iff _ _ (by omega)]) ne
        have iz : i≠0 := fun e => h.pace.none (.inl e) _ a1
        have it : i≠t := fun e => h.pace.none (.inr e) _ a1
        apply ne
        apply (eq i j a1).mp
        have low (k) (nk : ¬flat i k) : D.pre i k := by
          have g : D.mark i k := by
            by_contra bad
            exact nk (ih i (by omega) (by omega) (by omega) k (no i k (by omega) iz it) bad)
          rcases g with w|w|w
          · exact w
          · omega
          · omega
        exact almost (V i) (fun l k a b => Cuts.pre_unique (low l a) (low k b)) j
  have done (i : ℕ) (hi : 0 < i) (ub : i+2<n) (it : i≠t) : ∀ j, flat i j := by
    apply almost (V i)
    have single (j) (e : ¬flat i j) : D.pre i j := by
      have v : D.mark i j := by
        by_contra bad
        exact e (forward i hi ub.le j (no i j (by omega) hi.ne' it) bad)
      rcases v with w|w|w
      · exact w
      · omega
      · omega
    exact fun l k a b => Cuts.pre_unique (single l a) (single k b)
  have jumpL (j) (ne : ¬flat (n-2) j) : D.mark (n-2) j := by
    by_contra bad
    exact ne (forward _ (by omega) (by omega) j (no _ _ (by omega) (by omega) (by omega)) bad)
  have jumpR (j) (ne : ¬flat n j) : D.mark (n-1) j := by
    let x := L.pos n j
    have px : π x=L.col 0 := (L.proj n j).trans L.same
    have cx := (h.gate.step x).mp px
    have nx : F x ≠ F (x+a) := by
      change F (L.pos n j) ≠ F (L.pos n j+a)
      rw [L.up]
      exact ne
    have clear : r x := by
      by_contra bad
      have noC : ¬bar π r (L.col 0) (L.col t) (C x) := by
        simp [bar,cx,h.gate.diff.symm,h.gate.strip.flat,bad]
      obtain ⟨i,hi,k,ek⟩ := L.onto (C x)
      have ii := L.inj i t hi (by omega) ((L.proj i k).symm.trans ((congrArg π ek).trans cx))
      subst i
      apply nx
      rw [gr x px,gr _ ((L.col_step x).trans px),c.step,←ek,L.up]
      exact forward t small big.le k (ek.symm ▸ noC) (h.pace.none (.inr rfl) k)
    have free : ¬bar π r (L.col 0) (L.col t) x := by simp [bar,px,clear,h.gate.diff]
    have mz : ¬D.atPoint L x := by
      unfold x
      rw [L.seam,Cuts.point_iff _ _ (show 0<n by omega)]
      exact h.pace.none (.inl rfl) _
    exact leak (n-1) (by omega) j (by rwa [kn]) (by rwa [kn]) (by rwa [kn])
  have op (i) (fi : Fan n i) (j) (k : D.mark i j) (v : 0<j.val) (b : j.val+2<D.d) :
      flat i j := by
    rw [jump0,z.middle fi v b,←jump0]
    have u := fan_mark fi k
    unfold opposite
    split
    · by_contra bad
      have := fan_mark (show Fan n (n-1) from .inr kn) (jumpR j bad)
      omega
    by_contra bad
    have := fan_mark (show Fan n (n-2) from .inl (by omega)) (jumpL j bad)
    omega
  have fl : ∀ j, flat (n-2) j := by
    have hi : Fan n (n-2) := .inl (by omega)
    apply almost (V (n-2))
    intro l k a b
    exact fan_end hi (jumpL k b) (jumpL l a)
      (fun e => b (op _ hi k (jumpL _ b) e.1 e.2)) (fun e => a (op _ hi l (jumpL _ a) e.1 e.2))
  have fr : ∀ j, flat n j := by
    have hi : Fan n (n-1) := .inr kn
    have v (j) (nj : ¬flat n j) (e : 0<j.val ∧ j.val+2<D.d) : False := by
      have k := jumpR j nj
      have t := (eq _ _ k).mp (op _ hi _ k e.1 e.2)
      rw [kn] at t
      exact nj t
    exact almost (V n) fun l k a b => fan_end hi (jumpR k b) (jumpR l a) (v k b) (v l a)
  have fm : ∀ j, flat (n-1) j := by
    intro j
    by_cases k : D.mark (n-1) j
    · exact (eq _ _ k).mpr (by rw [kn];exact fr _)
    by_contra bad
    have mk := leak (n-2) (by omega) j
      (no _ _ (by omega) (by omega) (by omega))
      (by rw [ks,Cuts.point_iff _ _ (by omega)]; exact k) (by rwa [ks])
    have z := (eq _ _ mk).mp (fl j)
    rw [ks] at z
    exact bad z
  have row (x) (e : π x=L.col 0) : F x=V 0 0 := by
    have con := const_vec (v:=V n) (fun j _ => fr j)
    have ex (j) : V 0 j=V n 0 := by
      simpa only [V,L.seam,sub_add_cancel] using con (j-L.twist)
    obtain ⟨i,hi,k,rfl⟩ := L.onto x
    rw [L.proj] at e
    rw [L.inj _ _ hi (by omega) e]
    exact (ex k).trans (ex 0).symm
  have mid (j) : V t j=V 0 0 := by
    let x := C⁻¹ (L.pos t j)
    have ex : C x=L.pos t j := by simp [x]
    have e := (h.gate.step x).mpr (by rw [ex,L.proj])
    exact (show V t j=F x by unfold V; rw [gr _ e,ex]).trans (row _ e)
  have col (i : ℕ) (hi : i≤n) (j : Fin m) : V i j=V i 0 := by
    by_cases zero : i=0
    · subst i;exact row _ (L.proj _ _)
    by_cases it : i=t
    · subst i;exact (mid j).trans (mid 0).symm
    apply const_vec
    intro k _
    rcases (show i+2<n ∨ i=n-2 ∨ i=n-1 ∨ i=n by omega) with e|e|e|e
    · exact done _ (by omega) e it k
    · rw [e];exact fl k
    · rw [e];exact fm k
    rw [e];exact fr k
  have bridge (i : ℕ) (hi : i<n) (iz : i≠0) (it : i≠t) : V i 0=V (i+1) 0 := by
    have avail : ∃ j, D.mark i j := by
      have := D.dmin
      rcases (show i+2<n ∨ i+2=n ∨ i+1=n by omega) with a|a|a
      · obtain ⟨k,hk,e⟩ := List.mem_iff_getElem.mp ((h.pace.missing a).mpr ⟨iz,it⟩)
        exact ⟨_,.inl ⟨k,hk,e,rfl⟩⟩
      · exact ⟨0,.inr (.inl ⟨a,by simp;omega,by simp⟩)⟩
      exact ⟨1,.inr (.inr ⟨a,by rw [val_one L.width];omega,by rw [val_one L.width];decide⟩)⟩
    obtain ⟨j,hj⟩ := avail
    exact (col i hi.le j).symm.trans ((z.low hj).trans (col _ hi _))
  have all (i : ℕ) (hi : i≤n) : V i 0=V 0 0 := by
    induction hi using Nat.decreasingInduction with
    | self => exact row _ ((L.proj _ _).trans L.same)
    | of_succ i hi ih =>
      by_cases iz : i=0
      · rw [iz]
      by_cases it : i=t
      · rw [it];exact mid _
      exact (bridge i hi iz it).trans ih
  have uni (x : A) : F x=V 0 0 := by
    obtain ⟨i,hi,j,rfl⟩ := L.onto x
    exact (col _ hi.le j).trans (all _ hi.le)
  intro x y
  rw [uni x,uni y]

lemma Junction.solve [Fintype A] [Fintype Q] (h : Junction D L C r t)
    (fib : Fibers a π m) (w : Frame a B C G) (b : Cover a π B p) (c : Cover a π C q)
    (hn : n=Fintype.card Q) : PermDecomp G 3 := by
  have ht (x : A) : x+a+a ≠ x := by
    obtain ⟨i,hi,j,rfl⟩ := L.onto x
    rw [L.up,L.up]
    exact fun e => (three_ne L.width j).2.2 (L.rows _ e).symm
  refine exchange w b c (by have := h.pace.big;omega) L.col_step ht _ _ _ _ h.bill
    h.gate.paid (fun x hx => h.clear x ((Cuts.hit_iff _ _ _).mpr hx)) ?_ (h.gate.whole fib c) (h.red c)
  intro F stay cap
  refine h.fits.horizontal F (fun x u v => stay _ (by unfold sent;tauto))
    (fun x z => cap _ (.inl z)) (fun x z => cap _ (.inr ?_))
  simpa
omit [NeZero m] in
lemma even_fin_add {u v : Fin m} (h : Even m) : Even (u+v).val ↔ (Even u.val ↔ Even v.val) := by
  rw [Fin.val_add]
  have e := Nat.mod_add_div (u.val+v.val) m
  have he : Even (m*((u.val+v.val)/m)) := h.mul_right _
  rw [Nat.even_iff] at h he ⊢
  rw [Nat.even_iff,Nat.even_iff]
  omega

variable [Fintype Q]
lemma Cover.evenStripe (fib : Fibers a π m) (b : Cover a π B p)
    (hn : n=Fintype.card Q) (hn5 : 5 ≤ n) (hm : Even m) (u : Fin m)
    (e : (B^n) 0 = 0 + rung fib.size u) (he : Even u.val) :
    ∃ s, Stripe a B s := by
  obtain ⟨L,tw,po,_⟩ := b.build fib hn (by omega) 0 e
  let s := fun x => ∃ i<n, ∃ j, L.pos i j=x ∧ Even j.val
  have rule (i) (hi : i<n) (j) : s (L.pos i j) ↔ Even j.val := by
    constructor
    · rintro ⟨k,hk,l,el,g⟩
      rw [←(L.exact hk hi el).2]
      exact g
    exact fun h => ⟨i,hi,j,rfl,h⟩
  refine ⟨s,⟨?_,?_⟩⟩
  · intro x
    obtain ⟨i,hi,j,rfl⟩ := L.onto x
    have one : (1:Fin m).val=1 := by rw [Fin.val_one',Nat.mod_eq_of_lt (by have := fib.width; omega)]
    rw [L.up,rule i hi,rule i hi,even_fin_add hm,one]
    simp
  intro x
  obtain ⟨i,hi,j,rfl⟩ := L.onto x
  rw [L.along,rule i hi]
  rcases (show i+1 ≤ n from hi).eq_or_lt with k|k
  · rw [k,L.seam,tw,rule _ (by omega),even_fin_add hm]
    simp [he]
  exact rule _ k _

structure Alternates (a : A) (B : Perm A) (r : A → Prop) : Prop where
  flip : ∀ x, r (x+a) ↔ ¬r x
  step : ∀ x, r (B x) ↔ ¬r x

lemma Cover.alternate (fib : Fibers a π m) (b : Cover a π B p)
    (hn : n=Fintype.card Q) (hn5 : 5 ≤ n) (ho : Odd n) (hm : Even m) (u : Fin m)
    (e : (B^n) 0 = 0 + rung fib.size u) (he : Odd u.val) :
    ∃ s, Alternates a B s := by
  obtain ⟨L,tw,_,_⟩ := b.build fib hn (by omega) 0 e
  let s := fun x => ∃ i<n, ∃ j, L.pos i j=x ∧ (Even i ↔ Even j.val)
  have rule (i) (hi : i<n) (j) : s (L.pos i j) ↔ (Even i ↔ Even j.val) := by
    constructor
    · rintro ⟨k,hk,l,el,g⟩
      obtain ⟨rfl,rfl⟩ := L.exact hk hi el
      exact g
    exact fun h => ⟨i,hi,j,rfl,h⟩
  refine ⟨s,⟨?_,?_⟩⟩
  · intro x
    obtain ⟨i,hi,j,rfl⟩ := L.onto x
    have one : (1:Fin m).val=1 := by rw [Fin.val_one',Nat.mod_eq_of_lt (by have := fib.width; omega)]
    rw [L.up,rule i hi,rule i hi,even_fin_add hm,one]
    have nn : ¬ Even (1:ℕ) := by decide
    tauto
  intro x
  obtain ⟨i,hi,j,rfl⟩ := L.onto x
  rw [L.along,rule i hi]
  rcases (show i+1 ≤ n from hi).eq_or_lt with k|k
  · rw [k,L.seam,tw,rule _ (by omega),even_fin_add hm]
    have ei : Even i := by rw [Nat.even_iff];rw [Nat.odd_iff] at ho;omega
    have := Nat.not_even_iff_odd.mpr he
    have : Even (0:ℕ) := by simp
    tauto
  rw [rule _ k,Nat.even_add_one]
  tauto

omit [Fintype Q] [AddCommGroup A] in
lemma powers (f : A → Prop) (h : ∀ x, f (B x) ↔ ¬ f x) (x : A) (i : ℕ) :
    f ((B^i) x) ↔ (Even i ↔ f x) := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ',Perm.mul_apply,h,ih,Nat.even_add_one];tauto

omit [Fintype Q] in
lemma add_steps (f : A → Prop) (h : ∀ x, f (x+a) ↔ ¬f x) (x : A) (k : ℕ) :
    f (x+k • a) ↔ (Even k ↔ f x) := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul,←add_assoc,h,ih,Nat.even_add_one];tauto

omit [Fintype Q] in
lemma Stripe.pick (h : Stripe a C r) (g : Alternates a B s) (fib : Fibers a π m)
    (ho : Odd n) (e : ∀ x, π ((C^n) x)=π x) :
    ∃ x, s (C x) ↔ s x := by
  by_contra ne
  have toggle (x) : s (C x) ↔ ¬s x := by
    have : ¬(s (C x) ↔ s x) := fun t => ne ⟨x,t⟩
    tauto
  obtain ⟨j,hj⟩ := fib.reach _ _ (e 0).symm
  have re := h.move 0 n
  have se := powers s toggle 0 n
  rw [←hj,show rung fib.size j=j.val • a from rfl,add_steps r h.flip] at re
  rw [←hj,show rung fib.size j=j.val • a from rfl,add_steps s g.flip] at se
  have := Nat.not_even_iff_odd.mpr ho
  tauto

omit [Fintype Q] in
lemma Stripe.adjust (h : Stripe a C r) (o : A) : ∃ w, Stripe a C w ∧ w o := by
  by_cases b : r o
  · exact ⟨r,h,b⟩
  exact ⟨fun x => ¬r x,⟨fun x => not_congr (h.flip x),fun x => not_congr (h.flat x)⟩,b⟩

variable [Fintype A]

lemma bridge (w : Frame a B C G) (b : Cover a π B p) (c : Cover a π C q) (fib : Fibers a π m)
    (hn : n=Fintype.card Q) (hn5 : 5 ≤ n) (ho : Odd n)
    (g : Alternates a B s) (h : Stripe a C r)
    (o : A) (he : s (C o) ↔ s o) (ht : 0<t) (h2 : t+2<n) (e : (p^t) (π o)=q (π o))
    {u : Fin m} (orb : ∀ x, (B^n) x=x+rung fib.size u)
    {d : ℕ} (hd : 3 ≤ d) (dm : d ≤ m) (od : Odd d) (law : LowLaw u d) :
    PermDecomp G 3 := by
  obtain ⟨L,tw,pos,col⟩ := b.build fib hn (by omega) o (orb o)
  obtain ⟨D,eq,pace⟩ := make_pace L hn5 ho ht h2 hd dm od
  obtain ⟨R,st,hR⟩ := h.adjust o
  have bottom : L.col 0=π o := by simp [col]
  have last : L.col t=q (L.col 0) := by rw [bottom,col,e]
  have seam : Gate a π C R (L.col 0) (L.col t) := by
    refine ⟨st,L.col_step,fun x => ?_,fun e => ?_⟩
    · rw [c.proj,last,q.injective.eq_iff]
    have := L.inj _ _ (by omega) (by omega) e
    omega
  have link (x y : A) (hy : R y) (ev : s y ↔ s o) (i : ℕ)
      (tx : s x ↔ (Even i ↔ s o)) (py : π x=π y) : R x ↔ Even i := by
    obtain ⟨j,hj⟩ := fib.reach _ _ py.symm
    rw [←hj,show rung fib.size j=j.val • a from rfl,add_steps s g.flip] at tx
    rw [←hj,show rung fib.size j=j.val • a from rfl,st.mul hy]
    tauto
  have flag (i) : s (L.pos i 0) ↔ (Even i ↔ s o) := by
    simpa [pos] using powers s g.step o i
  have nt : ¬ R (L.pos n 0) := by
    have z := link _ o hR Iff.rfl n (flag n) (by rw [L.proj,L.same,bottom])
    exact fun a => Nat.not_even_iff_odd.mpr ho (z.mp a)
  have cr : R (L.pos t 0) ↔ Even t :=
    link _ (C o) ((st.flat _).mpr hR) he t (flag t) (by rw [L.proj,last,bottom,c.proj])
  have junc : Junction D L C R t := ⟨pace,pace.good (by rwa [tw,eq]),seam,nt,cr⟩
  exact junc.solve fib w b c hn
open AddSubgroup

lemma order_one {l : ℕ} [NeZero l] (_hm : 3 ≤ l) (i : Fin l) : i.val • (1:Fin l) = i := by
  rw [nsmul_one,Fin.cast_val_eq_self]
noncomputable def count {m : ℕ} [NeZero m] (u : Fin m) :=
  addOrderOf (QuotientAddGroup.mk' (zmultiples u) 1)

omit [Fintype A] [Fintype Q] in
lemma count_law (hm : 3 ≤ m) (u : Fin m) : LowLaw u (count u) ∧ count u ∣ m := by
  let K := zmultiples u
  let φ := QuotientAddGroup.mk' K
  constructor
  · intro j
    change j ∈ K ↔ addOrderOf (φ 1) ∣ j.val
    rw [addOrderOf_dvd_iff_nsmul_eq_zero,←map_nsmul,order_one hm,←AddMonoidHom.mem_ker]
    exact Iff.of_eq (by rw [show φ.ker = K from QuotientAddGroup.ker_mk' K])
  · apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    rw [←map_nsmul,nsmul_one,Fin.natCast_self,map_zero]


omit [Fintype A] [Fintype Q] in
lemma odd_turn (hm : 3 ≤ m) (em : Even m) {u : Fin m} (h : Odd (count u)) :
    Odd u.val := by
  obtain ⟨law,d⟩ := count_law hm u
  apply Nat.not_even_iff_odd.mp
  intro e
  have ht : count u < m := (Nat.le_of_dvd (NeZero.pos _) d).lt_of_ne
    (fun t => (Nat.not_even_iff_odd.mpr h) (t.symm ▸ em))
  let i : Fin m := ⟨count u,ht⟩
  obtain ⟨z,hz⟩ := mem_zmultiples_iff.mp ((law i).mpr (dvd_refl _))
  obtain ⟨k,hk⟩ := e
  have eu : u = (k:Fin m)+k := by
    rw [←Nat.cast_add,←hk,Fin.cast_val_eq_self]
  rw [eu,smul_add] at hz
  have hi : Even i.val := by rw [←hz,even_fin_add em]
  exact Nat.not_even_iff_odd.mpr h hi

theorem crossed (fib : Fibers a π m) (w : Frame a B C G) (b : Cover a π B p) (c : Cover a π C q)
    (hn : n=Fintype.card Q) (h5 : 5 ≤ n) (ho : Odd n) (em : Even m)
    {u v : Fin m} (hu : (B^n) 0=0+rung fib.size u) (hv : (C^n) 0=0+rung fib.size v)
    (od : Odd (count u)) (ge : 3 ≤ count u) (ev : Even (count v)) : PermDecomp G 3 := by
  obtain ⟨law,d⟩ := count_law fib.width u
  have dm := Nat.le_of_dvd (NeZero.pos m) d
  have e : Even v.val := even_iff_two_dvd.mpr
    ((even_iff_two_dvd.mp ev).trans (((count_law fib.width v).1 _).mp (mem_zmultiples _)))
  obtain ⟨s,g⟩ := b.alternate fib hn h5 ho em u hu (odd_turn fib.width em od)
  obtain ⟨r,h⟩ := c.evenStripe fib hn h5 em v hv e
  have orb := b.orbit fib hn (by omega) 0 hu
  obtain ⟨o,he⟩ := h.pick g fib ho (fun x => by
    rw [c.project,hn,←Finset.card_univ,(circ c.cyc).pow_card_apply (mem_univ _)])
  obtain ⟨t,ht,z⟩ := (circ b.cyc).exists_pow_eq (mem_univ (π o)) (mem_univ (q (π o)))
  rw [Finset.card_univ,←hn] at ht
  have pos : 0<t := by
    by_contra! neg
    rw [show t=0 by omega,pow_zero,Perm.one_apply,←c.proj] at z
    exact (c.fresh (by omega) o).1 z.symm
  by_cases lo : t+2<n
  · exact bridge w b c fib hn h5 ho g h o he pos lo z orb ge dm od law
  have inv : (p^(n-t)) (π (C o))=q⁻¹ (π (C o)) := by
    rw [c.proj,show q⁻¹ (q (π o))=π o by simp,←z,←Perm.mul_apply,←pow_add,
      Nat.sub_add_cancel ht.le,hn,←Finset.card_univ,(circ b.cyc).pow_card_apply (mem_univ _)]
  have hv' : s (C⁻¹ (C o)) ↔ s (C o) := by simpa using he.symm
  exact bridge w.swap.rev.swap b c.inverse fib hn h5 ho g h.inverse (C o) hv'
    (by omega) (by omega) inv orb ge dm od law

omit [Fintype A] in
lemma Cover.unit (h : Cover a π B p) (f : Fibers a π m) (_hn : n = Fintype.card Q)
    {u : Fin m} (hu : ∀ x, (B^n) x = x + rung f.size u)
    (hc : count u = 1) : B.IsCycleOn Set.univ := by
  apply all_cycle _ 0
  intro x
  obtain ⟨i,_,e⟩ := (circ h.cyc).exists_pow_eq (Finset.mem_univ (π 0)) (Finset.mem_univ (π x))
  obtain ⟨j,hj⟩ := f.reach _ _ ((h.project 0 i).trans e)
  have m : j ∈ zmultiples u := (count_law f.width u).1 j |>.mpr (by rw [hc]; exact one_dvd _)
  have ht : rung f.size j ∈ closure ({rung f.size u} : Set A) := by
    rw [←zmultiples_eq_closure,mem_zmultiples_iff]
    obtain ⟨k,hk⟩ := mem_zmultiples_iff.mp m
    exact ⟨k,by rw [←map_zsmul,hk]⟩
  have step (z : A) : B.SameCycle z (z+rung f.size u) :=
    ⟨(n:ℤ),by rw [zpow_natCast,hu]⟩
  have path := additive_cycle B _ step ht ((B^i) 0)
  rw [hj] at path
  exact (show B.SameCycle 0 ((B^i) 0) from ⟨(i:ℤ),by rw [zpow_natCast]⟩).trans path


theorem splitCycles (hn : n=Fintype.card Q) (h5 : 5 ≤ n) (ho : Odd n) (em : Even m)
    (f : Fibers a π m) (w : Frame a B C G) (b : Cover a π B p) (c : Cover a π C q)
    {u v : Fin m} (hu : (B^n) 0=0+rung f.size u) (hv : (C^n) 0=0+rung f.size v)
    (eu : Even (count u)) (ov : Odd (count v)) : PermDecomp G 3 := by
  by_cases h : count v=1
  · exact w.swap.one b c (by omega) (f.size ▸ f.width) f.eq
      (c.unit f hn (c.orbit f hn (by omega) 0 hv) h)
  exact crossed f w.swap c b hn h5 ho em hv hu ov (by rw [Nat.odd_iff] at ov;omega) eu

end
end LiftSix
end

namespace LiftSix
open Equiv AddSubgroup HamDecomp SimpleGraph
open scoped Fin.CommRing
variable {A Q : Type} [AddCommGroup A] [Fintype A] [AddCommGroup Q] [Fintype Q]
    {a b c : A} {m n : ℕ} [NeZero m]

omit [Fintype A] [NeZero m] in
lemma twice {u : Fin m} (hm : Even m) (h : Even u) : Even u.val := by
  obtain ⟨j,rfl⟩ := h
  rw [Fin.val_add,Nat.even_iff]
  have eq := Nat.mod_add_div (j.val+j.val) m
  have he := hm.mul_right ((j.val+j.val) / m)
  rw [Nat.even_iff] at he
  omega

omit [Fintype A] in
lemma parity (a : A) (sz : m=addOrderOf a) (lo : 3 ≤ m) (hm : Even m) (u : Fin m) :
    Even (count u) ↔ rung sz u ∈ zmultiples (a+a) := by
  obtain ⟨law,d⟩ := count_law lo u
  constructor
  · intro h
    have hu : Even u.val :=
      even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp h) ((law u).mp (mem_zmultiples _)))
    obtain ⟨j,hj⟩ := hu
    change u.val • a ∈ _
    rw [hj,add_smul,←smul_add]
    exact (zmultiples _).nsmul_mem (mem_zmultiples _) _
  intro h
  obtain ⟨z,hz⟩ := mem_zmultiples_iff.mp h
  have eu : Even u := by
    refine ⟨z • (1:Fin m),rung_inj sz ?_⟩
    rw [map_add,map_zsmul,rung_one sz lo,←smul_add,hz]
  rcases (Nat.le_of_dvd (NeZero.pos m) d).eq_or_lt with e|e
  · rwa [e]
  let j : Fin m := ⟨count u,e⟩
  obtain ⟨i,hi⟩ := mem_zmultiples_iff.mp ((law j).mpr (dvd_refl _))
  apply twice (u:=j) hm
  rw [←hi]
  obtain ⟨k,hk⟩ := eu
  exact ⟨i • k,by rw [hk,smul_add]⟩

omit [Fintype A] in
lemma turn_right (b : A) (n : ℕ) : (Equiv.addRight b ^ n) 0 = n • b := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',Perm.mul_apply,ih,succ_nsmul];rfl

theorem splitTurns [DecidableEq A] (g : Gen a b c) (π : A →+ Q) (fib : Fibers a π m)
    (hb : zmultiples (π b) = ⊤) (hc : zmultiples (π c) = ⊤)
    (hn : n=Fintype.card Q) (hn5 : 5 ≤ n)
    (he : Odd n) (hm : Even m)
    (eb : n • b ∈ zmultiples (a+a)) (ec : n • c ∉ zmultiples (a+a)) :
    HasHamiltonDecomp (addCayley ({a,-a,b,-b,c,-c} : Set A)) 3 := by
  let P := Equiv.addRight b
  let R := Equiv.addRight c
  let p := Equiv.addRight (π b)
  let r := Equiv.addRight (π c)
  have bp : Cover a π P p := ⟨right_cycle hb,fun x => map_add π x b,fun x => add_right_comm x a b⟩
  have cr : Cover a π R r := ⟨right_cycle hc,fun x => map_add π x c,fun x => add_right_comm x a c⟩
  obtain ⟨u,h⟩ := bp.turn fib hn 0
  obtain ⟨v,k⟩ := cr.turn fib hn 0
  have card : 3 ≤ Fintype.card A := by
    have := Fintype.card_le_of_surjective π fib.onto
    omega
  apply (perm_iff _ _ card).mpr
  apply splitCycles hn hn5 he hm fib _ bp cr h k
  · apply (parity a fib.size fib.width hm u).mpr
    change (Equiv.addRight b ^ n) 0 = _ at h
    rw [turn_right,zero_add] at h
    rwa [←h]
  · apply Nat.not_even_iff_odd.mp
    rw [parity a fib.size fib.width hm]
    change (Equiv.addRight c ^ n) 0 = _ at k
    rw [turn_right,zero_add] at k
    rwa [←k]
  · constructor
    · intro x
      refine ⟨(avoid_shift g.bc x).1,fun e => (avoid_shift g.bc x).2 ?_⟩
      change x=R (P x)
      rw [e]; simp
    intro x y
    rw [insert_adj g.a0,pair_adj g.b0 g.c0]
    rfl
end LiftSix
end CrossCase
