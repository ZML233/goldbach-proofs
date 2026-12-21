import Mathlib
import Conjectures.AbelianCayleyHamilton.FourRegularComplete
namespace QuadCase
namespace LiftSix
open AddSubgroup HamDecomp SimpleGraph Equiv Finset

variable {A:Type} [AddCommGroup A] {a b c:A}

lemma shift_eq (x y a:A):-x+y=a↔y=x+a := by
 rw[← sub_eq_neg_add,sub_eq_iff_eq_add,add_comm a]

lemma insert_adj (ha:a≠0) (S:Set A) (x y:A) :
  (addCayley (insert a (insert (-a) S))).Adj x y ↔
  y=x+a∨x=y+a∨(addCayley S).Adj x y := by
 simp only [addCayley_adj,Set.mem_insert_iff,shift_eq]
 have h (q:A):q≠q+a := by simp [ha]
 grind

lemma pair_adj (hb:b≠0) (hc:c≠0) (x y:A) :
  (addCayley ({b,-b,c,-c}:Set A)).Adj x y ↔
  y=x+b∨x=y+b∨y=x+c∨x=y+c := by
 rw[insert_adj hb]
 simp only [addCayley_adj,Set.mem_insert_iff,Set.mem_singleton_iff,shift_eq]
 have h (q:A):q≠q+c := by simp [hc]
 grind

lemma adjacent_cover {V:Type} {G:SimpleGraph V} {k:ℕ} (P:Fin k → Perm V)
  (adj:∀ i x, G.Adj x (P i x))
  (cov:∀ e∈G.edgeSet, ∃ i x, e=s(x,P i x)) (x y:V) :
  G.Adj x y↔∃ i, y=P i x∨x=P i y := by
 constructor
 ·intro h
  obtain ⟨i,z,hz⟩ := cov s(x,y) ((mem_edgeSet G).mpr h)
  rcases Sym2.eq_iff.mp hz with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  ·exact ⟨i,Or.inl rfl⟩
  ·exact ⟨i,Or.inr rfl⟩
 ·rintro ⟨i,rfl|rfl⟩
  ·exact adj _ _
  ·exact (adj _ _).symm

structure Cover {A Q:Type} [AddCommGroup A] (a:A) (π:A→ Q)
  (P:Perm A) (p:Perm Q):Prop where
 cyc:p.IsCycleOn Set.univ
 proj:∀ x, π (P x)=p (π x)
 step:∀ x, P (x + a)=P x + a
end LiftSix
namespace LiftSix
open AddSubgroup HamDecomp SimpleGraph Equiv
open scoped IsMulCommutative
variable {A Q:Type} [AddCommGroup A] [Fintype A] [Fintype Q]
 {a:A} {φ:A→ Q} {C:Perm A} {q:Perm Q}
omit [Fintype A] [Fintype Q] in
lemma Cover.project (h:Cover a φ C q) (x:A) (k:ℕ) :
  φ ((C^k) x)=(q^k) (φ x):= by
 induction k with
 | zero => simp
 | succ k ih =>
  rw[pow_succ',Perm.mul_apply,h.proj,ih,pow_succ',Perm.mul_apply]
omit [Fintype A] in
lemma Cover.fresh (h:Cover a φ C q) (hq:4≤ Fintype.card Q) (x:A) :
  φ (C x)≠φ x∧C (C x)≠x:= by
 have cy:q.IsCycleOn (↑(Finset.univ:Finset Q):Set Q):= by simpa using h.cyc
 have hs (k:ℕ) (h1:0< k) (h2:k≤ 2):φ ((C^k) x)≠φ x:= by
  rw[h.project]
  intro e
  apply h1.ne'
  exact cy.injOn_pow_apply (Finset.mem_univ (φ x))
   (show k< (Finset.univ:Finset Q).card by rw[Finset.card_univ]; omega)
   (show 0< (Finset.univ:Finset Q).card by rw[Finset.card_univ]; omega) e
 constructor
 ·simpa using hs 1 (by decide) (by decide)
 ·intro e
  exact hs 2 (by decide) le_rfl (by rw[pow_two,Perm.mul_apply,e])
lemma Cover.model (h:Cover a φ C q)
  (hf:∀ x y, φ x=φ y↔y-x∈zmultiples a) :
  ∃ (H:Type) (_:AddCommGroup H) (_:Fintype H) (e:H≃ A) (u v:H),
   HamTorus.Spans u v∧(∀ x, e (x+u)=e x+a)∧(∀ x, e (x+v)=C (e x)):= by
 classical
 let D:= Equiv.addRight a
 let H:= Subgroup.closure ({D,C}:Set (Perm A))
 have comm:Commute C D:= Equiv.ext h.step
 let _:IsMulCommutative H:= by
  apply Subgroup.isMulCommutative_closure
  rintro x (rfl|rfl) y (rfl|rfl) hn
  ·exact (hn rfl).elim
  ·exact comm.symm
  ·exact comm
  ·exact (hn rfl).elim
 let u:H:= ⟨D,Subgroup.subset_closure (by simp)⟩
 let v:H:= ⟨C,Subgroup.subset_closure (by simp)⟩
 let eval (z:H):A:= z.val 0
 have onto:Function.Surjective eval:= by
  intro x
  have cy:q.IsCycleOn (↑(Finset.univ:Finset Q):Set Q):= by simpa using h.cyc
  obtain ⟨i,_,eq⟩:= cy.exists_pow_eq (Finset.mem_univ (φ 0)) (Finset.mem_univ (φ x))
  have m:= (hf _ _).mp ((h.project 0 i).trans eq)
  rw[zmultiples_eq_closure] at m
  have t:= additive_cycle D a (fun z => (Perm.SameCycle.refl D z).apply_right) m ((C^i) 0)
  rw[add_sub_cancel] at t
  obtain ⟨j,hj⟩:= t
  exact ⟨u^j*v^i,hj⟩
 have inj:Function.Injective eval:= by
  intro r s he
  apply Subtype.ext
  ext x
  obtain ⟨z,rfl⟩:= onto x
  change eval (r*z)=eval (s*z)
  rw[mul_comm r,mul_comm s]
  exact congrArg z.val he
 have span (z:H):∃ i j:ℤ, z=u^i*v^j:= by
  rcases z with ⟨z,hz⟩
  induction hz using Subgroup.closure_induction with
  | mem z hz =>
   rcases hz with rfl|rfl
   ·exact ⟨1,0,by rw[zpow_one,zpow_zero,mul_one]⟩
   ·exact ⟨0,1,by rw[zpow_zero,zpow_one,one_mul]⟩
  | one => exact ⟨0,0,by rw[zpow_zero,zpow_zero,mul_one]; rfl⟩
  | mul x y hx hy ih jh =>
   obtain ⟨i,j,e⟩:= ih
   obtain ⟨k,l,f⟩:= jh
   refine ⟨i+k,j+l,?_⟩
   change (⟨x,hx⟩:H) * ⟨y,hy⟩=_
   rw[e,f,zpow_add,zpow_add,mul_mul_mul_comm]
  | inv x hx ih =>
   obtain ⟨i,j,e⟩:= ih
   refine ⟨-i,-j,?_⟩
   change (⟨x,hx⟩:H)⁻¹=_
   rw[e,mul_inv,zpow_neg,zpow_neg]
 let _:Fintype H:= Fintype.ofFinite _
 exact ⟨Additive H,inferInstance,inferInstance,Equiv.ofBijective (fun x:Additive H => eval x.toMul) ⟨inj,onto⟩,
  Additive.ofMul u,Additive.ofMul v,
  fun x => span x.toMul,fun x => congrArg eval (mul_comm x.toMul u),
  fun x => congrArg eval (mul_comm x.toMul v)⟩
omit [Fintype A] in
lemma transport {H:Type} [Fintype H] {k:ℕ} {F:SimpleGraph H} {G:SimpleGraph A}
  (e:H≃ A) (adj:∀ x y, F.Adj x y↔G.Adj (e x) (e y))
  (h:PermDecomp F k):PermDecomp G k:= by
 obtain ⟨U,cy,ad,ds,cv⟩:= h
 let W:= fun i => e.permCongrHom (U i)
 have app (R:Perm H) (x:H):e.permCongrHom R (e x)=e (R x):= by
  change e.permCongr R (e x)=_
  rw[permCongr_apply,symm_apply_apply]
 have mv (i) (x:H):W i (e x)=e (U i x):= app _ _
 refine ⟨W,?_,?_,?_,?_⟩
 ·intro i
  have c:(U i).IsCycleOn (↑(Finset.univ:Finset H):Set H):= by simpa using cy i
  let z:= e.symm 0
  apply all_cycle _ (e z)
  intro y
  obtain ⟨w,rfl⟩:= e.surjective y
  obtain ⟨j,_,hj⟩:= c.exists_pow_eq (Finset.mem_univ z) (Finset.mem_univ w)
  refine ⟨(j:ℤ),?_⟩
  rw[zpow_natCast,show W i=e.permCongrHom (U i) from rfl,←map_pow,app,hj]
 ·intro i x
  obtain ⟨z,rfl⟩:= e.surjective x
  rw[mv]
  exact (adj _ _).mp (ad _ _)
 ·intro i j hij x
  obtain ⟨z,rfl⟩:= e.surjective x
  rw[mv,mv,show W i=e.permCongrHom (U i) from rfl,←map_inv,app]
  exact ⟨e.injective.ne (ds i j hij z).1,e.injective.ne (ds i j hij z).2⟩
 ·intro f
  induction f using Sym2.inductionOn with
  | _ x y =>
   obtain ⟨s,rfl⟩:= e.surjective x
   obtain ⟨t,rfl⟩:= e.surjective y
   rw[mem_edgeSet,←adj,adjacent_cover U ad cv]
   rintro ⟨i,rfl|rfl⟩
   ·exact ⟨i,e s,by rw[mv]⟩
   ·exact ⟨i,e t,by rw[mv,Sym2.eq_swap]⟩
def square (a:A) (C:Perm A):SimpleGraph A :=
 fromRel fun x y => y=x+a∨y=C x
omit [Fintype A] in
lemma Cover.square_adj (h:Cover a φ C q) (hq:4≤ Fintype.card Q)
  (ha:3≤ addOrderOf a) (x y:A) :
  (square a C).Adj x y↔y=x+a∨x=y+a∨y=C x∨x=C y:= by
 have h1:x≠x+a:= by simp [(HamTorus.nondegenerate ha).1]
 have h2:C x≠x:= fun e => (h.fresh hq x).1 (by rw[e])
 rw[square,fromRel_adj]
 grind
lemma Cover.four (h:Cover a φ C q) (hq:4≤ Fintype.card Q)
  (ha:3≤ addOrderOf a) (hf:∀ x y, φ x=φ y↔y-x∈zmultiples a) :
  PermDecomp (square a C) 2:= by
 obtain ⟨H,g,t,e,u,v,span,du,dv⟩:= h.model hf
 have same (x):φ (x+a)=φ x:= by rw[eq_comm,hf,add_sub_cancel_left]; exact mem_zmultiples _
 have eu (x):φ (e (x+u))=φ (e x):= by rw[du,same]
 have ev (x):φ (e (x+v))≠φ (e x):= by rw[dv]; exact (h.fresh hq _).1
 have u2:-u≠u:= by
  intro he
  have z:= neg_eq_iff_add_eq_zero.mp he
  have s:= du u
  rw[z] at s
  have e0:e u=e 0+a:= by simpa using du 0
  rw[e0,add_assoc] at s
  exact (HamTorus.nondegenerate ha).2 (eq_neg_iff_add_eq_zero.mpr (by simpa using s.symm))
 have v2:-v≠v:= by
  intro he
  apply (h.fresh hq (e 0)).2
  rw[←dv,←dv,add_assoc,neg_eq_iff_add_eq_zero.mp he,add_zero]
 have d:u≠v:= fun he => ev 0 (by rw[←he,eu])
 have d':u≠-v:= by
  intro he
  exact ev u (by rw[eq_neg_iff_add_eq_zero.mp he,←eu 0,zero_add])
 have hu:= HamFour.order_ge_three u2
 have hv:= HamFour.order_ge_three v2
 apply transport e _ (HamTorus.solveFour span hu hv d d')
 intro x y
 rw[pair_adj (HamTorus.nondegenerate hu).1 (HamTorus.nondegenerate hv).1,h.square_adj hq ha,
  ←du,←du,←dv,←dv]
 simp only [e.injective.eq_iff]
omit [Fintype A] [AddCommGroup A] in
lemma singleton (b:Perm A) (G R:SimpleGraph A) (hc:b.IsCycleOn Set.univ)
  (eq:∀ x y, G.Adj x y↔y=b x∨x=b y∨R.Adj x y)
  (free:∀ x, ¬R.Adj x (b x)) (rhs:PermDecomp R 2):PermDecomp G 3:= by
 obtain ⟨P,hcy,had,hd,hcov⟩:= rhs
 have nf (i) (x):P i x≠b x:= fun e => free x (e ▸ had i x)
 have nb (i) (x):x≠b (P i x):= by
  intro e
  apply free (P i x)
  rw[← e]
  exact (had i x).symm
 let T:Fin 3→ Perm A:= Fin.cases b P
 refine ⟨T,?_,?_,?_,?_⟩
 ·intro i
  cases i using Fin.cases with
  | zero => exact hc
  | succ j => exact hcy j
 ·intro i x
  rw[eq]
  cases i using Fin.cases with
  | zero => exact Or.inl rfl
  | succ j => exact Or.inr (Or.inr (had j x))
 ·intro i j hij x
  cases i using Fin.cases with
  | zero =>
   cases j using Fin.cases with
   | zero => exact (hij rfl).elim
   | succ j =>
    refine ⟨nf j x,fun e => nb j x ?_⟩
    change x=T 0 (T j.succ x)
    rw[e]; simp
  | succ i =>
   cases j using Fin.cases with
   | zero =>
    refine ⟨(nf i x).symm,fun e => nb i ((P i)⁻¹ x) ?_⟩
    simp
    exact e.symm
   | succ j => exact hd i j (fun e => hij (congrArg Fin.succ e)) x
 ·intro e
  induction e using Sym2.inductionOn with
  | _ x y =>
   rw[mem_edgeSet,eq,adjacent_cover P had hcov]
   rintro (rfl|rfl|⟨i,rfl|rfl⟩)
   ·exact ⟨0,x,rfl⟩
   ·exact ⟨0,y,Sym2.eq_swap⟩
   ·exact ⟨i.succ,x,rfl⟩
   ·exact ⟨i.succ,y,Sym2.eq_swap⟩
variable {B:Perm A} {p:Perm Q} {G:SimpleGraph A}
structure Frame (a:A) (B C:Perm A) (G:SimpleGraph A):Prop where
 sep:∀ x, B x≠C x∧B x≠C⁻¹ x
 adj:∀ x y, G.Adj x y↔y=x+a∨x=y+a∨y=B x∨x=B y∨y=C x∨x=C y
omit [Fintype A] in
lemma Frame.swap (w:Frame a B C G):Frame a C B G:= by
 refine ⟨fun x => ⟨(w.sep x).1.symm,?_⟩,fun x y => (w.adj x y).trans (by tauto)⟩
 intro e
 have et:B (C x)=x:= by rw[e]; simp
 exact (w.sep (C x)).2 (by rw[et]; simp)
lemma Frame.one (w:Frame a B C G) (h:Cover a φ C q) (g:Cover a φ B p)
  (hq:4≤ Fintype.card Q) (ha:3≤ addOrderOf a)
  (hf:∀ x y, φ x=φ y↔y-x∈zmultiples a)
  (cy:B.IsCycleOn Set.univ):PermDecomp G 3:= by
 apply singleton B G (square a C) cy _ _ (h.four hq ha hf)
 ·intro x y
  rw[w.adj,h.square_adj hq ha]
  tauto
 ·intro x hy
  have keep (u):φ (u+a)=φ u:= by rw[eq_comm,hf,add_sub_cancel_left]; exact mem_zmultiples _
  rcases (h.square_adj hq ha _ _).mp hy with k|k|k|k
  ·exact (g.fresh hq x).1 (by rw[k,keep])
  ·exact (g.fresh hq x).1 ((keep _).symm.trans (congrArg φ k.symm))
  ·exact (w.sep x).1 k
  ·exact (w.sep x).2 (C.eq_symm_apply.mpr k.symm)
end LiftSix
namespace GridAux
variable {ℓ:ℕ} [NeZero ℓ]
abbrev Vec (ℓ:ℕ):= Fin ℓ→ ℤ
def Uniform (v:Vec ℓ) (a:ℤ):= ∀ j, v j=a
structure Cap (j:Fin ℓ) (u v:Vec ℓ):Prop where
 left:u j=u (j+1)
 right:v j=v (j+1)
 straight:∀ i, i≠j→ i≠j+1→ u i=v i
lemma Cap.rev {j:Fin ℓ} {u v:Vec ℓ} (h:Cap j u v):Cap j v u where
 left:= h.right
 right:= h.left
 straight i h₁ h₂:= (h.straight i h₁ h₂).symm
lemma Cap.turn {i j:Fin ℓ} {u v x y:Vec ℓ}
  (h:Cap i u v) (a:Cap j v x) (b:Cap i x y)
  {s t r:Fin ℓ} (hst:s≠t) (hsr:s≠r) (htr:t≠r)
  (g:∀ k, (k=i∨k=i+1)↔k=s∨k=t)
  (d:∀ k, (k=j∨k=j+1)↔k=t∨k=r) :
  Cap i u y∧∀ c, Uniform u c→ Uniform y c→ Uniform v c∧Uniform x c:= by
 have es:v s=x s :=
  a.straight _ (by have:= d s; grind) (by have:= d s; grind)
 have er:u r=v r :=
  h.straight _ (by have:= g r; grind) (by have:= g r; grind)
 have er':x r=y r :=
  b.straight _ (by have:= g r; grind) (by have:= g r; grind)
 have vst:v s=v t:= by
  rcases (g s).mpr (.inl rfl) with e|e <;> rcases (g t).mpr (.inr rfl) with f|f <;>
   rw[e,f] <;> first | exact h.right | exact h.right.symm
 have xst:x s=x t:= by
  rcases (g s).mpr (.inl rfl) with e|e <;> rcases (g t).mpr (.inr rfl) with f|f <;>
   rw[e,f] <;> first | exact b.left | exact b.left.symm
 have vtr:v t=v r:= by
  rcases (d t).mpr (.inl rfl) with e|e <;> rcases (d r).mpr (.inr rfl) with f|f <;>
   rw[e,f] <;> first | exact a.left | exact a.left.symm
 have xtr:x t=x r:= by
  rcases (d t).mpr (.inl rfl) with e|e <;> rcases (d r).mpr (.inr rfl) with f|f <;>
   rw[e,f] <;> first | exact a.right | exact a.right.symm
 refine ⟨⟨h.left,b.right,?_⟩,?_⟩
 ·intro k e f
  by_cases kr:k=r
  ·rw[kr,er,←vtr,←vst,es,xst,xtr,er']
  have h₁:= g k
  have h₂:= d k
  rw[h.straight k e f,a.straight k (by grind) (by grind),b.straight k e f]
 ·intro c hu hy
  constructor
  ·intro k
   have eq:= hu r
   by_cases k0:k=s∨k=t
   ·grind
   exact (h.straight k (by have:= g k; grind) (by have:= g k; grind)).symm.trans (hu k)
  ·intro k
   have eq:= hy r
   by_cases k0:k=s∨k=t
   ·grind
   exact (b.straight k (by have:= g k; grind) (by have:= g k; grind)).trans (hy k)
lemma three_ne (hl:3≤ ℓ) (i:Fin ℓ) :
  i≠i+1∧i+1≠i+1+1∧i≠i+1+1:= by
 have ne:(1:Fin ℓ)≠0:= by
  intro h
  have e:= congrArg Fin.val h
  rw[Fin.val_one',Nat.mod_eq_of_lt (by omega),Fin.val_zero] at e
  omega
 have ne':(1:Fin ℓ)+1≠0:= by
  intro h
  have e:= congrArg Fin.val h
  rw[Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1< ℓ by omega),Nat.mod_eq_of_lt (by omega),Fin.val_zero] at e
  omega
 refine ⟨by simpa using ne.symm, by simpa using ne.symm, ?_⟩
 rw[add_assoc]
 simpa using ne'
lemma Cap.slide {i j:Fin ℓ} {u v x y:Vec ℓ}
  (h:Cap i u v) (a:Cap j v x) (b:Cap i x y)
  (hl:3≤ ℓ) (e:j=i+1∨i=j+1) :
  Cap i u y∧∀ c, Uniform u c→ Uniform y c→ Uniform v c∧Uniform x c:= by
 rcases e with rfl|rfl
 ·obtain ⟨x,y,z⟩:= three_ne hl i
  exact h.turn a b x z y (fun _ => Iff.rfl) (fun _ => Iff.rfl)
 ·obtain ⟨x,y,z⟩:= three_ne hl j
  exact h.turn a b y.symm z.symm x.symm (fun _ => or_comm) (fun _ => or_comm)
lemma has_turn {n:ℕ} (hp:0< n) (s:ℕ→ ℤ) (he:s n=s 0)
  (step:∀ i, i< n→ s (i+1)=s i+1∨s i=s (i+1)+1) :
  ∃ i, i+2≤ n∧s i=s (i+2):= by
 by_contra! h
 have same (i:ℕ) (hi:i< n):s (i+1) - s i=s 1 - s 0:= by
  induction i with
  | zero => rfl
  | succ i ih =>
   have hh:s i≠s (i+1+1):= h i (by omega)
   have a:= step i (by omega)
   have b:= step (i+1) hi
   have:= ih (by omega)
   omega
 have lin (i:ℕ) (hi:i≤ n):s i=s 0 + i * (s 1 - s 0):= by
  induction i with
  | zero => simp
  | succ i ih =>
   rw[show s (i+1)=s 1 - s 0 + s i by linarith [same i hi],ih (by omega),Nat.cast_succ]
   ring
 have e:= lin n le_rfl
 rcases (show s 1=s 0+1∨s 0=s 1+1 from step 0 hp) with h|h
 ·rw[show s 1 - s 0=1 by omega,mul_one] at e
  omega
 ·rw[show s 1 - s 0=-1 by omega,mul_neg_one] at e
  omega
end GridAux
namespace GridAux
open scoped Fin.CommRing
variable {ℓ:ℕ} [NeZero ℓ]
def shorten {α:Type} (i:ℕ) (s:ℕ→ α) (k:ℕ) :=
 if k≤ i then s k else s (k+2)
lemma short_le {α:Type} {i k:ℕ} (s:ℕ→ α) (h:k≤ i) :
  shorten i s k=s k:= ite_eq_left h
lemma short_gt {α:Type} {i k:ℕ} (s:ℕ→ α) (h:i< k) :
  shorten i s k=s (k+2):= ite_eq_right (not_le.mpr h)
lemma short_r {α:Type} {i k:ℕ} (s:ℕ→ α) (eq:s i=s (i+2)) (h:i≤ k) :
  shorten i s k=s (k+2):= by
 rcases h.eq_or_lt with rfl | lt
 ·rw[short_le _ le_rfl,eq]
 exact short_gt _ lt
lemma trace_close (hl:3≤ ℓ) (n:ℕ) (s:ℕ→ ℤ) (v:ℕ→ Vec ℓ)
  (he:s n=s 0) (step:∀ j, j< n→ s (j+1)=s j+1∨s j=s (j+1)+1)
  (a:∀ j, j≤ n→ Cap (s j:Fin ℓ) (v j) (v (j+1))) :
  Cap (s 0:Fin ℓ) (v 0) (v (n+1)) ∧
  ∀ c, Uniform (v 0) c→ Uniform (v (n+1)) c→ ∀ i, i≤ n+1→ Uniform (v i) c:= by
 induction n using Nat.strong_induction_on generalizing s v with
 | ind n ih =>
  by_cases z:n=0
  ·subst n
   refine ⟨a _ le_rfl,fun c h₁ h₂ i hi => ?_⟩
   rcases (show i=0∨i=1 by omega) with rfl|rfl <;> assumption
  obtain ⟨i,hi,turn⟩:= has_turn (Nat.pos_of_ne_zero z) s he step
  have middle:Cap (s i:Fin ℓ) (v (i+2)) (v (i+3)):= by
   rw[turn]
   exact a (i+2) hi
  have near:(s (i+1):Fin ℓ)=(s i:Fin ℓ)+1∨(s i:Fin ℓ)=(s (i+1):Fin ℓ)+1:= by
   rcases step i (by omega) with eq|eq
   ·exact .inl (by rw[eq,Int.cast_add,Int.cast_one])
   ·exact .inr (by rw[eq,Int.cast_add,Int.cast_one])
  obtain ⟨small,expand⟩:= (a i (by omega)).slide (a (i+1) (by omega)) middle hl near
  have h0:shorten i s (n-2)=shorten i s 0:= by
   rw[short_r _ turn (by omega),short_le _ (Nat.zero_le _),Nat.sub_add_cancel (by omega),he]
  have st (j:ℕ) (hj:j<n-2) :
    shorten i s (j+1)=shorten i s j + 1∨shorten i s j=shorten i s (j+1) + 1:= by
   by_cases hji:j< i
   ·rw[short_le _ hji,short_le _ hji.le]
    exact step j (by omega)
   ·rw[short_r _ turn (by omega),short_r _ turn (by omega)]
    exact step (j+2) (by omega)
  have path (j:ℕ) (hj:j≤n-2) :
    Cap ((shorten i s j:ℤ):Fin ℓ) (shorten i v j) (shorten i v (j+1)):= by
   rcases lt_trichotomy j i with lt|eq|gt
   ·rw[short_le _ lt.le,short_le _ lt.le,short_le _ lt]
    exact a j (by omega)
   ·subst j
    rw[short_le _ le_rfl,short_le _ le_rfl,short_gt _ (by omega)]
    exact small
   ·rw[short_gt _ gt,short_gt _ gt,short_gt _ (by omega)]
    exact a (j+2) (by omega)
  have res:= ih (n-2) (by omega) (shorten i s) (shorten i v) h0 st path
  rw[short_le _ (Nat.zero_le _),short_le _ (Nat.zero_le _),
   short_gt _ (show i<n-2+1 by omega),show n-2+1+2=n+1 by omega] at res
  refine ⟨res.1,?_⟩
  intro c u w j hj
  have hu:= res.2 c u w
  have hl (p:ℕ) (hp:p≤ i):Uniform (v p) c:= by
   rw[←short_le v hp]
   exact hu p (by omega)
  have hr (p:ℕ) (hp:i<p) (ht:p≤n-2+1):Uniform (v (p+2)) c:= by
   rw[←short_gt v hp]
   exact hu p ht
  by_cases left:j≤ i
  ·exact hl j left
  have inner:= expand c (hl _ le_rfl) (hr (i+1) (by omega) (by omega))
  rcases (show j=i+1∨j=i+2∨i+2<j by omega) with rfl|rfl|h
  ·exact inner.1
  ·exact inner.2
  ·have hh:= hr (j-2) (by omega) (by omega)
   rwa [Nat.sub_add_cancel (by omega)] at hh
end GridAux
namespace GridAux
open HamDecomp SimpleGraph
variable {V C:Type} {G:SimpleGraph V}
structure Paint (G:SimpleGraph V) (C:Type) where
 color:V→ V→ C
 symm:∀ x y, color x y=color y x
 two:∀ i x, ∃ a b:V, a≠b∧∀ y, (G.Adj x y∧color x y=i)↔y=a∨y=b
def Paint.factor (F:Paint G C) (i:C):SimpleGraph V where
 Adj x y:= G.Adj x y∧F.color x y=i
 symm:= ⟨fun x y h => ⟨h.1.symm,(F.symm y x).trans h.2⟩⟩
 loopless:= ⟨fun _ h => h.1.ne rfl⟩
lemma int_connected [Nonempty V]
  (h:∀ f:V→ ℤ, (∀ x y, G.Adj x y→ f x=f y)→ ∀ x y, f x=f y) :
  G.Connected:= by
 classical
 apply (connected_iff _).mpr
 refine ⟨?_,inferInstance⟩
 intro x y
 let f:V→ ℤ:= fun z => if G.Reachable x z then 1 else 0
 have he (u v) (huv:G.Adj u v):f u=f v:= by
  have iff:G.Reachable x u↔G.Reachable x v :=
   ⟨fun g => g.trans huv.reachable,fun g => g.trans huv.symm.reachable⟩
  simp [f,iff]
 have e:= h f he x y
 by_contra hn
 simp [f,hn] at e
lemma Paint.perm [Fintype V] {n:ℕ} (F:Paint G C) (e:Fin n≃ C)
  (pc:∀ i, (F.factor i).Connected):PermDecomp G n:= by
 refine factorDecomp (fun i => F.factor (e i)) (fun i => pc _) (fun i => F.two _) ?_ ?_
 ·intro x y
  exact ⟨fun h => ⟨e.symm (F.color x y),h,(e.apply_symm_apply _).symm⟩,fun ⟨_,h,_⟩ => h⟩
 ·intro i j ij x y ai aj
  exact ij (e.injective (ai.2.symm.trans aj.2))
lemma paint_by_arcs [Nonempty C] (d:C→ V→ V)
  (sur:∀ c, Function.Surjective (d c))
  (inj:∀ c, Function.Injective (d c))
  (uniq:∀ x c t, d c x=d t x→ c=t)
  (noback:∀ x c t, d c (d t x)≠x)
  (cover:∀ x y, G.Adj x y↔∃ c, d c x=y∨d c y=x) :
  ∃ F:Paint G C, ∀ c x, (F.factor c).Adj x (d c x):= by
 classical
 let rel (x y:V) (c:C):= d c x=y∨d c y=x
 have ex (x y) (h:G.Adj x y):∃ c, rel x y c:= (cover x y).mp h
 let color (x y:V):C:= if h:G.Adj x y then (ex x y h).choose else Classical.arbitrary C
 have prop (x y) (h:G.Adj x y):rel x y (color x y):= by
  simp only [color,dite_eq_left h]
  exact (ex x y h).choose_spec
 have unique (x y c) (m:rel x y c):color x y=c:= by
  have h:= prop x y ((cover x y).mpr ⟨c,m⟩)
  rcases h with h|h <;> rcases m with m|m
  ·exact uniq x _ _ (h.trans m.symm)
  ·exact (noback x c _ (by rw[h,m])).elim
  ·exact (noback x _ c (by rw[m,h])).elim
  ·exact uniq y _ _ (h.trans m.symm)
 have sym (x y):color x y=color y x:= by
  by_cases h:G.Adj x y
  ·exact unique x y _ (Or.symm (prop y x h.symm))
  ·have h':¬ G.Adj y x:= fun p => h p.symm
   simp [color,h,h']
 have two (c:C) (x:V):∃ a b, a≠b∧∀ y, (G.Adj x y∧color x y=c)↔y=a∨y=b:= by
  obtain ⟨z,hz⟩:= sur c x
  refine ⟨d c x,z,fun e => noback x c c (by rw[e,hz]),?_⟩
  intro y
  constructor
  ·rintro ⟨h,rfl⟩
   exact (prop x y h).imp Eq.symm (fun e => inj _ (e.trans hz.symm))
  ·intro ey
   have u:rel x y c:= ey.imp Eq.symm (fun (e:y=z) => e.symm ▸ hz)
   exact ⟨(cover x y).mpr ⟨c,u⟩,unique _ _ _ u⟩
 exact ⟨⟨color,sym,two⟩,fun c x => ⟨(cover _ _).mpr ⟨c,Or.inl rfl⟩,
  unique _ _ c (Or.inl rfl)⟩⟩
end GridAux
namespace GridAux
open HamDecomp SimpleGraph
variable {V C:Type} {G:SimpleGraph V}
structure Tile (V C:Type) where
 a:V
 b:V
 c:V
 d:V
 h:C
 v:C
namespace Tile
variable (r:Tile V C)
def touch (x y:V):Prop :=
 ((x=r.a∨x=r.d)∧(y=r.b∨y=r.c)) ∨
 ((y=r.a∨y=r.d)∧(x=r.b∨x=r.c))
lemma touch_iff {x y:V}:r.touch x y ↔
  s(x,y)=s(r.a,r.b)∨s(x,y)=s(r.c,r.d) ∨
  s(x,y)=s(r.a,r.c)∨s(x,y)=s(r.b,r.d):= by
 simp only [touch,Sym2.eq_iff]
 grind
lemma touch_symm (x y:V):r.touch x y↔r.touch y x:= or_comm
def painted (F:Paint G C) (i j:C):Prop :=
 (F.factor i).Adj r.a r.b∧(F.factor i).Adj r.c r.d ∧
 (F.factor j).Adj r.a r.c∧(F.factor j).Adj r.b r.d
lemma congr {F E:Paint G C} {i j:C} (hp:r.painted F i j)
  (he:∀ x y, r.touch x y→ E.color x y=F.color x y):r.painted E i j:= by
 obtain ⟨ab,cd,ac,bd⟩:= hp
 exact ⟨⟨ab.1,(he _ _ (by simp [touch])).trans ab.2⟩,
  ⟨cd.1,(he _ _ (by simp [touch])).trans cd.2⟩,
  ⟨ac.1,(he _ _ (by simp [touch])).trans ac.2⟩,
  ⟨bd.1,(he _ _ (by simp [touch])).trans bd.2⟩⟩
lemma local_two (F:Paint G C) (g:V→ V→ C) (i:C) (x u v:V)
  (hu:G.Adj x u) (hv:G.Adj x v)
  (eu:g x u=F.color x v) (ev:g x v=F.color x u)
  (keep:∀ y, y≠u→ y≠v→ g x y=F.color x y) :
  ∃ a b:V, a≠b∧∀ y, (G.Adj x y∧g x y=i)↔y=a∨y=b:= by
 classical
 obtain ⟨a,b,ne,he⟩:= F.two i x
 refine ⟨Equiv.swap u v a,Equiv.swap u v b,fun e => ne ((Equiv.swap u v).injective e),?_⟩
 intro y
 rw[← Equiv.swap_apply_eq_iff,← Equiv.swap_apply_eq_iff,← he]
 by_cases p:y=u
 ·rw[p,Equiv.swap_apply_left,eu]
  simp [hu,hv]
 by_cases q:y=v
 ·rw[q,Equiv.swap_apply_right,ev]
  simp [hu,hv]
 rw[Equiv.swap_apply_of_ne_of_ne p q,keep y p q]
lemma flip (F:Paint G C) (hp:r.painted F r.h r.v) :
  ∃ E:Paint G C, r.painted E r.v r.h ∧
   ∀ x y, ¬r.touch x y→ E.color x y=F.color x y:= by
 classical
 let g:= fun x y => if r.touch x y then Equiv.swap r.h r.v (F.color x y) else F.color x y
 have keep (x y) (ht:¬r.touch x y):g x y=F.color x y:= by simp [g,ht]
 have sym (x y):g x y=g y x:= by
  simp only [g,r.touch_symm x y,F.symm x y]
 obtain ⟨ab,cd,ac,bd⟩:= hp
 have gab:g r.a r.b=r.v:= by simp [g,touch,ab.2]
 have gcd:g r.c r.d=r.v:= by simp [g,touch,cd.2]
 have gac:g r.a r.c=r.h:= by simp [g,touch,ac.2]
 have gbd:g r.b r.d=r.h:= by simp [g,touch,bd.2]
 have two (i:C) (x:V) :
   ∃ a b:V, a≠b∧∀ y, (G.Adj x y∧g x y=i)↔y=a∨y=b:= by
  have nab:= ab.ne
  have ncd:= cd.ne
  have nac:= ac.ne
  have nbd:= bd.ne
  by_cases ha:x=r.a
  ·subst x
   apply local_two F g i r.a r.b r.c ab.1 ac.1 (gab.trans ac.2.symm) (gac.trans ab.2.symm)
   intro y p q; exact keep _ _ (by unfold touch; grind)
  by_cases hb:x=r.b
  ·subst x
   apply local_two F g i r.b r.a r.d ab.1.symm bd.1
    (by rw[sym,gab,bd.2]) (by rw[gbd,F.symm,ab.2])
   intro y p q; exact keep _ _ (by unfold touch; grind)
  by_cases hc:x=r.c
  ·subst x
   apply local_two F g i r.c r.a r.d ac.1.symm cd.1
    (by rw[sym,gac,cd.2]) (by rw[gcd,F.symm,ac.2])
   intro y p q; exact keep _ _ (by unfold touch; grind)
  by_cases hd:x=r.d
  ·subst x
   apply local_two F g i r.d r.b r.c bd.1.symm cd.1.symm
    (by rw[sym,gbd,F.symm,cd.2]) (by rw[sym,gcd,F.symm,bd.2])
   intro y p q; exact keep _ _ (by unfold touch; grind)
  have same (y):g x y=F.color x y:= keep x y (by unfold touch; grind)
  simp only [same]
  exact F.two i x
 exact ⟨⟨g,sym,two⟩,⟨⟨ab.1,gab⟩,⟨cd.1,gcd⟩,⟨ac.1,gac⟩,⟨bd.1,gbd⟩⟩,keep⟩
end Tile
end GridAux
namespace GridAux
open HamDecomp SimpleGraph
variable {V C I:Type} {G:SimpleGraph V}
lemma flip_set (F:Paint G C) (r:I→ Tile V C)
  (hp:∀ i, (r i).painted F (r i).h (r i).v)
  (dis:∀ i j x y, (r i).touch x y→ (r j).touch x y→ i=j) (s:Finset I) :
  ∃ E:Paint G C, (∀ i∈s, (r i).painted E (r i).v (r i).h) ∧
   ∀ x y, (∀ i∈s, ¬ (r i).touch x y)→ E.color x y=F.color x y:= by
 classical
 induction s using Finset.induction_on with
 | empty => exact ⟨F,by simp,fun _ _ _ => rfl⟩
 | @insert i s ni ih =>
  obtain ⟨E,done,stay⟩:= ih
  have ready:(r i).painted E (r i).h (r i).v:= by
   apply (r i).congr (hp _)
   intro x y ht
   exact stay x y (fun j hj hjt => ni ((dis i j x y ht hjt).symm ▸ hj))
  obtain ⟨B,now,keep⟩:= (r i).flip E ready
  refine ⟨B,?_,?_⟩
  ·intro j hj
   rcases Finset.mem_insert.mp hj with rfl|m
   ·exact now
   apply (r j).congr (done j m)
   intro x y ht
   exact keep x y (fun hit => ni ((dis j i x y ht hit) ▸ m))
  ·intro x y h
   exact (keep x y (h _ (Finset.mem_insert_self _ _))).trans
    (stay x y (fun j hj => h j (Finset.mem_insert_of_mem hj)))
lemma flip_all [Finite I] (F:Paint G C) (r:I→ Tile V C)
  (hp:∀ i, (r i).painted F (r i).h (r i).v)
  (dis:∀ i j x y, (r i).touch x y→ (r j).touch x y→ i=j) :
  ∃ E:Paint G C, (∀ i, (r i).painted E (r i).v (r i).h) ∧
   ∀ x y, (∀ i, ¬ (r i).touch x y)→ E.color x y=F.color x y:= by
 let _:= Fintype.ofFinite I
 simpa using flip_set F r hp dis Finset.univ
end GridAux
namespace LiftSix
open Equiv
open scoped Fin.CommRing
variable {m n:ℕ} [NeZero m] {A Q:Type} [AddCommGroup A]
structure Board (a:A) (π:A→ Q) (P:Perm A) (n m:ℕ) [NeZero m] where
 pos:ℕ→ Fin m→ A
 col:ℕ→ Q
 twist:Fin m
 three:3≤ n
 width:3≤ m
 onto:∀ x, ∃ i< n, ∃ j, pos i j=x
 proj:∀ i j, π (pos i j)=col i
 inj:∀ i j, i< n→ j< n→ col i=col j→ i=j
 same:col n=col 0
 rows:∀ i, Function.Injective (pos i)
 along:∀ i j, P (pos i j)=pos (i+1) j
 up:∀ i j, pos i j + a=pos i (j+1)
 seam:∀ j, pos n j=pos 0 (j + twist)
 fibers:∀ x y, π x=π y↔y-x∈AddSubgroup.zmultiples a
def LowLaw {m:ℕ} [NeZero m] (u:Fin m) (d:ℕ):Prop :=
 ∀ j:Fin m, j∈AddSubgroup.zmultiples u↔d ∣ j.val
structure Cuts (n m:ℕ) [NeZero m] where
 d:ℕ
 dmin:3≤ d
 dmax:d≤ m
 odd:Odd d
 u:List ℕ
 sorted:u.Pairwise (·< ·)
 short:∀ j∈u, j + 2< n
 sign:Bool
namespace Cuts
variable (D:Cuts n m) {a:A} {π:A→ Q} {P:Perm A}
def level (k:ℕ):ℤ :=
 (if Even D.u.length then 0 else -1) + if Even k then 0 else if D.sign then 1 else -1
def pre (i:ℕ) (j:Fin m):Prop :=
 ∃ k, ∃ h:k< D.u.length, D.u[k]=i∧j=(D.level k:Fin m)
def mark (i:ℕ) (j:Fin m):Prop :=
 D.pre i j∨(i+2=n∧j.val+1<D.d∧Even j.val) ∨
  (i+1=n∧j.val+1<D.d∧Odd j.val)
def atPoint (L:Board a π P n m) (x:A):Prop :=
 ∃ i j, D.mark i j∧L.pos i j=x
def hit (L:Board a π P n m) (x:A):Prop :=
 ∃ i j, D.mark i j∧(L.pos i j=x∨L.pos (i+1) j=x)
def tree (i:ℕ):Prop:= i∈D.u∨i+2=n∨i+1=n
end Cuts
def Horizontal (a:A) (P:Perm A) (M:A→ Prop):Prop :=
 ∀ f:A→ ℤ, (∀ x, ¬ M x→ ¬ M (x-a)→ f x=f (P x)) →
  (∀ x, M x→ f x=f (x+a))→ (∀ x, M x→ f (P x)=f (P x+a)) →
  ∀ x y, f x=f y
def Vertical (a:A) (B C:Perm A) (M N:A→ Prop):Prop :=
 ∀ f:A→ ℤ, (∀ x, ¬ M x→ ¬ M (B⁻¹ x)→ ¬ N x→ ¬ N (C⁻¹ x)→ f x=f (x+a)) →
  (∀ x, M x→ f x=f (B x))→ (∀ x, M x→ f (x+a)=f (B x+a)) →
  (∀ x, N x→ f x=f (C x))→ (∀ x, N x→ f (x+a)=f (C x+a)) →
  ∀ x y, f x=f y
end LiftSix
namespace LiftSix
open Equiv
open scoped Fin.CommRing
variable {m n:ℕ} [NeZero m] {A Q:Type} [AddCommGroup A]
  {a:A} {π:A→ Q} {B C:Perm A}
  {L:Board a π B n m} {R:Board a π C n m} {D E:Cuts n m}
def Triple (L:Board a π B n m) (q:Q):Prop :=
 q=L.col (n-2)∨q=L.col (n-1)∨q=L.col n
def SparseMeet (L:Board a π B n m) (R:Board a π C n m):Prop :=
 ∀ x y, Triple L x→ Triple R x→ Triple L y→ Triple R y→ x=y
def Linked (D E:Cuts n m) (L:Board a π B n m) (R:Board a π C n m):Prop :=
 ∀ f:Q→ ℤ,
  (∀ i, D.tree i→ f (L.col i)=f (L.col (i+1))) →
  (∀ i, E.tree i→ f (R.col i)=f (R.col (i+1)))→ ∀ x y, f x=f y
def Apart (D E:Cuts n m) (L:Board a π B n m) (R:Board a π C n m):Prop :=
 ∀ x, D.hit L x→ ¬ E.hit R x
structure Fits (D:Cuts n m) (L:Board a π B n m):Prop where
 law:LowLaw L.twist D.d
 wrap:∀ i j, D.pre i j→ i=0→ ∀ r:Fin m, r.val+1<D.d→ Odd r.val→ r+L.twist≠j
def TreeGoal:Prop :=
 ∀ {m n:ℕ} [NeZero m] {A Q:Type} [AddCommGroup A] [Fintype A] [Fintype Q]
  {a:A} {π:A→ Q} {B C:Perm A}
  (D E:Cuts n m) (L:Board a π B n m) (R:Board a π C n m),
  n=Fintype.card Q→ n=D.u.length + E.u.length + 5 →
  Fits D L→ Fits E R→ SparseMeet L R→ Linked D E L R→ Apart D E L R →
  (∀ x, D.atPoint L x→ ¬D.atPoint L (B x)) →
  (∀ x, E.atPoint R x→ ¬E.atPoint R (C x)) →
  Vertical a B C (D.atPoint L) (E.atPoint R)
namespace Board
lemma exact {i j:ℕ} {r s:Fin m} (L:Board a π B n m) (hi:i<n) (hj:j<n)
  (h:L.pos i r=L.pos j s):i=j∧r=s:= by
 have e:= L.inj i j hi hj (by rw[←L.proj i r,h,L.proj])
 subst j
 exact ⟨rfl,L.rows _ h⟩
lemma col_step (L:Board a π B n m) (x:A):π (x+a)=π x:= by
 obtain ⟨i,hi,j,rfl⟩:= L.onto x
 rw[L.up,L.proj,L.proj]
lemma comm (L:Board a π B n m) (x:A):B (x+a)=B x+a:= by
 obtain ⟨i,hi,j,rfl⟩:= L.onto x
 rw[L.up,L.along,L.along,L.up]
lemma prev (L:Board a π B n m) (i) (j:Fin m) :
  L.pos i j - a=L.pos i (j-1):= by
 rw[sub_eq_iff_eq_add,L.up,sub_add_cancel]
end Board
namespace Cuts
lemma pre_lt {i} {j:Fin m} (h:D.pre i j):i+2<n:= by
 obtain ⟨k,hk,rfl,_⟩:= h
 exact D.short _ (List.getElem_mem _)
lemma lt {i} {j:Fin m} (h:D.mark i j):i<n:= by
 rcases h with h|h|h
 ·have:= pre_lt h; omega
 ·omega
 ·omega
lemma point_iff (L:Board a π B n m) (D:Cuts n m) {i} (h:i<n) (j:Fin m) :
  D.atPoint L (L.pos i j)↔D.mark i j:= by
 constructor
 ·rintro ⟨r,s,m,e⟩
  obtain ⟨rfl,rfl⟩:= L.exact (lt m) h e
  exact m
 ·exact fun m => ⟨i,j,m,rfl⟩
lemma hit_iff (L:Board a π B n m) (D:Cuts n m) (x) :
  D.hit L x↔D.atPoint L x∨D.atPoint L (B⁻¹ x):= by
 constructor
 ·rintro ⟨i,j,m,e|e⟩
  ·exact Or.inl ⟨i,j,m,e⟩
  ·exact Or.inr ⟨i,j,m,B.eq_symm_apply.mpr ((L.along _ _).trans e)⟩
 ·rintro (⟨i,j,m,e⟩|⟨i,j,m,e⟩)
  ·exact ⟨i,j,m,Or.inl e⟩
  ·exact ⟨i,j,m,Or.inr ((L.along _ _).symm.trans (B.eq_symm_apply.mp e))⟩
end Cuts
end LiftSix
namespace LiftSix
open Finset
open scoped Fin.CommRing
variable {m n:ℕ} [NeZero m] {u:Fin m} {d:ℕ} {A:Fin m→ ℤ}
lemma val_one (hm:3≤ m):(1:Fin m).val=1:= by
 rw[Fin.val_one',Nat.mod_eq_of_lt (by omega)]
lemma val_next {j:Fin m} (h:j.val+1< m):(j+1).val=j.val+1:= by
 rw[Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1< m by omega),Nat.mod_eq_of_lt h]
lemma at_low {i j:Fin m} (law:∀ r:Fin m, r∈AddSubgroup.zmultiples u↔d ∣ r.val)
  (hi:i.val< d) (hj:j.val< d) (h:j-i∈AddSubgroup.zmultiples u):i=j:= by
 have test {r s:Fin m} (hs:s.val< d) (e:r<s) (mem:s-r∈AddSubgroup.zmultiples u) :
   False:= by
  have dv:= (law _).mp mem
  rw[Fin.sub_val_of_le e.le] at dv
  exact (not_le.mpr (show s.val-r.val< d by omega)) (Nat.le_of_dvd (by omega) dv)
 rcases lt_trichotomy i j with e|e|e
 ·exact (test hj e h).elim
 ·exact e
 exact (test hi e (by simpa using (AddSubgroup.zmultiples u).neg_mem h)).elim
lemma invariant (law:∀ r:Fin m, r∈AddSubgroup.zmultiples u↔d ∣ r.val)
  (high:∀ j:Fin m, d≤ j.val→ A j=A (j+u)) :
  Function.Periodic A u:= by
 classical
 intro i
 by_cases hi:d≤ i.val
 ·exact (high i hi).symm
 let T:= univ.filter fun j:Fin m => j-i∈AddSubgroup.zmultiples u
 have mem (j:Fin m):j∈T↔j-i∈AddSubgroup.zmultiples u:= by simp [T]
 have su:∑ j∈T, A (j+u)=∑ j∈T, A j:= by
  apply sum_bijective (Equiv.addRight u) (Equiv.addRight u).bijective _ (fun j _ => rfl)
  intro j
  change j∈T↔j+u∈T
  rw[mem,mem,add_sub_right_comm]
  exact (add_mem_cancel_right (AddSubgroup.mem_zmultiples u)).symm
 have hz:∑ j∈T, (A (j+u)-A j)=0:= by rw[sum_sub_distrib,su,sub_self]
 rw[sum_eq_single i] at hz
 ·exact sub_eq_zero.mp hz
 ·intro j hj bad
  exact sub_eq_zero.mpr (high _ (by
   by_contra! h
   exact bad (at_low law (by omega) h ((mem _).mp hj)).symm)).symm
 ·intro h
  exact (h (by simp [T])).elim
lemma transfer (per:Function.Periodic A u) {i j:Fin m}
  (h:j - i∈AddSubgroup.zmultiples u):A j=A i:= by
 obtain ⟨z,hz⟩:= AddSubgroup.mem_zmultiples_iff.mp h
 have:= per.zsmul z i
 rw[hz,add_sub_cancel] at this
 exact this
lemma spread (hd:3≤ d)
  (law:∀ r:Fin m, r∈AddSubgroup.zmultiples u↔d ∣ r.val)
  (per:Function.Periodic A u)
  (step:∀ i:Fin m, i.val + 1< d→ A i=A (i+1)) :
  ∀ j, A j=A 0:= by
 have low (j:Fin m) (h:j.val< d):A j=A 0:= by
  obtain ⟨k,hk⟩:= j
  induction k with
  | zero => rfl
  | succ k ih =>
   have eq:(⟨k,Nat.lt_of_succ_lt hk⟩:Fin m)+1=⟨k+1,hk⟩:= by
    ext
    rw[val_next hk]
   rw[←eq,←step _ h]
   exact ih (by omega) (by exact Nat.lt_of_succ_lt h)
 intro j
 let i:Fin m:= ⟨Nat.mod j.val d,(Nat.mod_le _ _).trans_lt j.isLt⟩
 have h:j-i∈AddSubgroup.zmultiples u:= by
  rw[law,Fin.sub_val_of_le (show i≤ j from Nat.mod_le _ _)]
  exact Nat.dvd_sub_mod _
 exact (transfer per h).trans (low i (Nat.mod_lt _ (by omega)))
end LiftSix
namespace LiftSix
open scoped Fin.CommRing
open GridAux
variable {m n:ℕ} [NeZero m] {u:Fin m} {d:ℕ} {A B:Vec m}
def line (d:ℕ) (e:Bool) (j:Fin m):= j.val+1< d∧(Even j.val↔e=true)
structure Stroke (d:ℕ) (e:Bool) (X Y:Vec m):Prop where
 cross:∀ i, ¬line d e i→ ¬line d e (i-1)→ X i=Y i
 both:∀ i, line d e i→ X i=X (i+1)∧Y i=Y (i+1)
namespace Stroke
variable {e:Bool}
lemma cross_high (s:Stroke d e A B) (hd:3≤ d) (i:Fin m) (hi:d≤ i.val) :
  A i=B i:= by
 apply s.cross
 ·intro h; have:= h.1; omega
 ·intro h
  have:= h.1
  rw[Fin.val_sub_one_of_ne_zero (by intro h; rw[h] at hi; simp at hi; omega)] at this
  omega
lemma plain (h:∀ i:Fin m, i.val+1< d→ B i=B (i+1)) (j:Fin m)
  (hj:j.val< d):B j=B 0:= by
 obtain ⟨k,hk⟩:= j
 induction k with
 | zero => rfl
 | succ k ih =>
  have eq:(⟨k,Nat.lt_of_succ_lt hk⟩:Fin m)+1=⟨k+1,hk⟩:= by
   ext
   rw[val_next hk]
  rw[←eq,←h _ hj]
  exact ih _ (Nat.lt_of_succ_lt hj)
lemma all (hm:3≤ m) (hd:3≤ d) (hm':d≤ m)
  (law:LowLaw u d) (h:Stroke d true A B) (g:Stroke d false B (fun i => A (i+u))) :
  Uniform A (A 0)∧Uniform B (A 0):= by
 have high (j:Fin m) (hj:d≤ j.val):A j=A (j+u) :=
  (h.cross_high hd _ hj).trans (g.cross_high hd _ hj)
 have mid (i:Fin m) (hi:i.val+1< d):B i=B (i+1):= by
  by_cases he:Even i.val
  ·exact (h.both _ ⟨hi,iff_of_true he rfl⟩).2
  ·exact (g.both _ ⟨hi,iff_of_false he Bool.false_ne_true⟩).1
 have last:= g.cross 0 (by simp [line]) (by
  have vv:((0:Fin m)-1).val=m-1:= by
   rw[Fin.val_sub,val_one hm,Fin.val_zero,add_zero,Nat.mod_eq_of_lt (by omega)]
  intro e; have:= e.1; omega)
 have ha:Uniform A (A 0):= by
  have l:= law
  ·have per:= invariant l high
   apply spread hd l per
   intro i hi
   by_cases he:Even i.val
   ·exact (h.both _ ⟨hi,iff_of_true he rfl⟩).1
   ·have z:= (g.both _ ⟨hi,iff_of_false he Bool.false_ne_true⟩).2
    change A (i+u)=A (i+1+u) at z
    simpa only [per _] using z
 refine ⟨ha,?_⟩
 intro i
 by_cases lo:i.val< d
 ·exact (plain mid i lo).trans (last.trans (ha _))
 exact (h.cross_high hd i (not_lt.mp lo)).symm.trans (ha i)
end Stroke
end LiftSix
namespace LiftSix
open scoped Fin.CommRing
open GridAux Finset
variable {m d:ℕ} [NeZero m] {u:Fin m} {X A B:Vec m}
lemma minus_one_val (hm:3≤ m):(-1:Fin m).val=m-1:= by
 rw[←zero_sub,Fin.val_sub,val_one hm,Fin.val_zero,add_zero,Nat.mod_eq_of_lt (by omega)]
lemma low_miss (_hm:3≤ m) (hd:d≤ m) (law:LowLaw u d)
  {i:Fin m} (hi:i.val+1<d):(-1:Fin m)-i∉AddSubgroup.zmultiples u:= by
 intro e
 have z:= (AddSubgroup.zmultiples u).neg_mem e
 rw[neg_sub,sub_neg_eq_add,law,val_next (by omega)] at z
 exact (not_le.mpr hi) (Nat.le_of_dvd (by omega) z)
lemma most (hm:3≤ m) (hd:d≤ m) (law:LowLaw u d)
  (high:∀ j:Fin m, d≤ j.val→ j≠-1→ X j=X (j+u))
  (i:Fin m) (hi:i.val+1<d):X (i+u)=X i:= by
 classical
 let T:= univ.filter fun j:Fin m => j-i∈AddSubgroup.zmultiples u
 have mem (j:Fin m):j∈T↔j-i∈AddSubgroup.zmultiples u:= by simp [T]
 have su:∑ j∈T, X (j+u)=∑ j∈T, X j:= by
  apply sum_bijective (Equiv.addRight u) (Equiv.addRight u).bijective _ (fun j _ => rfl)
  intro j
  change j∈T↔j+u∈T
  rw[mem,mem,add_sub_right_comm]
  exact (add_mem_cancel_right (AddSubgroup.mem_zmultiples u)).symm
 have hz:∑ j∈T, (X (j+u)-X j)=0:= by rw[sum_sub_distrib,su,sub_self]
 rw[sum_eq_single i] at hz
 ·exact sub_eq_zero.mp hz
 ·intro j hj bad
  exact sub_eq_zero.mpr (high _ (by
   by_contra! h
   exact bad (at_low law (by omega) h ((mem _).mp hj)).symm) (by rintro rfl; exact low_miss hm hd law hi ((mem _).mp hj))).symm
 ·intro h
  exact (h (by simp [T])).elim
lemma Stroke.odd_start (hm:3≤ m) (hd:3≤ d) (dm:d≤ m) (od:Odd d)
  (law:LowLaw u d) (cap:Cap (-1) X A) (h:Stroke d true A B)
  (g:Stroke d false B (fun i => X (i+u))) :
  Uniform X (X 0)∧Uniform A (X 0)∧Uniform B (X 0):= by
 have neg:= minus_one_val hm
 have e:X (-1)=X 0:= by simpa using cap.left
 have f:A (-1)=A 0:= by simpa using cap.right
 have eq (i:Fin m) (ne:i≠-1) (nz:0< i.val):X i=A i :=
  cap.straight _ ne (by simpa using Fin.pos_iff_ne_zero.mp nz)
 have far (i:Fin m) (hi:d≤ i.val):A i=X (i+u) :=
  (h.cross_high hd _ hi).trans (g.cross_high hd _ hi)
 have high (i:Fin m) (hi:d≤ i.val) (ne:i≠-1):X i=X (i+u) :=
  (eq i ne (by omega)).trans (far i hi)
 have lo:= most hm dm law high
 have mid (i:Fin m) (hi:i.val+1< d):B i=B (i+1):= by
  by_cases he:Even i.val
  ·exact (h.both _ ⟨hi,iff_of_true he rfl⟩).2
  ·exact (g.both _ ⟨hi,iff_of_false he Bool.false_ne_true⟩).1
 have b0:B 0=X 0:= (g.cross 0 (by simp [line]) (by
  rw[zero_sub]; intro h; have:= h.1; omega)).trans (lo _ (by simp; omega))
 have row (i:Fin m) (hi:i.val+2< d):A i=A (i+1):= by
  by_cases he:Even i.val
  ·exact (h.both _ ⟨by omega,iff_of_true he rfl⟩).1
  have hv:= val_next (j:=i) (by omega)
  have k:= (g.both i ⟨by omega,iff_of_false he Bool.false_ne_true⟩).2
  change X (i+u)=X (i+1+u) at k
  have a:0< i.val:= Nat.pos_of_ne_zero (by intro h; apply he; rw[h]; decide)
  rw[lo i (by omega),lo (i+1) (by omega),eq _ (by omega) a,eq _ (by omega) (by omega)] at k
  exact k
 have ra (i:Fin m) (hi:i.val+1<d):A i=A 0 :=
  plain (d:=d-1) (fun j hj => row _ (by omega)) _ (by omega)
 let t:Fin m:= ⟨d-1,by omega⟩
 have tv:t.val=d-1:= rfl
 have tv':(t-1).val=d-2:= by rw[Fin.val_sub_one_of_ne_zero (by rw[Ne,Fin.ext_iff,tv,Fin.val_zero]; omega),tv]; omega
 have edge:X (t+u)=A 0:= by
  have z:= (g.both (t-1) ⟨by omega,iff_of_false (by
   rw[Nat.even_iff]; rw[Nat.odd_iff] at od; omega) Bool.false_ne_true⟩).2
  change X (t-1+u)=X (t-1+1+u) at z
  rw[sub_add_cancel,lo _ (by omega),eq (t-1) (by omega) (by omega),ra _ (by omega)] at z
  exact z.symm
 have endval:A t=X 0:= by
  refine (h.cross t (fun z => by have:= z.1; omega) (fun z => ?_)).trans
   ((plain mid t (by omega)).trans b0)
  have e:= z.2.mpr rfl
  rw[Nat.even_iff] at e
  rw[Nat.odd_iff] at od
  omega
 have base:A 0=X 0:= by
  by_cases same:t=-1
  ·rw[same,f] at endval; exact endval
  have tx:= (eq t same (by omega)).trans endval
  have nx:X (-1+u)=A 0:= (far _ (by omega)).symm.trans f
  have calcDiff (i:Fin m) :
    X (i+u)-X i=(if i=t then A 0-X 0 else 0) + (if i= -1 then A 0-X 0 else 0):= by
   by_cases it:i=t
   ·subst i; simp [same,tx,edge]
   by_cases ineg:i= -1
   ·subst i; simp [it,e,nx]
   rw[ite_eq_right it,ite_eq_right ineg,add_zero,sub_eq_zero]
   by_cases lh:i.val+1< d
   ·exact lo i lh
   exact (high i (by omega) ineg).symm
  have s:∑ i, (X (i+u)-X i)=0:= by
   rw[sum_sub_distrib,sub_eq_zero]
   exact Equiv.sum_comp (Equiv.addRight u) X
  simp_rw[calcDiff] at s
  rw[sum_add_distrib] at s
  simp at s
  omega
 have same:X=A:= by
  funext i
  by_cases b:i=-1
  ·rw[b,e,f,base]
  by_cases b:i=0
  ·rw[b,base]
  exact eq _ ‹i≠-1› (Fin.pos_iff_ne_zero.mpr b)
 subst A
 have ha:= all hm hd dm law h g
 exact ⟨ha.1,ha⟩
end LiftSix
namespace LiftSix
open Equiv GridAux
open scoped Fin.CommRing
variable {m n:ℕ} [NeZero m] {D:Cuts n m} {F:ℕ→ Vec m}
structure Route (D:Cuts n m) (F:ℕ→ Vec m):Prop where
 pass:∀ i, i< n→ ∀ j, ¬ D.mark i j→ ¬ D.mark i (j-1)→ F i j=F (i+1) j
 side:∀ i j, D.mark i j→ F i j=F i (j+1)∧F (i+1) j=F (i+1) (j+1)
namespace Cuts
def pick (D:Cuts n m) (k:ℕ):= if h:k< D.u.length then D.u[k] else n-2
lemma pick_lt {k:ℕ} (h:k< D.u.length):D.pick k=D.u[k]:= dite_eq_left h
lemma pick_end (D:Cuts n m):D.pick D.u.length=n-2:= dite_eq_right (by omega)
lemma chain {i j:ℕ} (hi:i<j) (hj:j≤ D.u.length):D.pick i< D.pick j:= by
 have ei:= pick_lt (D:=D) (k:=i) (by omega)
 rw[ei]
 rcases hj.eq_or_lt with rfl|t
 ·rw[pick_end]
  have:= D.short D.u[i] (List.getElem_mem _)
  omega
 rw[pick_lt t]
 exact List.pairwise_iff_getElem.mp D.sorted _ _ _ _ hi
lemma inj {i j:ℕ} (hi:i≤ D.u.length) (hj:j≤ D.u.length)
  (he:D.pick i=D.pick j):i=j:= by
 rcases lt_trichotomy i j with t|t|t
 ·exact (chain t hj).ne he |>.elim
 ·exact t
 ·exact (chain t hi).ne he.symm |>.elim
lemma bound (D:Cuts n m) (k:ℕ):D.pick k≤ n-2:= by
 unfold pick
 split
 next h => have:= D.short D.u[k] (List.getElem_mem _); omega
 exact le_rfl
lemma step_level (D:Cuts n m) (k:ℕ) :
  D.level (k+1)=D.level k + 1∨D.level k=D.level (k+1) + 1:= by
 cases e:D.sign <;> by_cases hk:Even k <;> simp [level,Nat.even_add_one,hk,e]
lemma unique_pre {k:ℕ} (hk:k< D.u.length) (j:Fin m) :
  D.mark D.u[k] j↔j=(D.level k:Fin m):= by
 have:= D.short D.u[k] (List.getElem_mem _)
 constructor
 ·rintro (⟨l,hl,e,z⟩|h|h)
  ·have h:= inj (D:=D) hl.le hk.le (by rw[pick_lt hl,pick_lt hk,e])
   subst l
   exact z
  ·omega
  ·omega
 exact fun e => Or.inl ⟨k,hk,rfl,e⟩
lemma first (D:Cuts n m) (hn:3≤ n) (j:Fin m) :
  D.mark (n-2) j↔line D.d true j:= by
 have hp:¬D.pre (n-2) j:= fun h => by have:= pre_lt h; omega
 simp [mark,hp,line,show n-2+2=n by omega,show n-2+1≠n by omega]
lemma second (D:Cuts n m) (hn:3≤ n) (j:Fin m) :
  D.mark (n-1) j↔line D.d false j:= by
 have hp:¬D.pre (n-1) j:= fun h => by have:= pre_lt h; omega
 simp [mark,hp,line,show n-1+2≠n by omega,show n-1+1=n by omega]
end Cuts
namespace Route
variable (h:Route D F)
include h
lemma no_change {i:ℕ} (hi:i+2< n) (e:i∉D.u):F i=F (i+1):= by
 have nm (j:Fin m):¬ D.mark i j:= by
  rintro (⟨k,hk,rfl,_⟩|t|t)
  ·exact e (List.getElem_mem _)
  ·omega
  ·omega
 exact funext (fun j => h.pass _ (by omega) _ (nm j) (nm _))
lemma gap {i j:ℕ} (hi:i≤ j) (hj:j≤ n-2)
  (he:∀ l, i≤ l→ l< j→ l∉D.u):F i=F j:= by
 induction j, hi using Nat.le_induction with
 | base => rfl
 | succ j h₁ ih =>
  rw[←h.no_change (i:=j) (by omega) (he j h₁ (by omega))]
  exact ih (by omega) (fun l a b => he _ a (by omega))
lemma enter:F 0=F (D.pick 0):= by
 apply h.gap (Nat.zero_le _) (D.bound _)
 intro j hj ej hmem
 obtain ⟨k,hk,rfl⟩:= List.getElem_of_mem hmem
 rw[←Cuts.pick_lt hk] at ej
 rcases Nat.eq_zero_or_pos k with rfl|hp
 ·omega
 have:= Cuts.chain hp hk.le
 omega
lemma advance {k:ℕ} (hk:k< D.u.length):F (D.u[k]+1)=F (D.pick (k+1)):= by
 have inc:= Cuts.chain (show k<k+1 by omega) hk
 rw[Cuts.pick_lt hk] at inc
 apply h.gap inc (D.bound _)
 intro j hj ej hmem
 obtain ⟨l,hl,rfl⟩:= List.getElem_of_mem hmem
 rw[←Cuts.pick_lt hl] at ej
 rw[←Cuts.pick_lt hl,←Cuts.pick_lt hk] at hj
 by_cases e:l< k+1
 ·rcases (show l=k∨l<k by omega) with rfl|t
  ·omega
  have:= Cuts.chain t hk.le; omega
 ·rcases (show l=k+1∨k+1<l by omega) with rfl|t
  ·omega
  have:= Cuts.chain t hl.le; omega
lemma extra {k:ℕ} (hk:k< D.u.length) :
  Cap (D.level k:Fin m) (F (D.pick k)) (F (D.pick (k+1))):= by
 rw[Cuts.pick_lt hk,←h.advance hk]
 have u:= h.side _ _ ((Cuts.unique_pre hk _).mpr rfl)
 refine ⟨u.1,u.2,?_⟩
 intro j e g
 apply h.pass _ (by have:= D.short _ (List.getElem_mem hk); omega)
 ·rwa [Cuts.unique_pre hk]
 ·rwa [Cuts.unique_pre hk,sub_eq_iff_eq_add]
end Route
end LiftSix
namespace LiftSix
open Equiv GridAux
open scoped Fin.CommRing
variable {m n:ℕ} [NeZero m] {D:Cuts n m} {F:ℕ→ Vec m}
namespace Route
variable (h:Route D F)
include h
lemma headstroke (hn:3≤ n):Stroke D.d true (F (n-2)) (F (n-1)):= by
 have z:n-1=n-2+1:= by omega
 rw[z]
 constructor
 ·intro i e f
  apply h.pass _ (by omega)
  ·rwa [D.first hn]
  ·rwa [D.first hn]
 ·intro i e
  exact h.side _ _ ((D.first hn _).mpr e)
lemma tailstroke (hn:3≤ n):Stroke D.d false (F (n-1)) (F n):= by
 have z:n-1+1=n:= by omega
 constructor
 ·intro i e f
  have w:= h.pass (n-1) (by omega) i (by rwa [D.second hn]) (by rwa [D.second hn])
  rwa [z] at w
 ·intro i e
  have:= h.side _ _ ((D.second hn _).mpr e)
  rwa [z] at this
lemma early {c:ℤ} (a:∀ k≤ D.u.length, Uniform (F (D.pick k)) c) :
  ∀ i≤ n-2, Uniform (F i) c:= by
 intro i hi
 induction i with
 | zero => rw[h.enter]; exact a _ (Nat.zero_le _)
 | succ i ih =>
  by_cases he:i∈D.u
  ·obtain ⟨k,hk,rfl⟩:= List.getElem_of_mem he
   rw[h.advance hk]
   exact a _ hk
  rw[←h.no_change (by omega) he]
  exact ih (by omega)
lemma compress (even:Even D.u.length) (hm:3≤ m) (hn:3≤ n) :
  F 0 0=F 0 1∧(∀ j, j≠0→ j≠1→ F 0 j=F (n-2) j) ∧
   ∀ c, Uniform (F 0) c→ ∀ i≤ n-2, Uniform (F i) c:= by
 let W:Vec m:= fun j => if j=0∨j=1 then F 0 0 else F (n-2) j
 let r:= D.u.length
 let V:ℕ→ Vec m:= fun i => if i≤ r then F (D.pick i) else W
 have v0:V 0=F 0:= by simp [V,←h.enter]
 have vr:V r=F (n-2):= by simp [V,r,Cuts.pick_end]
 have ve:V (r+1)=W:= ite_eq_right (by omega)
 have step (i:ℕ) (hi:i≤ r):Cap (D.level i:Fin m) (V i) (V (i+1)):= by
  rcases hi.eq_or_lt with rfl|e
  ·rw[vr,ve,show D.level r=0 by simp [Cuts.level,r,even],Int.cast_zero]
   have ha:= (h.headstroke hn).both 0 (by simp [line]; have:= D.dmin; omega)
   refine ⟨ha.1,?_,?_⟩
   ·simp [W]
   ·intro j a b
    rw[zero_add] at b
    simp [W,a,b]
  ·simp only [V,ite_eq_left e.le,ite_eq_left (show i+1≤r from e)]
   exact h.extra e
 obtain ⟨cap,restore⟩:= trace_close hm r D.level V
  (by simp [Cuts.level,r,even]) (fun i _ => D.step_level i) step
 rw[v0,ve,show D.level 0=0 by simp [Cuts.level,even],Int.cast_zero] at cap
 rw[v0,ve] at restore
 have eq (j:Fin m) (h₁:j≠0) (h₂:j≠1):F 0 j=F (n-2) j:= by
  rw[cap.straight _ h₁ (by simpa using h₂)]
  simp [W,h₁,h₂]
 refine ⟨by simpa using cap.left,eq,?_⟩
 intro c hc
 have hw:Uniform W c:= by
  intro j
  unfold W
  split
  ·exact hc _
  next e => exact (eq _ (not_or.mp e).1 (not_or.mp e).2).symm.trans (hc _)
 apply h.early
 intro k hk
 have:= restore c hc hw k (by unfold r; omega)
 exact (show V k=F (D.pick k) from ite_eq_left hk) ▸ this
lemma compressed (even:Even D.u.length) (hm:3≤ m) (hn:3≤ n):Stroke D.d true (F 0) (F (n-1)):= by
 obtain ⟨e,same,_⟩:= h.compress even hm hn
 have low:line D.d true (0:Fin m):= by simp [line]; have:= D.dmin; omega
 have a:= h.headstroke hn
 constructor
 ·intro i h₁ h₂
  rw[same i (fun e => h₁ (e.symm ▸ low)) (by intro w; apply h₂; rwa [w,sub_self])]
  exact a.cross i h₁ h₂
 ·intro i act
  have b:= a.both _ act
  refine ⟨?_,b.2⟩
  by_cases he:i=0
  ·simpa [he] using e
  have pos:0< i.val:= Fin.pos_iff_ne_zero.mpr he
  have ev:= act.2.mpr rfl
  rw[Nat.even_iff] at ev
  have:= D.dmax
  have:= act.1
  have v:= val_next (j:=i) (by omega)
  have o:= val_one hm
  rw[same i he (by omega),same (i+1) (by rw[Ne,Fin.ext_iff,v,Fin.val_zero]; omega) (by rw[Ne,Fin.ext_iff,v,o]; omega)]
  exact b.1
end Route
end LiftSix
namespace LiftSix
open Equiv GridAux
open scoped Fin.CommRing
variable {m n:ℕ} [NeZero m] {D:Cuts n m} {A Q:Type} [AddCommGroup A]
  {a:A} {π:A→ Q} {B:Perm A} {L:Board a π B n m}
lemma Fits.horizontal (w:Fits D L):Horizontal a B (D.atPoint L):= by
 intro f pass l r
 let F (i:ℕ):Vec m:= fun j => f (L.pos i j)
 have h:Route D F:= by
  constructor
  ·intro i hi j u v
   dsimp [F]
   rw[← L.along]
   apply pass
   ·rwa [Cuts.point_iff _ _ hi]
   ·rwa [L.prev,Cuts.point_iff _ _ hi]
  ·intro i j x
   have h:D.atPoint L (L.pos i j):= ⟨i,j,x,rfl⟩
   have y:= l _ h
   have z:= r _ h
   rw[L.up] at y
   rw[L.along,L.up] at z
   exact ⟨y,z⟩
 have hs:F n=fun j => F 0 (j + L.twist):= funext fun j => congrArg f (L.seam j)
 have ht:= h.tailstroke L.three
 rw[hs] at ht
 by_cases e:Even D.u.length
 ·obtain ⟨top,endrow⟩:= Stroke.all L.width D.dmin D.dmax w.law
   (h.compressed e L.width L.three) ht
  have unif:∀ x, f x=F 0 0:= by
   intro x
   obtain ⟨i,hi,j,rfl⟩:= L.onto x
   rcases (show i=n-1∨i≤ n-2 by omega) with rfl|z
   ·exact endrow j
   exact (h.compress e L.width L.three).2.2 _ top i z j
  exact fun x y => (unif x).trans (unif y).symm
 have odd:= Nat.not_even_iff_odd.mp e
 let k:= D.u.length-1
 have endk:k+1=D.u.length:= by rw[Nat.odd_iff] at odd; unfold k; omega
 have ke:Even k:= by rw[← endk,Nat.odd_add_one,Nat.not_odd_iff_even] at odd; exact odd
 let V:= fun i => F (D.pick i)
 have ve:V (k+1)=F (n-2):= by simp [V,endk,Cuts.pick_end]
 have vs:V 0=F 0:= h.enter.symm
 obtain ⟨cap,restore⟩:= trace_close L.width k D.level V
  (by simp [Cuts.level,ke]) (fun i _ => D.step_level i)
   (fun i hi => h.extra (show i< D.u.length by omega))
 rw[vs,ve,show D.level 0=-1 by simp [Cuts.level,e],Int.cast_neg,Int.cast_one] at cap
 rw[vs,ve] at restore
 obtain ⟨top,beg,endrow⟩:= Stroke.odd_start L.width D.dmin D.dmax D.odd w.law
  cap (h.headstroke L.three) ht
 have unif:∀ x, f x=F 0 0:= by
  intro x
  obtain ⟨i,hi,j,rfl⟩:= L.onto x
  rcases (show i=n-1∨i≤ n-2 by omega) with rfl|z
  ·exact endrow j
  exact h.early (fun l hl => restore _ top beg l (by omega)) i z j
 exact fun x y => (unif x).trans (unif y).symm
namespace Cuts
lemma pre_unique {i:ℕ} {j r:Fin m} (hj:D.pre i j) (hr:D.pre i r):j=r:= by
 obtain ⟨k,hk,rfl,rfl⟩:= hj
 exact ((unique_pre hk _).mp (Or.inl hr)).symm
lemma no_stack {i:ℕ} {j:Fin m} (hm:3≤ m) (h:D.mark i j) :
  ¬ D.mark i (j+1):= by
 have o:j≠j+1:= (three_ne hm j).1
 rcases h with h|(⟨x,y,z⟩|⟨x,y,z⟩)
 ·have:= pre_lt h
  rintro (e|e|e)
  ·exact o (pre_unique h e)
  ·omega
  ·omega
 ·have:= val_next (j:=j) (y.trans_le D.dmax)
  rw[Nat.even_iff] at z
  rintro (e|⟨_,_,e⟩|e)
  ·have:= pre_lt e; omega
  ·rw[Nat.even_iff] at e; omega
  ·omega
 ·have:= val_next (j:=j) (y.trans_le D.dmax)
  rw[Nat.odd_iff] at z
  rintro (e|e|⟨_,_,e⟩)
  ·have:= pre_lt e; omega
  ·omega
  ·rw[Nat.odd_iff] at e; omega
lemma vertical_free (D:Cuts n m) (L:Board a π B n m) (x:A) (h:D.atPoint L x) :
  ¬ D.atPoint L (x+a):= by
 obtain ⟨i,j,hm,rfl⟩:= h
 rw[L.up,point_iff _ _ (Cuts.lt hm)]
 exact no_stack L.width hm
lemma neighbor {k i:ℕ} (hk:k< D.u.length) (hi:i< D.u.length)
  (e:D.u[k]+1=D.u[i]):i=k+1:= by
 rw[←pick_lt hk,←pick_lt hi] at e
 rcases lt_trichotomy i k with t|t|t
 ·have:= chain t hk.le; omega
 ·subst i; omega
 by_contra ne
 have:= chain (show k<k+1 by omega) hk
 have:= chain (show k+1< i by omega) hi.le
 omega
lemma last_extra {k:ℕ} (hk:k< D.u.length) (h:D.u[k]+3=n) :
  k+1=D.u.length:= by
 by_contra ne
 have:= chain (D:=D) (i:=k) (j:=k+1) (by omega) hk
 rw[pick_lt hk,pick_lt (show k+1< D.u.length by omega)] at this
 have:= D.short D.u[k+1] (List.getElem_mem _)
 omega
lemma adjacent {i:ℕ} {j:Fin m} (hm:3≤ m) (h:D.mark i j) :
  ¬ D.mark (i+1) j:= by
 rintro g
 rcases h with ⟨k,hk,rfl,rfl⟩|⟨e,w,p⟩|⟨e,w,p⟩
 ·rcases g with ⟨l,hl,eq,d⟩|⟨x,y,z⟩|⟨x,y,z⟩
  ·have:= neighbor hk hl eq.symm
   subst l
   have one:(1:Fin m)≠0:= by rw[Ne,Fin.ext_iff,val_one hm,Fin.val_zero]; omega
   rcases D.step_level k with a|a
   ·rw[a,Int.cast_add,Int.cast_one] at d; simp [one] at d
   ·rw[a,Int.cast_add,Int.cast_one] at d; simp [one] at d
  ·have q:= last_extra hk x
   have e:D.level k=1∨D.level k=-1:= by
    cases d:D.sign <;> by_cases p:Even k <;> norm_num [level,←q,Nat.even_add_one,p,d]
   rcases e with e|e
   ·rw[e,Int.cast_one,val_one hm] at z; simp at z
   ·have mval:((-1:ℤ):Fin m).val=m-1:= by
     rw[Int.cast_neg,Int.cast_one,←zero_sub,Fin.val_sub,val_one hm,Fin.val_zero,add_zero,
      Nat.mod_eq_of_lt (by omega)]
    rw[e,mval] at y
    have:= D.dmax; omega
  ·have:= D.short D.u[k] (List.getElem_mem _); omega
 ·rcases g with g|g|⟨_,_,z⟩
  ·have:= pre_lt g; omega
  ·omega
  exact (Nat.not_even_iff_odd.mpr z) p
 ·have:= Cuts.lt g; omega
end Cuts
lemma Fits.same_free (w:Fits D L) (x:A) (h:D.atPoint L x):¬D.atPoint L (B x):= by
 obtain ⟨i,j,h,rfl⟩:= h
 rw[L.along]
 have hn:= L.three
 rcases (show i+1≤ n from Cuts.lt h).eq_or_lt with e|t
 ·rw[e,L.seam,Cuts.point_iff _ _ (show 0<n by omega)]
  rcases h with h|h|⟨_,x,y⟩
  ·have:= Cuts.pre_lt h; omega
  ·omega
  rintro (g|g|g)
  ·exact w.wrap _ _ g rfl _ x y rfl
  ·omega
  ·omega
 rw[Cuts.point_iff _ _ t]
 exact Cuts.adjacent L.width h
end LiftSix
namespace LiftSix
open Equiv SimpleGraph GridAux
variable {A Q:Type} [AddCommGroup A] {a:A} {B C:Perm A} {G:SimpleGraph A}
  {π:A→ Q} {n m:ℕ} [NeZero m]
lemma Board.no_same (L:Board a π B n m) (x:A):π (B x)≠π x:= by
 obtain ⟨i,hi,j,rfl⟩:= L.onto x
 rw[L.along,L.proj,L.proj]
 intro h
 rcases (show i+1≤n from hi).eq_or_lt with e|e
 ·rw[e,L.same] at h
  have:= L.inj _ _ (by omega) hi h
  have:= L.three; omega
 have:= L.inj _ _ e hi h; omega
lemma Board.no_back (L:Board a π B n m) (x:A):B (B x)≠x:= by
 intro h
 obtain ⟨i,hi,j,rfl⟩:= L.onto x
 rcases (show i+1≤n from hi).eq_or_lt with e|e
 ·rw[L.along,e,L.seam,L.along] at h
  have:= L.three
  have:= (L.exact (by omega) hi h).1; omega
 rw[L.along,L.along] at h
 rcases (show i+2≤n from e).eq_or_lt with t|t
 ·rw[t,L.seam] at h
  have:= L.three
  have:= (L.exact (by omega) hi h).1; omega
 have:= (L.exact t hi h).1; omega
lemma Board.no_vert (L:Board a π B n m) (x:A):x+a+a≠x:= by
 obtain ⟨i,hi,j,rfl⟩:= L.onto x
 rw[L.up,L.up]
 exact fun e => (three_ne L.width j).2.2 (L.rows _ e).symm
def pair {α:Type} (b c:α):Fin 2→ α:= ![b,c]
def action (a:A) (p:Fin 2→ Perm A):Option (Fin 2)→ A→ A
 | none => fun x => x+a
 | some i => p i
def Unique (a:A) (p:Fin 2→ Perm A):Prop :=
 ∀ c d x y, s(x,action a p c x)=s(y,action a p d y)→ c=d∧x=y
lemma initial [Fintype A] (w:Frame a B C G) (L:Board a π B n m) (R:Board a π C n m) :
  Unique a (pair B C)∧∃ F:Paint G (Option (Fin 2)),
   ∀ c x, (F.factor c).Adj x (action a (pair B C) c x):= by
 let p:= pair B C
 have dis (i j:Fin 2) (x:A) (h:p i x=p j x):i=j:= by
  fin_cases i <;> fin_cases j
  ·rfl
  ·exact ((w.sep x).1 h).elim
  ·exact ((w.sep x).1 h.symm).elim
  ·rfl
 have rev (i j:Fin 2) (x:A):p i (p j x)≠x:= by
  fin_cases i <;> fin_cases j
  ·exact L.no_back x
  ·exact fun e => (w.swap.sep x).2 (B.eq_symm_apply.mpr e)
  ·exact fun e => (w.sep x).2 (C.eq_symm_apply.mpr e)
  ·exact R.no_back x
 have sep (i:Fin 2) (x:A):π (p i x)≠π x:= by
  fin_cases i
  ·exact L.no_same x
  ·exact R.no_same x
 have hit (x:A) (c d:Option (Fin 2)) :
   action a p c x=action a p d x→ c=d:= by
  intro e
  cases c with
  | none =>
   cases d with
   | none => rfl
   | some j => exact (sep j x ((congrArg π e.symm).trans (L.col_step x))).elim
  | some i =>
   cases d with
   | none => exact (sep i x ((congrArg π e).trans (L.col_step x))).elim
   | some j => exact congrArg some (dis i j x e)
 have back (x:A) (c d:Option (Fin 2)):action a p c (action a p d x)≠x:= by
  cases c with
  | none =>
   cases d with
   | none => exact L.no_vert x
   | some j => exact fun e => sep j x ((L.col_step _).symm.trans (congrArg π e))
  | some i =>
   cases d with
   | none => exact fun e => sep i (x+a) ((congrArg π e).trans (L.col_step x).symm)
   | some j => exact rev i j x
 constructor
 ·intro c d x y e
  rcases Sym2.eq_iff.mp e with ⟨rfl,u⟩|⟨u,v⟩
  ·exact ⟨hit _ _ _ u,rfl⟩
  ·exact (back x d c (by rw[v,u.symm])).elim
 have inj (c:Option (Fin 2)):Function.Injective (action a p c):= by
  cases c with
  | none => exact fun _ _ e => add_right_cancel e
  | some i => exact (p i).injective
 apply paint_by_arcs (action a p) (fun c => Finite.surjective_of_injective (inj c)) inj hit back
 intro x y
 rw[w.adj]
 constructor
 ·rintro (e|e|e|e|e|e)
  ·exact ⟨none,Or.inl e.symm⟩
  ·exact ⟨none,Or.inr e.symm⟩
  ·exact ⟨some 0,Or.inl e.symm⟩
  ·exact ⟨some 0,Or.inr e.symm⟩
  ·exact ⟨some 1,Or.inl e.symm⟩
  ·exact ⟨some 1,Or.inr e.symm⟩
 ·rintro ⟨_|i,e⟩
  ·exact e.elim (fun h => Or.inl h.symm) (fun h => Or.inr (Or.inl h.symm))
  fin_cases i
  ·exact Or.inr (Or.inr (e.elim (fun h => Or.inl h.symm) (fun h => Or.inr (Or.inl h.symm))))
  exact Or.inr (Or.inr (Or.inr (Or.inr (e.imp Eq.symm Eq.symm))))
end LiftSix
namespace LiftSix
open GridAux HamDecomp SimpleGraph
variable {A:Type} [AddCommGroup A] {τ:A} {p:Fin 2→ Equiv.Perm A}
  {M:Fin 2→ A→ Prop}
def Legal (τ:A) (p:Fin 2→ Equiv.Perm A) (M:Fin 2→ A→ Prop):Prop :=
 (∀ i x, M i x→ p i x + τ=p i (x+τ))∧True ∧
 (∀ i x, M i x→ ¬M i (x+τ)) ∧
 (∀ i j x y z, M i x→ M j y→ (x=z∨p i x=z) →
  (y=z∨p j y=z)→ i=j∧x=y)
def panel (τ:A) (p:Fin 2→ Equiv.Perm A) (i:Fin 2) (x:A) :
  Tile (A) (Option (Fin 2)) :=
 ⟨x,p i x,(fun t => t+τ) x,(fun t => t+τ) (p i x),some i,none⟩
lemma Unique.same_edge (hu:Unique τ p) (c d:Option (Fin 2)) (x y:A) :
  s(x,action τ p c x)=s(y,action τ p d y)↔c=d∧x=y:= by
 exact ⟨hu _ _ _ _,fun ⟨h,e⟩ => by rw[h,e]⟩
lemma Legal.classify (leg:Legal τ p M) (hu:Unique τ p) {i:Fin 2} {x:A}
  (hm:M i x) (c:Option (Fin 2)) (u:A) :
  (panel τ p i x).touch u (action τ p c u) ↔
   (c=some i∧(u=x∨u=(fun t => t+τ) x)) ∨
   (c=none∧(u=x∨u=p i x)):= by
 rw[Tile.touch_iff]
 simp only [panel]
 have ha:= hu.same_edge c (some i) u x
 have hb:= hu.same_edge c (some i) u ((fun t => t+τ) x)
 have hc:= hu.same_edge c none u x
 have hd:= hu.same_edge c none u (p i x)
 simp only [action] at ha hb hc hd ⊢
 rw[leg.1 _ _ hm,ha,hb,hc]
 rw[← leg.1 _ _ hm,hd]
 tauto
lemma Legal.same_mark (leg:Legal τ p M) (hu:Unique τ p)
  {i j:Fin 2} {x y:A} (hi:M i x) (hj:M j y)
  (c:Option (Fin 2)) (u:A)
  (a:(panel τ p i x).touch u (action τ p c u))
  (b:(panel τ p j y).touch u (action τ p c u)):i=j∧x=y:= by
 rw[leg.classify hu hi] at a
 rw[leg.classify hu hj] at b
 cases c with
 | none =>
  simp only [reduceCtorEq,false_and,true_and,false_or] at a b
  exact leg.2.2.2 i j x y u hi hj (a.imp Eq.symm Eq.symm) (b.imp Eq.symm Eq.symm)
 | some t =>
  simp only [Option.some.injEq,reduceCtorEq,false_and,or_false] at a b
  obtain ⟨rfl,a⟩:= a
  obtain ⟨rfl,b⟩:= b
  refine ⟨rfl,?_⟩
  rcases a with a|a <;> rcases b with b|b
  ·exact a.symm.trans b
  ·exact (leg.2.2.1 _ _ hj ((a.symm.trans b) ▸ hi)).elim
  ·exact (leg.2.2.1 _ _ hi ((b.symm.trans a) ▸ hj)).elim
  ·exact add_right_cancel (a.symm.trans b)
lemma Legal.unique (leg:Legal τ p M) (hu:Unique τ p)
  {i j:Fin 2} {x y:A} (hi:M i x) (hj:M j y)
  (u v:A) (a:(panel τ p i x).touch u v)
  (b:(panel τ p j y).touch u v):i=j∧x=y:= by
 have arc:∃ c w, s(u,v)=s(w,action τ p c w):= by
  rw[Tile.touch_iff] at a
  simp only [panel] at a
  rcases a with a|a|a|a
  ·exact ⟨some i,x,a⟩
  ·exact ⟨some i,(fun t => t+τ) x,by rw[leg.1 _ _ hi] at a; exact a⟩
  ·exact ⟨none,x,a⟩
  ·exact ⟨none,p i x,a⟩
 obtain ⟨c,w,e⟩:= arc
 apply leg.same_mark hu hi hj c w
 ·rwa [Tile.touch_iff,e,← Tile.touch_iff] at a
 ·rwa [Tile.touch_iff,e,← Tile.touch_iff] at b
end LiftSix
namespace LiftSix
open HamDecomp GridAux SimpleGraph Equiv
variable {A:Type} [AddCommGroup A] [Fintype A] {τ:A} {p:Fin 2→ Perm A}
  {M:Fin 2→ A→ Prop} {G:SimpleGraph A}
theorem switches (hu:Unique τ p) (F:Paint G (Option (Fin 2)))
  (ha:∀ c x, (F.factor c).Adj x (action τ p c x)) (legal:Legal τ p M)
  (hh:∀ i, Horizontal τ (p i) (M i))
  (hv:∀ f:A→ ℤ, (∀ x, (∀ i y, M i y→ y≠x∧p i y≠x)→ f x=f (x+τ)) →
   (∀ i x, M i x→ f x=f (p i x)) →
   (∀ i x, M i x→ f (x+τ)=f (p i x+τ))→ ∀ x y, f x=f y) :
  PermDecomp G 3:= by
 classical
 let I:= {u:Fin 2 × (A) // M u.1 u.2}
 let r:I→ Tile (A) (Option (Fin 2)):= fun u => panel τ p u.val.1 u.val.2
 have ready:∀ t, (r t).painted F (r t).h (r t).v:= by
  rintro ⟨⟨i,x⟩,hx⟩
  refine ⟨ha (some i) x,?_,ha none x,ha none (p i x)⟩
  change (F.factor (some i)).Adj ((fun t => t+τ) x) ((fun t => t+τ) (p i x))
  dsimp only
  rw[legal.1 i x hx]
  exact ha (some i) _
 have dis:∀ i j x y, (r i).touch x y→ (r j).touch x y→ i=j:= by
  rintro ⟨⟨i,z⟩,hz⟩ ⟨⟨j,w⟩,hw⟩ x y a b
  obtain ⟨e,u⟩:= legal.unique hu (i:=i) (j:=j) (x:=z) (y:=w) hz hw x y a b
  exact Subtype.ext (Prod.ext e u)
 obtain ⟨E,done,keep⟩:= flip_all F r ready dis
 have changed (i) (x) (m:M i x) :
   (panel τ p i x).painted E none (some i):= done ⟨(i,x),m⟩
 have unchanged (c:Option (Fin 2)) (x:A)
   (h:∀ i y, M i y→ ¬ ((c=some i∧(x=y∨x=(fun t => t+τ) y)) ∨
    (c=none∧(x=y∨x=p i y)))):(E.factor c).Adj x (action τ p c x):= by
  refine ⟨(ha c x).1,(keep x (action τ p c x) ?_).trans (ha c x).2⟩
  rintro ⟨⟨i,y⟩,m⟩ ht
  exact h i y m ((legal.classify hu (i:=i) (x:=y) m c x).mp ht)
 apply E.perm (finSuccEquiv 2)
 intro c
 apply int_connected
 intro f hf
 cases c with
 | none =>
  apply hv f
  ·intro x h
   apply hf
   apply unchanged none x
   intro i y m eq
   rcases eq with ⟨e,_⟩|⟨_,e|e⟩
   ·cases e
   ·exact (h i y m).1 e.symm
   ·exact (h i y m).2 e.symm
  ·exact fun i x m => hf _ _ (changed i x m).1
  ·intro i x m
   exact hf _ _ (changed i x m).2.1
 | some i =>
  apply hh i f
  ·intro x n h
   apply hf
   apply unchanged (some i) x
   intro j y m eq
   rcases eq with ⟨e,u⟩|⟨e,_⟩
   ·obtain rfl:= Option.some.inj e
    rcases u with rfl|u
    ·exact n m
    ·exact h ((show y=x-τ from (eq_sub_iff_add_eq.mpr u.symm)) ▸ m)
   ·cases e
  ·exact fun x m => hf _ _ (changed i x m).2.2.1
  ·exact fun x m => hf _ _ (changed i x m).2.2.2
end LiftSix
namespace LiftSix
open Equiv
variable {A Q:Type} [AddCommGroup A] {a:A} {π:A→ Q} {B C:Perm A}
  {G:SimpleGraph A} {n m:ℕ} [NeZero m]
omit [AddCommGroup A] in
lemma single_hit {P:Perm A} {M:A→ Prop} (h:∀ x, M x→ ¬M (P x))
  {x y z:A} (u:M x) (v:M y) (s:x=z∨P x=z) (t:y=z∨P y=z):x=y:= by
 rcases s with rfl|rfl <;> rcases t with e|e
 ·exact e.symm
 ·exact (h y v (e.symm ▸ u)).elim
 ·exact (h x u (e ▸ v)).elim
 exact (P.injective e).symm
lemma at_hit {P:Perm A} {L:Board a π P n m} {D:Cuts n m} {x z:A}
  (u:D.atPoint L x) (s:x=z∨P x=z):D.hit L z:= by
 rw[Cuts.hit_iff]
 rcases s with rfl|rfl
 ·exact Or.inl u
 exact Or.inr (by simpa using u)
lemma Fits.legal {D E:Cuts n m} {L:Board a π B n m} {R:Board a π C n m}
  (fl:Fits D L) (fr:Fits E R) (apart:Apart D E L R) :
  Legal a (pair B C) (pair (D.atPoint L) (E.atPoint R)):= by
 refine ⟨?_,trivial,?_,?_⟩
 ·intro i x _
  fin_cases i
  ·exact (L.comm x).symm
  ·exact (R.comm x).symm
 ·intro i x
  fin_cases i
  ·exact D.vertical_free L x
  ·exact E.vertical_free R x
 intro i j x y z u v s t
 fin_cases i <;> fin_cases j
 ·exact ⟨rfl,single_hit fl.same_free u v s t⟩
 ·exact (apart z (at_hit u s) (at_hit v t)).elim
 ·exact (apart z (at_hit v t) (at_hit u s)).elim
 exact ⟨rfl,single_hit fr.same_free u v s t⟩
theorem solve {n m:ℕ} [NeZero m] {A Q:Type}
  [AddCommGroup A] [Fintype A] [Fintype Q] {a:A} {π:A→ Q} {B C:Perm A}
  {G:SimpleGraph A} (w:Frame a B C G) (D E:Cuts n m) (L:Board a π B n m)
  (R:Board a π C n m)
  (fl:Fits D L) (fr:Fits E R) (hv:Vertical a B C (D.atPoint L) (E.atPoint R))
  (apart:Apart D E L R):HamDecomp.PermDecomp G 3:= by
 obtain ⟨un,F,hf⟩:= initial w L R
 apply switches un F hf (fl.legal fr apart)
 ·intro i
  fin_cases i
  ·exact fl.horizontal
  ·exact fr.horizontal
 intro f keep lo hi
 apply hv f _ (lo 0) (hi 0) (lo 1) (hi 1)
 intro x u v s t
 apply keep
 intro i y hy
 fin_cases i
 ·exact ⟨fun e => u (e ▸ (show D.atPoint L y from hy)), fun e => v (by
   rw[←show B y=x from e]; simpa using (show D.atPoint L y from hy))⟩
 exact ⟨fun e => s (e ▸ (show E.atPoint R y from hy)), fun e => t (by
   rw[←show C y=x from e]; simpa using (show E.atPoint R y from hy))⟩
end LiftSix
namespace LiftSix
open Equiv AddSubgroup
open scoped Fin.CommRing
variable {A Q:Type} [AddCommGroup A] {m n:ℕ} [NeZero m] {a b:A}
def rung (h:m=addOrderOf a):Fin m→+A where
 toFun j:= j.val • a
 map_zero':= zero_smul _ _
 map_add':= by
  intro x y
  rw[←add_smul,nsmul_eq_nsmul_iff_modEq,←h,Fin.val_add,Nat.ModEq,Nat.mod_mod]
lemma rung_one (h:m=addOrderOf a) (hm:3≤ m):rung h 1=a:= by
 change (1:Fin m).val • a=a
 rw[Fin.val_one',Nat.mod_eq_of_lt (by omega),one_smul]
lemma rung_inj (h:m=addOrderOf a):Function.Injective (rung h):= by
 intro i j e
 exact Fin.ext (nsmul_injOn_Iio_addOrderOf (x:=a) (show i.val< addOrderOf a by rw[←h]; omega)
  (show j.val< addOrderOf a by rw[←h]; omega) e)
lemma rung_mem (h:m=addOrderOf a) (j):rung h j∈zmultiples a :=
 (zmultiples a).nsmul_mem (mem_zmultiples a) j.val
lemma rung_full (h:m=addOrderOf a) (hm:3≤ m) {x:A} (hx:x∈zmultiples a) :
  ∃ j, rung h j=x:= by
 obtain ⟨z,hz⟩:= mem_zmultiples_iff.mp hx
 exact ⟨z • (1:Fin m),by rw[map_zsmul,rung_one h hm,hz]⟩
end LiftSix
namespace LiftSix
open Equiv AddSubgroup
open scoped Fin.CommRing
variable {A Q:Type} [AddCommGroup A] {m n:ℕ} [NeZero m] {a b:A} {π:A→ Q}
  {P:Perm A} {p:Perm Q}
structure Fibers (a:A) (π:A→ Q) (m:ℕ):Prop where
 width:3≤ m
 size:m=addOrderOf a
 onto:Function.Surjective π
 eq:∀ x y, π x=π y↔y-x∈zmultiples a
lemma Fibers.keep (h:Fibers a π m) (x:A) (j:Fin m) :
  π (x + rung h.size j)=π x:= by
 symm
 rw[h.eq,add_sub_cancel_left]
 exact rung_mem h.size j
lemma Fibers.reach (h:Fibers a π m) (x y:A) (hx:π x=π y) :
  ∃ j, x + rung h.size j=y:= by
 obtain ⟨j,hj⟩:= rung_full h.size h.width ((h.eq x y).mp hx)
 exact ⟨j, by rw[hj,add_sub_cancel]⟩
lemma Cover.walk (h:Cover a π P p) (x:A) (k:ℕ) :
  P (x + k • a)=P x + k • a:= by
 induction k with
 | zero => simp
 | succ k ih => rw[succ_nsmul,←add_assoc,h.step,ih,add_assoc]
variable [Fintype Q]
lemma circ (hp:p.IsCycleOn Set.univ) :
  p.IsCycleOn (↑(Finset.univ:Finset Q):Set Q):= by simpa
lemma Cover.turn (h:Cover a π P p) (f:Fibers a π m) (hn:n=Fintype.card Q)
  (o:A):∃ u, (P^n) o=o + rung f.size u:= by
 have he:π o=π ((P^n) o):= by
  rw[h.project,hn,←Finset.card_univ,(circ h.cyc).pow_card_apply (Finset.mem_univ _)]
 obtain ⟨u,hu⟩:= f.reach _ _ he
 exact ⟨u,hu.symm⟩
lemma Cover.build (h:Cover a π P p) (f:Fibers a π m) (hn:n=Fintype.card Q)
  (hn3:3≤ n) (o:A) {u:Fin m} (hu:(P^n) o=o + rung f.size u) :
  ∃ L:Board a π P n m, L.twist=u ∧
   (∀ i j, L.pos i j=(P^i) o + rung f.size j)∧(∀ i, L.col i=(p^i) (π o)):= by
 have ho:π o∈(Finset.univ:Finset Q):= Finset.mem_univ _
 have hc:n=(Finset.univ:Finset Q).card:= hn.trans Finset.card_univ.symm
 refine ⟨⟨fun i j => (P^i) o + rung f.size j,fun i => (p^i) (π o),u,hn3,f.width,
  ?_,?_,?_,?_,?_,?_,?_,?_,f.eq⟩,rfl,fun _ _ => rfl,fun _ => rfl⟩
 ·intro x
  obtain ⟨i,hi,e⟩:= (circ h.cyc).exists_pow_eq ho (Finset.mem_univ (π x))
  refine ⟨i,hc.symm ▸ hi,?_⟩
  exact f.reach _ _ (by rw[h.project,e])
 ·intro i j
  rw[f.keep,h.project]
 ·intro i j hi hj he
  rw[hc] at hi hj
  exact (circ h.cyc).injOn_pow_apply ho hi hj he
 ·rw[hc,(circ h.cyc).pow_card_apply ho]
  simp
 ·intro i j r e
  exact rung_inj f.size (add_left_cancel e)
 ·intro i j
  rw[pow_succ',Perm.mul_apply]
  exact h.walk _ _
 ·intro i j
  rw[map_add,rung_one f.size f.width,add_assoc]
 ·intro j
  rw[hu,map_add,pow_zero,Perm.one_apply]
  abel
end LiftSix
namespace LiftSix
open Equiv AddSubgroup
open scoped Fin.CommRing
variable {m n d:ℕ} [NeZero m] {a b:Fin m}
structure Count (u:Fin m) (d:ℕ):Prop where
 three:3≤ d
 width:d≤ m
 odd:Odd d
 rule:LowLaw u d
lemma order_one (_hm:3≤ m) (i:Fin m):i.val • (1:Fin m)=i:= by
 rw[nsmul_one,Fin.cast_val_eq_self]
end LiftSix
namespace LiftSix
open Equiv AddSubgroup
open scoped Fin.CommRing
variable {A Q:Type} [AddCommGroup A] {m n:ℕ} [NeZero m] {a:A} {π:A→ Q}
  {P:Perm A} {p:Perm Q}
lemma Cover.steps (h:Cover a π P p) (x:A) (k l:ℕ) :
  (P^l) (x+k • a)=(P^l) x + k • a:= by
 induction l with
 | zero => simp
 | succ l ih =>
  rw[pow_succ',Perm.mul_apply,ih,h.walk,Perm.mul_apply]
variable [Fintype Q]
lemma Cover.orbit (h:Cover a π P p) (f:Fibers a π m) (hn:n=Fintype.card Q)
  (hn3:3≤ n) (o:A) {u:Fin m} (hu:(P^n) o=o + rung f.size u) (x:A) :
  (P^n) x=x + rung f.size u:= by
 obtain ⟨L,_,e,_⟩:= h.build f hn hn3 o hu
 obtain ⟨i,hi,j,rfl⟩:= L.onto x
 rw[e]
 change (P^n) ((P^i) o + j.val • a)=(P^i) o + j.val • a + u.val • a
 rw[h.steps,← Perm.mul_apply,←pow_add,add_comm n i,pow_add,Perm.mul_apply,hu]
 rw[show rung f.size u=u.val • a from rfl,h.steps,add_right_comm]
structure Ready (f:Fibers a π m) (n:ℕ) (P:Perm A) (p:Perm Q) where
 lift:Cover a π P p
 u:Fin m
 d:ℕ
 cnt:Count u d
 pow:∀ x, (P^n) x=x + rung f.size u
lemma Ready.board {f:Fibers a π m} (D:Ready f n P p) (hn:n=Fintype.card Q)
  (hn3:3≤ n) (o:Q) :
  ∃ L:Board a π P n m, L.twist=D.u∧(∀ i, L.col i=(p^i) o):= by
 obtain ⟨x,rfl⟩:= f.onto o
 obtain ⟨L,t,_,e⟩:= D.lift.build f hn hn3 x (D.pow x)
 exact ⟨L,t,e⟩
def Board.slide (L:Board a π P n m) (j:Fin m):Board a π P n m where
 pos i r:= L.pos i (j+r)
 col:= L.col
 twist:= L.twist
 three:= L.three
 width:= L.width
 onto x:= by
  obtain ⟨i,h,r,e⟩:= L.onto x
  exact ⟨i,h,r-j,by rw[add_sub_cancel,e]⟩
 proj i r:= L.proj _ _
 inj:= L.inj
 same:= L.same
 rows i _ _ h:= add_left_cancel (L.rows i h)
 along i r:= L.along _ _
 up i r:= by rw[L.up,add_assoc]
 seam r:= by rw[L.seam,add_assoc]
 fibers:= L.fibers
end LiftSix
namespace LiftSix
open Equiv
open scoped Fin.CommRing
variable {A Q:Type} [AddCommGroup A] {m n:ℕ} [NeZero m] {a:A} {π:A→ Q}
  {B C:Perm A} {L:Board a π B n m} {R:Board a π C n m}
  {x y z:ℕ}
lemma Board.iter (L:Board a π B n m) (i:ℕ) (j:Fin m) (k:ℕ) :
  L.pos i (j + k)=L.pos i j + k • a:= by
 induction k with
 | zero => simp
 | succ k ih => rw[Nat.cast_succ,←add_assoc,←L.up,ih,succ_nsmul,add_assoc]
lemma Board.progress (L:Board a π B n m) (i:ℕ) (j:Fin m) :
  L.pos i j=L.pos i 0 + j.val • a:= by
 simpa only [zero_add,Fin.cast_val_eq_self] using L.iter i 0 j.val
lemma Board.align (L:Board a π B n m) (R:Board a π C n m) {i k:ℕ}
  (h:L.col i=R.col k) (ha:m=addOrderOf a) :
  ∃ t, ∀ r, (R.slide t).pos k r=L.pos i r:= by
 have hu:L.pos i 0 - R.pos k 0∈AddSubgroup.zmultiples a :=
  (L.fibers _ _).mp (by rw[L.proj,R.proj,h])
 obtain ⟨t,ht⟩:= rung_full ha L.width hu
 have e:R.pos k t=L.pos i 0:= by
  rw[R.progress,show t.val • a=_ from ht,add_sub_cancel]
 refine ⟨t,fun r => ?_⟩
 have hr:(R.slide t).pos k 0=L.pos i 0:= by simpa [Board.slide] using e
 rw[(R.slide t).progress,hr,←L.progress]
end LiftSix
namespace LiftSix
open Equiv AddSubgroup HamDecomp SimpleGraph
open scoped Fin.CommRing
variable {A Q:Type} [AddCommGroup A] [Fintype A] [Fintype Q] {m n:ℕ} [NeZero m]
  {a:A} {π:A→ Q} {f:Fibers a π m}
  {B C:Perm A} {p q:Perm Q} {G:SimpleGraph A}
noncomputable def count {m:ℕ} [NeZero m] (u:Fin m) :=
 addOrderOf (QuotientAddGroup.mk' (zmultiples u) 1)
omit [Fintype A] [Fintype Q] in
lemma count_law (hm:3≤ m) (u:Fin m):LowLaw u (count u)∧count u ∣ m:= by
 let K:= zmultiples u
 let φ:= QuotientAddGroup.mk' K
 constructor
 ·intro j
  change j∈K↔addOrderOf (φ 1) ∣ j.val
  rw[addOrderOf_dvd_iff_nsmul_eq_zero,←map_nsmul,order_one hm,←AddMonoidHom.mem_ker]
  exact Iff.of_eq (by rw[show φ.ker=K from QuotientAddGroup.ker_mk' K])
 ·apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
  rw[←map_nsmul,nsmul_one,Fin.natCast_self,map_zero]
end LiftSix
namespace LiftSix.Braid
abbrev Line := ℕ → ℕ → ℤ
variable {d m s t r : ℕ} {X Y : Line}

structure Stack (d : ℕ) (X : Line) : Prop where
  even : ∀ j, j+1 < d → Even j →
    X 2 j=X 3 j ∧ X 2 (j+1)=X 3 (j+1) ∧ X 4 j=X 4 (j+1)
  odd : ∀ j, j+1 < d → Odd j →
    X 3 j=X 4 j ∧ X 3 (j+1)=X 4 (j+1) ∧ X 2 j=X 2 (j+1)

lemma Stack.inside (h : Stack d X) (j : ℕ) (lo : 0< j) (hi : j+1< d) :
    X 2 j=X 3 j ∧ X 3 j=X 4 j := by
  have z : j-1+1=j := by omega
  rcases Nat.even_or_odd j with a|a
  · have b := (h.odd (j-1) (by omega) (Nat.odd_iff.mpr (by rw [Nat.even_iff] at a;omega))).2.1
    rw [z] at b
    exact ⟨(h.even j hi a).1,b⟩
  have b := (h.even (j-1) (by omega) (Nat.even_iff.mpr (by rw [Nat.odd_iff] at a;omega))).2.1
  rw [z] at b
  exact ⟨b,(h.odd j hi a).1⟩

lemma Stack.through (h : Stack d X) (hd : 3 ≤  d) (j : ℕ) (lo : 0< j) (hi : j+1< d) :
    X 2 j=X 4 0 ∧ X 3 j=X 4 0 ∧ X 4 j=X 4 0 := by
  induction j with
  | zero => omega
  | succ j ih =>
    obtain ⟨l,r⟩ := h.inside _ lo hi
    by_cases e : j=0
    · subst j
      have b := (h.even 0 (by omega) (by decide)).2.2
      exact ⟨l.trans (r.trans b.symm),r.trans b.symm,b.symm⟩
    obtain ⟨a,_,b⟩ := ih (by omega) (by omega)
    rcases Nat.even_or_odd j with o|o
    · have z := (h.even j (by omega) o).2.2.symm.trans b
      exact ⟨l.trans (r.trans z),r.trans z,z⟩
    have z := (h.odd j (by omega) o).2.2.symm.trans a
    exact ⟨z,l.symm.trans z,r.symm.trans (l.symm.trans z)⟩

lemma Stack.ends (h : Stack d X) (hd : 3 ≤  d) (od : Odd d) :
    X 2 0=X 3 0 ∧ X 3 (d-1)=X 4 (d-1) ∧ X 2 (d-1)=X 4 0 := by
  obtain ⟨_,a,b⟩ := h.odd (d-2) (by omega) (Nat.odd_iff.mpr (by rw [Nat.odd_iff] at od;omega))
  rw [show d-2+1=d-1 by omega] at a b
  exact ⟨(h.even 0 (by omega) (by decide)).1,a,b.symm.trans
    (h.through hd _ (by omega) (by omega)).1⟩

lemma Stack.constant (h : Stack d X) (hd : 3 ≤  d) (od : Odd d) {v : ℤ}
    (l : X 2 0=v) (b : X 4 0=v) (r : X 4 (d-1)=v)
    (i j : ℕ) (hi : 2≤ i ∧ i≤ 4) (hj : j< d) : X i j=v := by
  obtain ⟨a,c,e⟩ := h.ends hd od
  by_cases z : j=0
  · subst j
    have ⟨il,iu⟩:=hi; interval_cases i <;> grind
  by_cases f : j=d-1
  · subst j
    have ⟨il,iu⟩:=hi; interval_cases i <;> grind
  obtain ⟨u,w,t⟩ := h.through hd j (by omega) (by omega)
  have ⟨il,iu⟩:=hi; interval_cases i <;> grind

structure Overlay (d m s t r : ℕ) (X Y : Line) : Prop where
  big : 3≤ d
  od : Odd d
  high : d≤ s ∧ s+d≤ m ∧ t+d≤ m ∧ d≤ r ∧ r+d≤ m
  left : Stack d X
  right : Stack d Y
  zero : ∀ i, X i m=X i 0
  next : X 1 (m-1)=X 2 (m-1)
  first : X 1 0=X 2 0
  shift : ∀ j, j< d → X 2 (s+j)=Y 2 j ∧ X 1 (t+j)=Y 3 j ∧ X 4 (r+j)=Y 4 j
  free1 : ∀ j, j+1< m → (j< t ∨ t+d≤ j+1) → X 1 j=X 1 (j+1)
  free2 : ∀ j, j+1< m → d≤ j+1 → (j< s ∨ s+d≤ j+1) → X 2 j=X 2 (j+1)
  free3 : ∀ j, j< m → d≤ j+1 → X 3 j=X 3 (j+1)
  free4 : ∀ j, j< m → d≤ j+1 → (j< r ∨ r+d≤ j+1) → X 4 j=X 4 (j+1)

lemma along {Z : ℕ → ℤ} {x y : ℕ} (xy : x≤ y)
    (h : ∀ j, x≤ j → j< y → Z j=Z (j+1)) : Z x=Z y := by
  induction y,xy using Nat.le_induction with
  | base => rfl
  | succ y hy ih => exact (ih (fun j a b => h j a (by omega))).trans (h y hy (by omega))

set_option maxHeartbeats 1200000 in
theorem Overlay.all (h : Overlay d m s t r X Y) (i j : ℕ) (hi : 1≤ i ∧ i≤ 4)
    (hj : j< m) : X i j=X 2 0 := by
  have hd := h.big
  have sz := h.high
  obtain ⟨x0,x1,x2⟩ := h.left.ends hd h.od
  obtain ⟨y0,y1,y2⟩ := h.right.ends hd h.od
  obtain ⟨s0,t0,r0⟩ := h.shift 0 (by omega)
  obtain ⟨s1,t1,r1⟩ := h.shift (d-1) (by omega)
  simp only [Nat.add_zero] at s0 t0 r0
  have b1 : X 1 0=X 1 t := along (by omega) (fun j _ u => h.free1 j (by omega) (.inl u))
  have a1 : X 1 (t+(d-1))=X 1 (m-1) :=
    along (by omega) (fun j e u => h.free1 j (by omega) (.inr (by omega)))
  have b2 : X 2 (d-1)=X 2 s :=
    along (by omega) (fun j e u => h.free2 j (by omega) (by omega) (.inl u))
  have a2 : X 2 (s+(d-1))=X 2 (m-1) :=
    along (by omega) (fun j e u => h.free2 j (by omega) (by omega) (.inr (by omega)))
  have b3 : X 3 (d-1)=X 3 m := along (by omega) (fun j e u => h.free3 j u (by omega))
  have b4 : X 4 (d-1)=X 4 r :=
    along (by omega) (fun j e u => h.free4 j (by omega) (by omega) (.inl u))
  have a4 : X 4 (r+(d-1))=X 4 m :=
    along (by omega) (fun j e u => h.free4 j (by omega) (by omega) (.inr (by omega)))
  have x := h.next
  have z := h.first
  have f3 := h.zero 3
  have f4 := h.zero 4
  have px := h.left.constant hd h.od (v:=X 2 0) rfl (by grind) (by grind)
  have py := h.right.constant hd h.od (v:=X 2 0) (by grind) (by grind) (by grind)
  have sh2 (v : ℕ) (lo : s≤ v) (up : v< s+d) : X 2 v=X 2 0 := by
    rw [←Nat.add_sub_of_le lo,(h.shift _ (by omega)).1]
    exact py 2 _ (by decide) (by omega)
  have sh1 (v : ℕ) (lo : t≤ v) (up : v< t+d) : X 1 v=X 2 0 := by
    rw [←Nat.add_sub_of_le lo,(h.shift _ (by omega)).2.1]
    exact py 3 _ (by decide) (by omega)
  have sh4 (v : ℕ) (lo : r≤ v) (up : v< r+d) : X 4 v=X 2 0 := by
    rw [←Nat.add_sub_of_le lo,(h.shift _ (by omega)).2.2]
    exact py 4 _ (by decide) (by omega)
  have ⟨il,iu⟩:=hi; interval_cases i
  · by_cases lo : j< t
    · exact (along (Z:=X 1) (x:=0) (y:=j) (by omega)
        (fun k _ u => h.free1 k (by omega) (.inl (by omega)))).symm.trans z
    by_cases up : j< t+d
    · exact sh1 j (by omega) up
    exact (along (Z:=X 1) (x:=t+(d-1)) (y:=j) (by omega)
      (fun k e u => h.free1 k (by omega) (.inr (by omega)))).symm.trans (sh1 _ (by omega) (by omega))
  · by_cases a : j< d
    · exact px 2 j (by decide) a
    by_cases lo : j< s
    · exact (along (Z:=X 2) (x:=d-1) (y:=j) (by omega)
       (fun k e u => h.free2 k (by omega) (by omega) (.inl (by omega)))).symm.trans (px _ _ (by decide) (by omega))
    by_cases up : j< s+d
    · exact sh2 j (by omega) up
    exact (along (Z:=X 2) (x:=s+(d-1)) (y:=j) (by omega)
      (fun k e u => h.free2 k (by omega) (by omega) (.inr (by omega)))).symm.trans (sh2 _ (by omega) (by omega))
  · by_cases a : j< d
    · exact px 3 j (by decide) a
    exact (along (Z:=X 3) (x:=d-1) (y:=j) (by omega)
      (fun k e u => h.free3 k (by omega) (by omega))).symm.trans (px _ _ (by decide) (by omega))
  by_cases a : j< d
  · exact px 4 j (by decide) a
  by_cases lo : j< r
  · exact (along (Z:=X 4) (x:=d-1) (y:=j) (by omega)
      (fun k e u => h.free4 k (by omega) (by omega) (.inl (by omega)))).symm.trans (px _ _ (by decide) (by omega))
  by_cases up : j< r+d
  · exact sh4 j (by omega) up
  exact (along (Z:=X 4) (x:=r+(d-1)) (y:=j) (by omega)
    (fun k e u => h.free4 k (by omega) (by omega) (.inr (by omega)))).symm.trans (sh4 _ (by omega) (by omega))
end LiftSix.Braid
namespace LiftSix.Braid
open Equiv HamDecomp SimpleGraph
open scoped Fin.CommRing
variable {A Q:Type} [AddCommGroup A] {d m s t r:ℕ} [NeZero m]
 {a:A} {π:A→Q} {B C:Perm A} {G:SimpleGraph A}
 {L:Board a π B 4 m} {R:Board a π C 4 m} {u:Fin m}
def panelCuts (w:Count u d) (b:Bool):Cuts 4 m:=
 ⟨d,w.three,w.width,w.odd,if b then [1] else [],by cases b <;> decide,
  by cases b <;> simp,false⟩
lemma fitted (w:Count L.twist d) (b:Bool):Fits (panelCuts w b) L:=by
 refine ⟨w.rule,?_⟩
 rintro _ _ ⟨k,hk,h,_⟩ rfl
 have mem:0∈(panelCuts w b).u:=h ▸ List.getElem_mem hk
 cases b <;> simp [panelCuts] at mem
def pt (L:Board a π B 4 m) (i j:ℕ):A:=L.pos i j
def value (L:Board a π B 4 m) (f:A→ℤ):Line:=fun i j=>f (pt L i j)
lemma valpt (j:ℕ) (h:j< m) : (j:Fin m).val=j:=by
 rw[Fin.val_natCast,Nat.mod_eq_of_lt h]
lemma upward (L:Board a π B 4 m) (i j:ℕ) : pt L i j+a=pt L i (j+1):=by
 rw[pt,pt,L.up,Nat.cast_add,Nat.cast_one]
lemma wrap (L:Board a π B 4 m) (i:ℕ) : pt L i m=pt L i 0:=by
 simp [pt]
lemma pt_eq {i j k l:ℕ} (hi:1≤ i∧i≤ 4) (hk:1≤ k∧k≤ 4)
 (hj:j< m) (hl:l< m) (eq:pt L i j=pt L k l):i=k∧j=l:=by
 have co:L.col i=L.col k:=by
  unfold pt at eq
  rw[←L.proj i (j:Fin m),eq,L.proj]
 have e:i=k:=by
  rcases hi.2.eq_or_lt with e|e <;> rcases hk.2.eq_or_lt with g|g
  ·omega
  ·rw[e,L.same] at co
   have:=L.inj _ _ (by decide) g co
   omega
  ·rw[g,L.same] at co
   have:=L.inj _ _ e (by decide) co
   omega
  exact L.inj _ _ e g co
 subst k
 have f:=congrArg Fin.val (L.rows i eq)
 rw[valpt _ hj,valpt _ hl] at f
 exact ⟨rfl,f⟩

def Mark (d i j:ℕ):Prop:=
 2≤ i∧i≤ 4∧j+1< d∧(i=2 → Even j)∧(i=4 → Odd j)
def Tail (m i j:ℕ):Prop:=(i=1∨i=2)∧j+1=m
lemma contacts {o:A} {b:Bool} {w:Count u d} (h:(panelCuts w b).hit L o):
 ∃ i j,1≤ i∧i≤ 4∧j< m∧pt L i j=o∧(Mark d i j∨(b=true∧Tail m i j)):=by
 obtain ⟨i,j,h,e⟩:=h
 obtain ⟨k,hk,eq⟩:∃ k,(k=i∨k=i+1)∧L.pos k j=o:=by
  rcases e with e|e
  ·exact ⟨i,.inl rfl,e⟩
  exact ⟨i+1,.inr rfl,e⟩
 have z:pt L k j.val=o:=by rw[pt,Fin.cast_val_eq_self,eq]
 rcases h with ⟨l,hl,el,rfl⟩|⟨g,lt,ev⟩|⟨g,lt,od⟩
 ·cases b
  ·exact (Nat.not_lt_zero _ hl).elim
  have t:l=0:=by simp [panelCuts] at hl;omega
  subst l
  have v:1=i:=by simpa [panelCuts] using el
  refine ⟨k,_,by omega,by omega,Fin.isLt _,z,.inr ⟨rfl,by omega,?_⟩⟩
  rw[show ((panelCuts w true).level 0:Fin m)= -1 by norm_num [panelCuts,Cuts.level],
     minus_one_val L.width]
  have:=L.width
  omega
 ·exact ⟨k,j.val,by omega,by omega,j.isLt,z,.inl ⟨by omega,by omega,lt,fun _=>ev,by omega⟩⟩
 exact ⟨k,j.val,by omega,by omega,j.isLt,z,.inl ⟨by omega,by omega,lt,by omega,fun _=>od⟩⟩

structure Layout (L:Board a π B 4 m) (R:Board a π C 4 m) (d s t r:ℕ):Prop where
  span:d≤ s ∧ s+d≤ m ∧ t+d≤ m ∧ d≤ r ∧ r+d≤ m
  sync:∀ j, j< d → pt L 2 (s+j)=pt R 2 j ∧ pt L 1 (t+j)=pt R 3 j ∧ pt L 4 (r+j)=pt R 4 j
def Outside (d s t r i j:ℕ):Prop:=
 (i=2∧s≤ j∧j+1< s+d)∨(i=1∧t≤ j∧j+1< t+d)∨(i=4∧r≤ j∧j+1< r+d)
lemma Layout.outerPair (h:Layout L R d s t r) {i j k l:ℕ} (hi:1≤ i∧i≤ 4)
  (hj:j< m) (e:pt L i j=pt R k l) (c:Mark d k l):Outside d s t r i j:=by
 have := h.span
 unfold Mark at c
 unfold Outside
 obtain ⟨a,b,f⟩:=h.sync l (by omega)
 rcases (show k=2∨k=3∨k=4 by omega) with rfl|rfl|rfl
 ·obtain ⟨_,_⟩:=pt_eq hi (by decide) hj (by omega) (e.trans a.symm)
  omega
 ·obtain ⟨_,_⟩:=pt_eq hi (by decide) hj (by omega) (e.trans b.symm)
  omega
 obtain ⟨_,_⟩:=pt_eq hi (by decide) hj (by omega) (e.trans f.symm)
 omega

lemma local_only {i j:ℕ}
  (hi:1≤ i ∧ i≤ 4) (hj:j< m) {w:Count u d}
  (l:(panelCuts w true).hit L (pt L i j)) : Mark d i j ∨ Tail m i j:=by
 obtain ⟨k,l,a,b,c,e,p⟩:=contacts l
 obtain ⟨rfl,rfl⟩:=pt_eq hi ⟨a,b⟩ hj c e.symm
 exact p.imp_right And.right

lemma Layout.right_only (h:Layout L R d s t r) {i j:ℕ} (hi:1≤ i ∧ i≤ 4) (hj:j< m)
  {w:Count u d} (l:(panelCuts w false).hit R (pt L i j)) : Outside d s t r i j:=by
 obtain ⟨_,_,_,_,_,e,p⟩:=contacts l
 exact h.outerPair hi hj e.symm (p.resolve_right (by simp))

lemma Layout.apart (h:Layout L R d s t r) (w:Count L.twist d) (v:Count R.twist d):
 Apart (panelCuts w true) (panelCuts v false) L R:=by
 intro o l u
 obtain ⟨i,j,a,b,c,rfl,e⟩:=contacts l
 have g:=h.right_only ⟨a,b⟩ c u
 have :=h.span
 unfold Mark Tail at e
 unfold Outside at g
 omega
lemma contact_edge {b:Bool} (w:Count u d) {i j:ℕ}
  (k:(i=2∧Even j)∨(i=3∧Odd j)) (hj:j+1< d):
  (panelCuts w b).atPoint L (pt L i j):=by
 have hj':j< m:=by have:=w.width;omega
 refine ⟨i,j,?_,rfl⟩
 right
 rw[valpt j hj']
 exact k.imp (fun t=>⟨by omega,hj,t.2⟩) (fun t=>⟨by omega,hj,t.2⟩)
lemma panel_stack {b:Bool} (w:Count u d) (f:A→ℤ)
  (lo:∀ x,(panelCuts w b).atPoint L x→ f x=f (B x))
  (hi:∀ x,(panelCuts w b).atPoint L x→ f (x+a)=f (B x+a))
  (free:∀ i j,2≤ i → i≤ 4 → j+1< d → ¬Mark d i j →
      value L f i j=value L f i (j+1)):
  Stack d (value L f):=by
 have tie (i j:ℕ) (k:(i=2∧Even j)∨(i=3∧Odd j)) (hj:j+1< d):
    value L f i j=value L f (i+1) j ∧ value L f i (j+1)=value L f (i+1) (j+1):=by
  have hm:=(contact_edge (L:=L) (b:=b) w k hj)
  have e:B (pt L i j)=pt L (i+1) j:=L.along i _
  unfold value
  rw[←upward,←upward,←e]
  exact ⟨lo _ hm,hi _ hm⟩
 constructor
 ·intro j hj ev
  obtain ⟨a,b⟩:=tie 2 j (.inl ⟨rfl,ev⟩) hj
  refine ⟨a,b,free _ _ (by decide) (by decide) hj fun h=>?_⟩
  exact Nat.not_even_iff_odd.mpr (h.2.2.2.2 rfl) ev
 intro j hj od
 obtain ⟨a,b⟩:=tie 3 j (.inr ⟨rfl,od⟩) hj
 refine ⟨a,b,free _ _ (by decide) (by decide) hj fun h=>?_⟩
 exact Nat.not_even_iff_odd.mpr od (h.2.2.2.1 rfl)

set_option maxHeartbeats 1500000 in
lemma Layout.vertical (h:Layout L R d s t r) (w:Count L.twist d) (v:Count R.twist d):
 Vertical a B C ((panelCuts w true).atPoint L) ((panelCuts v false).atPoint R):=by
 intro f keep lo hi lo' hi'
 have sz:=h.span
 have wd:=w.width
 have gd:=w.three
 have avail (x:A) (l:¬(panelCuts w true).hit L x) (g:¬(panelCuts v false).hit R x) :
   f x=f (x+a):=by
  rw[Cuts.hit_iff,not_or] at l g
  exact keep x l.1 l.2 g.1 g.2
 have stay (i j:ℕ) (ei:1≤ i∧i≤ 4) (ej:j< m)
   (l:¬ Mark d i j) (t':¬ Tail m i j) (r':¬ Outside d s t r i j) :
   value L f i j=value L f i (j+1):=by
  unfold value
  rw[←upward]
  exact avail _ (fun a=>(local_only ei ej a).elim l t') (fun a=>r' (h.right_only ei ej a))
 have left:Stack d (value L f):=by
  apply panel_stack w f lo hi
  intro i j l g e a
  exact stay _ _ (by omega) (by omega) a (by unfold Tail;omega) (by unfold Outside;omega)
 have right:Stack d (value R f):=by
  apply panel_stack v f lo' hi'
  intro i j l g e a
  unfold value
  rw[←upward]
  apply avail
  ·intro b
   obtain ⟨l,k,lt,z,c,d',q⟩:=contacts b
   have p:Outside d s t r l k:=by
    obtain ⟨v1,v2,v3⟩:=h.sync j (by omega)
    unfold Outside
    rcases (show i=2∨i=3∨i=4 by omega) with rfl|rfl|rfl
    ·have y:=pt_eq ⟨lt,z⟩ (by decide) c (by omega) (d'.trans v1.symm)
     omega
    ·have y:=pt_eq ⟨lt,z⟩ (by decide) c (by omega) (d'.trans v2.symm)
     omega
    have y:=pt_eq ⟨lt,z⟩ (by decide) c (by omega) (d'.trans v3.symm)
    omega
   unfold Outside at p
   unfold Mark Tail at q
   omega
  intro b
  obtain ⟨k,l',t,z,c,d',q⟩:=contacts b
  obtain ⟨rfl,rfl⟩:=pt_eq (by omega) ⟨t,z⟩ (by omega) c d'.symm
  exact a (q.resolve_right (by simp))
 have pre:(panelCuts w true).atPoint L (pt L 1 (m-1)):=by
  refine ⟨1,(m-1:ℕ),.inl ⟨0,by simp [panelCuts],by simp [panelCuts],?_⟩,rfl⟩
  rw[show ((panelCuts w true).level 0:Fin m)= -1 by norm_num [panelCuts,Cuts.level]]
  apply Fin.ext
  rw[minus_one_val L.width,valpt _ (by omega)]
 have x:B (pt L 1 (m-1))=pt L 2 (m-1):=L.along _ _
 have cap:=lo _ pre
 have cap':=hi _ pre
 rw[x] at cap cap'
 rw[upward,upward,Nat.sub_add_cancel (by omega),wrap,wrap] at cap'
 have link:Overlay d m s t r (value L f) (value R f):=by
  refine ⟨gd,w.odd,sz,left,right,fun i=>congrArg f (wrap L i),cap,cap',?_,?_,?_,?_,?_⟩
  ·intro j hj
   obtain ⟨u,v,w⟩:=h.sync j hj
   exact ⟨congrArg f u,congrArg f v,congrArg f w⟩
  all_goals
   intros
   apply stay _ _ (by decide) (by omega)
   ·unfold Mark;omega
   ·unfold Tail;omega
   ·unfold Outside;omega
 have all (o:A): f o=value L f 2 0:=by
  obtain ⟨i,hi,j,rfl⟩:=L.onto o
  by_cases e:i=0
  ·subst i
   let k:=j-L.twist
   have a:=link.all 4 k.val (by decide) k.isLt
   simpa [value,pt,L.seam,k] using a
  simpa [value,pt] using link.all i j.val (by omega) j.isLt
 exact fun x y=>(all x).trans (all y).symm

theorem Layout.solve [Fintype A] [Fintype Q] (h:Layout L R d s t r)
  (w:Count L.twist d) (v:Count R.twist d) (fr:Frame a B C G):PermDecomp G 3:=
 LiftSix.solve fr _ _ L R (fitted w true) (fitted v false) (h.vertical w v) (h.apart w v)
end LiftSix.Braid
namespace LiftSix
open Equiv AddSubgroup HamDecomp SimpleGraph
open scoped Fin.CommRing
variable {A Q:Type} [AddCommGroup A] {m:ℕ} [NeZero m]
 {a b c:A} {π:A→Q} {p q:Perm Q} {G:SimpleGraph A} {u v:Fin m}

lemma count_order (hm:3≤ m) (u:Fin m):count u*addOrderOf u=m:=by
 let H:=zmultiples u
 let φ:=QuotientAddGroup.mk' H
 have top:∀ x,x∈zmultiples (φ 1):=by
  intro x
  obtain ⟨j,rfl⟩:=QuotientAddGroup.mk'_surjective H x
  change φ j∈zmultiples (φ 1)
  rw[←order_one hm j,map_nsmul]
  exact (zmultiples _).nsmul_mem (mem_zmultiples _) _
 have e:count u=H.index:=by
  rw[AddSubgroup.index_eq_card]
  exact addOrderOf_eq_card_of_forall_mem_zmultiples top
 rw[e,←Nat.card_zmultiples,H.index_mul_card,Nat.card_eq_fintype_card,Fintype.card_fin]

lemma four_move (b:A) (n:ℕ):(Equiv.addRight b^n) 0=n • b:=by
 induction n with
 | zero=>simp
 | succ n ih=>rw[pow_succ',Perm.mul_apply,ih,succ_nsmul];rfl
variable [Fintype A] [Fintype Q]
lemma count_index (f:Fibers a π m) (b':Cover a π (Equiv.addRight b) p)
  (hn:4=Fintype.card Q) (co:4*m=Fintype.card A)
  (hu:(Equiv.addRight b^4) 0=0+rung f.size u):
  (zmultiples b).index=count u:=by
 have qorder:4 ∣ addOrderOf b:=by
  let n:=addOrderOf b
  have eq:(p^n) (π 0)=π 0:=by rw[←b'.project,four_move,addOrderOf_nsmul_eq_zero]
  have s:p^4=1:=by
   ext x
   rw[hn,←Finset.card_univ,(circ b'.cyc).pow_card_apply (Finset.mem_univ _)]
   rfl
  have y:(p^Nat.mod n 4) (π 0)=π 0:=by
   have e:p^n=p^(Nat.mod n 4):=by
    conv=>lhs;arg 2;rw[←Nat.mod_add_div n 4]
    rw[pow_add,pow_mul,s,one_pow,mul_one];rfl
   rwa[←e]
  apply Nat.dvd_of_mod_eq_zero
  have size:4=(Finset.univ:Finset Q).card:=hn.trans Finset.card_univ.symm
  exact (circ b'.cyc).injOn_pow_apply (Finset.mem_univ (π 0))
   (show Nat.mod n 4∈Set.Iio (Finset.univ:Finset Q).card from by
    change Nat.mod n 4< _
    rw[←size];exact Nat.mod_lt _ (by decide))
   (show 0∈Set.Iio (Finset.univ:Finset Q).card from by change 0< _;rw[←size];decide)
   (by simpa using y)
 rw[four_move,zero_add] at hu
 have e:addOrderOf u=addOrderOf b/4:=by
  rw[←addOrderOf_injective _ (rung_inj f.size) u,←hu]
  exact addOrderOf_nsmul_of_dvd (by decide) qorder
 have t:4*addOrderOf u=addOrderOf b:=by rw[e,Nat.mul_div_cancel' qorder]
 apply Nat.eq_of_mul_eq_mul_right (addOrderOf_pos b)
 conv=>lhs;arg 2;rw[←Nat.card_zmultiples]
 rw[(zmultiples b).index_mul_card,Nat.card_eq_fintype_card,←co,←t,mul_left_comm (count u),count_order f.width]

omit [Fintype Q] in
lemma small_order {b x:A} (n:Odd (zmultiples b).index) (h:x+x∈zmultiples b):
    addOrderOf x≤ addOrderOf b:=by
 let H:=zmultiples b
 let φ:=QuotientAddGroup.mk' H
 have z:2 • φ x=0:=by
  rw[two_smul,←map_add,←AddMonoidHom.mem_ker,show φ.ker=H from QuotientAddGroup.ker_mk' _]
  exact h
 have a:addOrderOf (φ x) ∣ 2:=addOrderOf_dvd_of_nsmul_eq_zero z
 have d:addOrderOf (φ x) ∣ H.index:=by
  rw[AddSubgroup.index_eq_card]
  exact addOrderOf_dvd_natCard _
 have o:=Odd.of_dvd_nat n d
 have v:addOrderOf (φ x)=1:=by
  rcases (Nat.dvd_prime Nat.prime_two).mp a with r|r
  ·exact r
  rw[r] at o;exact (by decide : ¬ Odd 2) o |>.elim
 have m:x∈zmultiples b:=by
  change x∈H
  rw[←show φ.ker=H from QuotientAddGroup.ker_mk' _,AddMonoidHom.mem_ker]
  exact AddMonoid.addOrderOf_eq_one_iff.mp v
 obtain ⟨k,rfl⟩:=mem_zmultiples_iff.mp m
 exact Nat.le_of_dvd (addOrderOf_pos b) (by
   rw[addOrderOf_dvd_iff_nsmul_eq_zero,smul_comm,addOrderOf_nsmul_eq_zero,smul_zero])
end LiftSix
namespace LiftSix.Braid
open Equiv AddSubgroup HamDecomp SimpleGraph
open scoped Fin.CommRing
variable {A Q:Type} [AddCommGroup A] {d m:ℕ} [NeZero m]
 {a b c:A} {π:A→Q} {p q:Perm Q} {G:SimpleGraph A} {u v t:Fin m}

lemma divisible (width:3≤ m) (w:Count u d) (k:Count v d) (eq:4 • t=u+v) : t∈zmultiples u:=by
 have vp:v∈zmultiples u:=(w.rule _).mpr ((k.rule _).mp (mem_zmultiples _))
 have hp:4 • t∈zmultiples u:=by rw[eq];exact add_mem (mem_zmultiples _) vp
 have a:Nat.Coprime d 4:=by
  change Nat.Coprime d (2^2)
  exact w.odd.coprime_two_right.pow_right _
 have div:d∣4*t.val:=by
  have hd:=w.three
  have h1:d • (1:Fin m)∈zmultiples u:=by
   rw[nsmul_one,w.rule,Fin.val_natCast]
   rcases w.width.eq_or_lt with r|r
   ·rw[r,Nat.mod_self]; exact dvd_zero _
   rw[Nat.mod_eq_of_lt r]
  let φ:=QuotientAddGroup.mk' (zmultiples u)
  have hg (j:Fin m):φ j=0 ↔ j∈zmultiples u:=by
   rw[←AddMonoidHom.mem_ker,show φ.ker=zmultiples u from QuotientAddGroup.ker_mk' _]
  have mn:addOrderOf (φ 1)∣d:=by
   rw[addOrderOf_dvd_iff_nsmul_eq_zero,←map_nsmul,hg]
   exact h1
  have z:addOrderOf (φ 1)=d:=by
   let j:=addOrderOf (φ 1)
   have jpos:0< j:=addOrderOf_pos _
   have jd:j≤ d:=Nat.le_of_dvd (by omega) mn
   by_contra ne
   have jl:j< m:=by have:=w.width;change j≠d at ne;omega
   have n:j • (1:Fin m)∈zmultiples u:=by
    rw[←hg,map_nsmul]; exact addOrderOf_nsmul_eq_zero _
   rw[nsmul_one,w.rule,Fin.val_natCast,Nat.mod_eq_of_lt jl] at n
   exact ne (le_antisymm jd (Nat.le_of_dvd jpos n))
  rw[←z,addOrderOf_dvd_iff_nsmul_eq_zero,←map_nsmul,mul_smul,order_one width,hg]
  exact hp
 exact (w.rule t).mpr (a.dvd_of_dvd_mul_left div)

lemma gaps (w:Count u d) (sp:3*d≤ m) (ht:t∈zmultiples u):
  ∃ j:Fin m,d≤ j.val∧j.val+d≤ m∧(j+t).val+d≤ m∧
    d≤ (j+t+t-u).val∧(j+t+t-u).val+d≤ m:=by
 have hd:=w.three
 let j:Fin m:=⟨d,by omega⟩
 let k:Fin m:=⟨2*d,by omega⟩
 have oj:j.val=d:=rfl
 have ok:k.val=2*d:=rfl
 have choose:∃ l:Fin m,l∈zmultiples u∧l≠0∧l+t+t-u≠0:=by
  by_cases x:j+t+t-u=0
  ·refine ⟨k,(w.rule _).mpr (dvd_mul_left _ _),fun h=>?_,fun h=>?_⟩
   ·rw[h,Fin.val_zero] at ok;omega
   have h':k=j:=add_right_cancel (add_right_cancel (sub_left_inj.mp (h.trans x.symm)))
   rw[h'] at ok;omega
  refine ⟨j,(w.rule _).mpr (dvd_refl _),fun h=>?_,x⟩
  rw[h,Fin.val_zero] at oj;omega
 obtain ⟨l,hl,a,b⟩:=choose
 have up (x:Fin m) (hx:x∈zmultiples u) : x.val+d≤ m:=by
  by_cases e:x=0
  ·rw[e,Fin.val_zero];omega
  have pos:0< x.val:=Fin.pos_iff_ne_zero.mpr e
  have g:=(w.rule _).mp (neg_mem hx)
  rw[Fin.val_neg',Nat.mod_eq_of_lt (by omega)] at g
  have:=Nat.le_of_dvd (by omega) g
  omega
 have low (x:Fin m) (hx:x∈zmultiples u) (e:x≠0) : d≤ x.val:=
   Nat.le_of_dvd (Fin.pos_iff_ne_zero.mpr e) ((w.rule _).mp hx)
 have ht':l+t∈zmultiples u:=add_mem hl ht
 have hu:l+t+t-u∈zmultiples u:=sub_mem (add_mem ht' ht) (mem_zmultiples _)
 exact ⟨l,low l hl a,up _ hl,up _ ht',low _ hu b,up _ hu⟩

lemma transport (L:Board a π (Equiv.addRight b) 4 m)
  (R:Board a π (Equiv.addRight c) 4 m) (ha:m=addOrderOf a)
  (ta:rung ha t=b+c) (hu:L.twist=u) {j:Fin m} (al:∀ i,R.pos 2 i=L.pos 2 (j+i)) :
  ∀ i:Fin m, R.pos 3 i=L.pos 1 (j+t+i) ∧ R.pos 4 i=L.pos 4 (j+t+t-u+i):=by
 have l (x:ℕ) (y:Fin m):L.pos (x+1) y=L.pos x y+b:=(L.along _ _).symm
 have r (x:ℕ) (y:Fin m):R.pos (x+1) y=R.pos x y+c:=(R.along _ _).symm
 have tstep (x:ℕ) (y:Fin m):L.pos x (y+t)=L.pos x y+(b+c):=by
  rw[L.progress,L.progress x y,←ta]
  change L.pos x 0+rung ha (y+t)=L.pos x 0+rung ha y+rung ha t
  rw[map_add,add_assoc]
 intro i
 have p:R.pos 3 i=L.pos 1 (j+t+i):=by
  rw[r 2,al,l 1,add_right_comm j t i,tstep]
  abel
 refine ⟨p,?_⟩
 rw[r 3,p,L.seam,hu,show j+t+t-u+i+u=j+t+i+t by abel,tstep,l 0]
 abel

variable [Fintype A] [Fintype Q]
theorem tripleSpace (f:Fibers a π m)
 (fr:Frame a (Equiv.addRight b) (Equiv.addRight c) G)
 (bp:Cover a π (Equiv.addRight b) p) (cq:Cover a π (Equiv.addRight c) q)
 (dir:q=p⁻¹) (hn:4=Fintype.card Q) (ht:rung f.size t=b+c)
 (hu:(Equiv.addRight b^4) 0=0+rung f.size u)
 (hv:(Equiv.addRight c^4) 0=0+rung f.size v)
 (w:Count u d) (k:Count v d) (sp:3*d≤ m):PermDecomp G 3:=by
 have move (b:A) (n:ℕ):(Equiv.addRight b^n) 0=n • b:=by
  induction n with
  | zero=>simp
  | succ n ih=>rw[pow_succ',Perm.mul_apply,ih,succ_nsmul];rfl
 have eq:4 • t=u+v:=by
  apply rung_inj f.size
  rw[map_nsmul,ht,smul_add,map_add,←move,←move,hu,hv,zero_add,zero_add]
 obtain ⟨j,jlo,jhi,thi,rlo,rhi⟩:=gaps w sp (divisible f.width w k eq)
 obtain ⟨L,lu,_,lp⟩:=bp.build f hn (by decide) 0 hu
 obtain ⟨R,rv,_,rp⟩:=cq.build f hn (by decide) 0 hv
 have col:L.col 2=R.col 2:=by
  rw[lp,rp,dir,inv_pow]
  apply (p^2).injective
  rw[←Perm.mul_apply,←pow_add,←Perm.mul_apply,mul_inv_cancel,
    show 2+2=Fintype.card Q from hn,←Finset.card_univ,(circ bp.cyc).pow_card_apply (Finset.mem_univ _)]
  rfl
 obtain ⟨t',a'⟩:=L.align R col f.size
 let U:=(R.slide t').slide j
 have al (i:Fin m):U.pos 2 i=L.pos 2 (j+i):=a' _
 have sy:=transport L U f.size ht lu al
 have g:Layout L U d j.val (j+t).val (j+t+t-u).val:=by
  refine ⟨⟨jlo,jhi,thi,rlo,rhi⟩,fun l _ =>?_⟩
  simp only [pt,Nat.cast_add,Fin.cast_val_eq_self]
  exact ⟨(al _).symm,(sy _).1.symm,(sy _).2.symm⟩
 exact g.solve (by rw[lu];exact w) (show Count R.twist d by rw[rv];exact k) fr
end LiftSix.Braid
namespace LiftSix
open Equiv AddSubgroup HamDecomp SimpleGraph
open scoped Fin.CommRing
variable {A Q:Type} [AddCommGroup A] {d m:ℕ} [NeZero m] {a b c:A}
  {π:A→Q} {p q:Perm Q} {B C:Perm A} {G:SimpleGraph A} {u v t:Fin m}
lemma Cover.inverse (b:Cover a π B p):Cover a π B⁻¹ p⁻¹:=by
 refine ⟨b.cyc.inv,fun x => ?_,fun x => ?_⟩
 ·apply p.injective
  rw[←b.proj]
  simp
 apply B.injective
 rw[b.step]
 simp
variable [Fintype A] [Fintype Q]
omit [Fintype A] in
lemma Frame.rev (w:Frame a B C G):Frame a B⁻¹ C G:= by
 constructor
 ·intro x
  constructor
  ·intro e
   exact (w.swap.sep x).2 e.symm
  ·intro e
   have y:B (B⁻¹ x)=C (B⁻¹ x):= by rw[show C (B⁻¹ x)=x by rw[e]; simp]; simp
   exact (w.sep _).1 y
 intro x y
 have e1:y=B⁻¹ x↔x=B y:= by rw[eq_comm]; exact B.symm_apply_eq
 have e2:x=B⁻¹ y↔y=B x:= by rw[eq_comm]; exact B.symm_apply_eq
 rw[w.adj,e1,e2]
 tauto

omit [Fintype A] [Fintype Q] in
lemma flip_cover (f:Fibers a π m) (l:Cover a π B p) (r:Cover a π C p) (o:Q) :
   ∃ P:Perm A,Cover a π P p ∧ ∀ x,(π x=o → P x=C x)∧(π x≠o → P x=B x):=by
 classical
 let h:=fun x=>if π x=o then C x else B x
 have he (x):π (h x)=p (π x):=by unfold h;split;exact r.proj x;exact l.proj x
 let k:=fun x=>if π x=p o then C⁻¹ x else B⁻¹ x
 have hk (x):π (k x)=p⁻¹ (π x):=by
  unfold k;split
  ·exact r.inverse.proj x
  exact l.inverse.proj x
 have le:Function.LeftInverse k h:=by
  intro x
  simp only [k,he,p.injective.eq_iff,h]
  split <;> simp
 have re:Function.RightInverse k h:=by
  intro x
  simp only [h,hk,show ∀ x,p⁻¹ x=o↔x=p o from fun _=>p.symm_apply_eq,k]
  split <;> simp
 refine ⟨⟨h,k,le,re⟩,⟨l.cyc,he,?_⟩,?_⟩
 ·intro x
  change h (x+a)=h x+a
  have e:π (x+a)=π x:=by rw[eq_comm,f.eq,add_sub_cancel_left];exact mem_zmultiples _
  unfold h
  rw[e]
  split
  ·exact r.step x
  exact l.step x
 intro x
 change (π x=o→ h x=C x)∧(π x≠o→ h x=B x)
 exact ⟨fun z=>ite_eq_left z,fun z=>ite_eq_right z⟩

omit [Fintype A] in
lemma flip_return (hn:4=Fintype.card Q) (l:Cover a π B p)
 (a':∀ x,(π x=π 0→ B x=x+c)∧(π x≠π 0→ B x=x+b)) :
 (B^4) 0=c+(3:ℕ) • b:=by
 have move (n:ℕ) (hn1:0< n) (hn4:n< 4):π ((B^n) 0)≠π 0:=by
  intro e
  rw[l.project] at e
  have y:=hn.trans (Finset.card_univ (α:=Q)).symm
  have h:n=0:=(circ l.cyc).injOn_pow_apply (Finset.mem_univ _)
    (show n< (Finset.univ:Finset Q).card by omega)
    (show 0< (Finset.univ:Finset Q).card by omega)
    (by simpa using e)
  omega
 have eq (n:ℕ) (h1:0< n) (h4:n< 4):(B^(n+1)) 0=(B^n) 0+b:=by
  rw[pow_succ',Perm.mul_apply,(a' _).2 (move n h1 h4)]
 rw[eq 3 (by decide) (by decide),eq 2 (by decide) (by decide),
    eq 1 (by decide) (by decide),pow_one,(a' 0).1 rfl]
 abel

def ZeroPair (a:A) (π:A→Q) (p:Perm Q) (G:SimpleGraph A):Prop:=
 ∃ P T:Perm A,Cover a π P p ∧ Cover a π T p ∧ Frame a P T G ∧
   (P^4) 0=0 ∧ (T^4) 0=0

theorem flip_two (f:Fibers a π m) (hn:4=Fintype.card Q)
 (l:Cover a π (Equiv.addRight b) p) (r:Cover a π (Equiv.addRight c) p)
 (fr:Frame a (Equiv.addRight b) (Equiv.addRight c) G)
 (e:b+(3:ℕ) • c=0) (e':c+(3:ℕ) • b=0) : ZeroPair a π p G:=by
 obtain ⟨P,pl,ep⟩:=flip_cover f l r (π 0)
 obtain ⟨T,tl,et⟩:=flip_cover f r l (π 0)
 refine ⟨P,T,pl,tl,?_,(flip_return (b:=b) (c:=c) hn pl ep).trans e',
    (flip_return (b:=c) (c:=b) hn tl et).trans e⟩
 constructor
 ·intro x
  constructor
  ·by_cases h:π x=π 0
   ·rw[(ep x).1 h,(et x).1 h];exact (fr.sep x).1.symm
   rw[(ep x).2 h,(et x).2 h];exact (fr.sep x).1
  intro bad
  have v:p (p (π x))=π x:=by
   rw[←pl.proj,←tl.proj,bad]
   simp
  have h:= (circ pl.cyc).injOn_pow_apply (Finset.mem_univ (π x))
    (show 2< (Finset.univ:Finset Q).card by rw[Finset.card_univ];omega)
    (show 0< (Finset.univ:Finset Q).card by rw[Finset.card_univ];omega)
    (by simpa [pow_two,Perm.mul_apply] using v)
  omega
 intro x y
 rw[fr.adj]
 by_cases x0:π x=π 0 <;> by_cases y0:π y=π 0 <;>
  first
  | rw[(ep x).1 x0,(et x).1 x0,(ep y).1 y0,(et y).1 y0];tauto
  | rw[(ep x).1 x0,(et x).1 x0,(ep y).2 y0,(et y).2 y0] <;> tauto
  | rw[(ep x).2 x0,(et x).2 x0,(ep y).1 y0,(et y).1 y0];tauto
  | rw[(ep x).2 x0,(et x).2 x0,(ep y).2 y0,(et y).2 y0] <;> tauto

theorem aligned (f:Fibers a π m) (hn:4=Fintype.card Q)
  (l:Cover a π (Equiv.addRight b) p) (r:Cover a π (Equiv.addRight c) q)
  (fr:Frame a (Equiv.addRight b) (Equiv.addRight c) G) (dir:q=p⁻¹)
  (hu:(Equiv.addRight b^4) 0=0+rung f.size u)
  (hv:(Equiv.addRight c^4) 0=0+rung f.size v)
  (w:Count u d) (k:Count v d) (dv:d∣m) :
  PermDecomp G 3 ∨ (Even m ∧ ZeroPair a π p G):=by
 have z:π 0=π (b+c):=by
  have e:=r.proj (Equiv.addRight b 0)
  rw[l.proj,dir] at e
  simpa using e.symm
 obtain ⟨t,ht⟩:=f.reach _ _ z
 rw[zero_add] at ht
 by_cases sp:3*d≤ m
 ·exact .inl (Braid.tripleSpace f fr l r dir hn ht hu hv w k sp)
 rw[four_move,zero_add] at hu hv
 have rel:4 • t=u+v:=by
  apply rung_inj f.size
  rw[map_nsmul,ht,smul_add,map_add,hu,hv]
 have hh:=(w.rule _).mp (Braid.divisible f.width w k rel)
 have ne:t≠0:=by
  intro e
  rw[e,map_zero] at ht
  apply (fr.sep 0).2
  apply (Equiv.addRight c).injective
  simp [ht.symm]
 have low:=Nat.le_of_dvd (Fin.pos_iff_ne_zero.mpr ne) hh
 have hd:=w.three
 have sz:m=2*d:=by
  obtain ⟨l,e⟩:=dv
  have e':l≤ 2:=by
   by_contra! k
   have:=Nat.mul_le_mul_left d (show 3≤ l by omega)
   nlinarith
  interval_cases l <;> omega
 have same (i:Fin m) (g:d∣i.val) (h:i≠0):i.val=d:=by
  have lo:=Nat.le_of_dvd (Fin.pos_iff_ne_zero.mpr h) g
  obtain ⟨l,e⟩:=g
  have lp:l=1:=by
   by_contra n
   by_cases a:l=0
   ·rw[a,mul_zero] at e;omega
   have:=Nat.mul_le_mul_left d (show 2≤ l by omega)
   omega
  rw[e,lp,mul_one]
 have unit (i:Fin m) (o:Count i d):i=t:=by
  have a:i≠0:=by
   rintro rfl
   let j:Fin m:=⟨d,by omega⟩
   have hj:j∈zmultiples (0:Fin m):=(o.rule _).mpr (dvd_refl _)
   rw[zmultiples_zero_eq_bot,mem_bot] at hj
   have v:j.val=d:=rfl
   rw[hj,Fin.val_zero] at v
   omega
  exact Fin.ext ((same _ ((o.rule _).mp (mem_zmultiples _)) a).trans (same _ hh ne).symm)
 rw[unit u w,ht] at hu
 rw[unit v k,ht] at hv
 have ri:Cover a π (Equiv.addRight (-c)) p:=by
  have t:=r.inverse
  rw[dir,inv_inv,show (Equiv.addRight c)⁻¹=Equiv.addRight (-c) by ext;simp] at t
  exact t
 have fg:=fr.swap.rev.swap
 rw[show (Equiv.addRight c)⁻¹=Equiv.addRight (-c) by ext;simp] at fg
 refine .inr ⟨⟨d,by rw[sz,two_mul]⟩,flip_two f hn l ri fg ?_ ?_⟩
 ·rw[smul_neg,←sub_eq_add_neg,sub_eq_zero]
  calc b = b+c-c := by abel
       _ = (3:ℕ) • c := by rw[←hv];abel
 calc -c+(3:ℕ) • b = (4:ℕ) • b-(b+c) := by abel
      _ = 0 := by rw[hu,sub_self]
end LiftSix
namespace LiftSix
open AddSubgroup Equiv HamDecomp SimpleGraph
open scoped Fin.CommRing
variable {A Q:Type} [AddCommGroup A] [Fintype A] [Fintype Q] {m:ℕ} [NeZero m]
  {a b c:A} {π:A→Q} {p q:Perm Q} {G:SimpleGraph A} {u v:Fin m}

lemma equal_counts (f:Fibers a π m) (hn:4=Fintype.card Q)
  (l:Cover a π (Equiv.addRight b) p) (r:Cover a π (Equiv.addRight c) q)
  (fr:Frame a (Equiv.addRight b) (Equiv.addRight c) G) (pos:p=q∨p=q⁻¹)
  (hu:(Equiv.addRight b^4) 0=0+rung f.size u)
  (hv:(Equiv.addRight c^4) 0=0+rung f.size v)
  (ou:Odd (count u)) (lo:3≤ count u) (eq:count u=count v) :
  PermDecomp G 3 ∨ (Even m ∧ ZeroPair a π p G):=by
 obtain ⟨law,dv⟩:=count_law f.width u
 have w:Count u (count u):=⟨lo,Nat.le_of_dvd (NeZero.pos m) dv,ou,law⟩
 have k:Count v (count u):=⟨lo,w.width,ou,by rw[eq];exact (count_law f.width v).1⟩
 rcases pos with e|e
 ·have ri:=r.inverse
  have fg:=fr.swap.rev.swap
  have neg:(Equiv.addRight c)⁻¹=Equiv.addRight (-c):=by ext;simp
  rw[neg] at ri fg
  have negv:(Equiv.addRight (-c)^4) 0=0+rung f.size (-v):=by
   rw[four_move,zero_add] at hv
   rw[four_move,zero_add,smul_neg,map_neg,hv]
  have kn:Count (-v) (count u):=by
   refine ⟨lo,w.width,ou,fun j=>?_⟩
   have eq':zmultiples (-v)=zmultiples v:=by
    apply le_antisymm
    ·exact zmultiples_le.mpr (neg_mem (mem_zmultiples _))
    apply zmultiples_le.mpr;simp
   rw[eq'];exact k.rule _
  exact aligned f hn l ri fg (by rw[e]) hu negv w kn dv
 exact aligned f hn l r fr (by rw[e,inv_inv]) hu hv w k dv

omit [Fintype Q] in
lemma by_index [DecidableEq A] {S:Finset A}
   (hz:(0:A)∉S) (hs:∀ x∈S,-x∈S) (fr:Frame a (Equiv.addRight b) (Equiv.addRight c) (addCayley (S:Set A)))
   (sz:4*addOrderOf a=Fintype.card A)
   (od:Odd (zmultiples b).index) (lo:5≤ (zmultiples b).index)
   (gt:(zmultiples c).index< (zmultiples b).index) :
   b∈S ∧ 5*addOrderOf b≤ Fintype.card A ∧
    ∀ x∈S,x≠b→ x≠-b→ x+x∉zmultiples b:=by
 have prod (y:A):(zmultiples y).index*addOrderOf y=Fintype.card A:=by
  rw[←Nat.card_zmultiples,(zmultiples y).index_mul_card,Nat.card_eq_fintype_card]
 have small:5*addOrderOf b≤ Fintype.card A:=(Nat.mul_le_mul_right _ lo).trans_eq (prod b)
 have sa:addOrderOf b< addOrderOf a:=by
  have:=addOrderOf_pos b
  omega
 have sc:addOrderOf b< addOrderOf c:=by
  by_contra! h
  have m:=Nat.mul_le_mul_left (zmultiples c).index h
  have f:=Nat.mul_lt_mul_of_pos_right gt (addOrderOf_pos b)
  rw[prod c] at m
  rw[prod b] at f
  omega
 have member (x:A):x∈S ↔ (addCayley (S:Set A)).Adj 0 x:=by
  rw[addCayley_adj]
  have e:-x∈S↔x∈S:=⟨fun h=>by simpa using hs (-x) h,hs x⟩
  simp only [neg_zero,zero_add,add_zero,Finset.mem_coe,e]
  grind
 refine ⟨(member _).mpr ((fr.adj 0 b).mpr (.inr (.inr (.inl (by simp))))),small,?_⟩
 intro x m ne ng h
 have up:=small_order od h
 have adj:=(fr.adj 0 x).mp ((member _).mp m)
 simp only [Equiv.coe_addRight,zero_add,eq_comm (a:=(0:A)),add_eq_zero_iff_eq_neg] at adj
 rcases adj with rfl|rfl|e|e|rfl|rfl
 ·omega
 ·rw[addOrderOf_neg] at up;omega
 ·exact ne e
 ·exact ng e
 ·omega
 rw[addOrderOf_neg] at up;omega
end LiftSix
end QuadCase
