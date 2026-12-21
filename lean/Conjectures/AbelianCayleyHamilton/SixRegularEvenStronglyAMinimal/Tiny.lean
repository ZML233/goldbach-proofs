import Mathlib
import Conjectures.AbelianCayleyHamilton.FourRegularComplete
namespace TinyCase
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
namespace GridAux
open Finset Equiv
variable {Q:Type}
namespace Place
variable [Fintype Q]
lemma power_ne {P:Perm Q} (hp:P.IsCycleOn Set.univ) {k:ℕ}
  (hk:0< k) (hk':k< Fintype.card Q) (a:Q):(P ^ k) a≠a:= by
 have cp:P.IsCycleOn ((univ:Finset Q):Set Q):= by simpa
 intro e
 have eq:k=0:= cp.injOn_pow_apply (mem_univ a)
  (show k∈Set.Iio (univ:Finset Q).card from by simpa using hk')
  (show 0∈Set.Iio (univ:Finset Q).card from by simpa using hk.trans hk')
  (by simpa using e)
 omega
lemma lengths {P:Perm Q} (hp:P.IsCycleOn Set.univ)
  (hn:5≤ Fintype.card Q) (a:Q) :
  P a≠a∧P (P a)≠a∧P (P (P a))≠a∧P (P (P (P a)))≠a:= by
 have p (k:ℕ) (h:0< k) (h':k≤ 4):= power_ne hp h (show k< Fintype.card Q by omega) a
 refine ⟨?_,?_,?_,?_⟩
 ·simpa using p 1 (by decide) (by decide)
 ·simpa [pow_succ',Perm.mul_apply] using p 2 (by decide) (by decide)
 ·simpa [pow_succ',Perm.mul_apply] using p 3 (by decide) (by decide)
 ·simpa [pow_succ',Perm.mul_apply] using p 4 (by decide) (by decide)
end Place
end GridAux
namespace GridAux
variable {Q E:Type} [Fintype Q] [Fintype E]
lemma unsigned (z:Q) (u v:E→ Q) (hc:Fintype.card E + 1=Fintype.card Q)
  (h:∀ f:Q→ ℤ, (∀ i, f (u i)=f (v i))→ ∀ a b, f a=f b) (g:E→ ℚ) :
  ∃ f:Q→ ℚ, ∀ i, f (u i) + f (v i)=g i:= by
 let L:(Q→ ℚ) →ₗ[ℚ] (Option E→ ℚ) :=
  {toFun:= fun f a => match a with
    | none => f z
    | some i => f (u i) + f (v i)
   map_add':= by intro f f'; funext i; cases i <;> simp; ring
   map_smul':= by intro c f; funext i; cases i <;> simp; ring }
 have hi:Function.Injective L:= by
  intro f f' e
  let t (x:Q):ℤ:= if f x=f' x then 1 else 0
  have ez:f z=f' z:= congrFun e none
  have ht (i:E):t (u i)=t (v i):= by
   have ei:f (u i) + f (v i)=f' (u i) + f' (v i):= congrFun e (some i)
   have iff:f (u i)=f' (u i)↔f (v i)=f' (v i):= by constructor <;> intro <;> linarith
   simp [t,iff]
  funext x
  simpa [t,ez] using h t ht x z
 have hd:Module.finrank ℚ (Q→ ℚ)=Module.finrank ℚ (Option E→ ℚ):= by
  simp [← hc]
 obtain ⟨f,hf⟩:= (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi
  (fun i => Option.elim i 0 g)
 exact ⟨f,fun i => congrFun hf (some i)⟩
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
theorem solve_tree (h:TreeGoal) {n m:ℕ} [NeZero m] {A Q:Type}
  [AddCommGroup A] [Fintype A] [Fintype Q] {a:A} {π:A→ Q} {B C:Perm A}
  {G:SimpleGraph A} (w:Frame a B C G) (D E:Cuts n m) (L:Board a π B n m)
  (R:Board a π C n m) (cnt:n=Fintype.card Q) (sz:n=D.u.length + E.u.length + 5)
  (fl:Fits D L) (fr:Fits E R) (meet:SparseMeet L R) (link:Linked D E L R)
  (apart:Apart D E L R):HamDecomp.PermDecomp G 3:= by
 obtain ⟨un,F,hf⟩:= initial w L R
 have hv:= h D E L R cnt sz fl fr meet link apart fl.same_free fr.same_free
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
namespace LiftSix.Tree
open Equiv Finset
open scoped Fin.CommRing
open Classical
variable {m n:ℕ} [NeZero m] {A Q:Type} [AddCommGroup A]
  {a:A} {π:A→ Q} {B C:Perm A}
  {L:Board a π B n m} {R:Board a π C n m} {D E:Cuts n m}
  {f:A→ ℤ}
def jump (a:A) (f:A→ ℤ) (x:A):ℤ:= f (x+a) - f x
structure Rule (D:Cuts n m) (L:Board a π B n m) (f:A→ ℤ):Prop where
 lo:∀ x, D.atPoint L x→ f x=f (B x)
 hi:∀ x, D.atPoint L x→ f (x+a)=f (B x+a)
 sep:∀ x, D.atPoint L x→ ¬ D.atPoint L (B x)
structure Pair (D E:Cuts n m) (L:Board a π B n m) (R:Board a π C n m)
  (f:A→ ℤ):Prop where
 size:n=D.u.length + E.u.length + 5
 linked:Linked D E L R
 sparse:SparseMeet L R
 apart:Apart D E L R
 left:Rule D L f
 right:Rule E R f
 free:∀ x, ¬ D.hit L x→ ¬ E.hit R x→ jump a f x=0
lemma Rule.joint (h:Rule D L f) {x:A} (hx:D.atPoint L x) :
  jump a f x=jump a f (B x):= by
 rw[jump,jump,h.hi x hx,h.lo x hx]
lemma Pair.swap (h:Pair D E L R f):Pair E D R L f where
 size:= by have:= h.size; omega
 linked g i j:= h.linked g j i
 sparse x y i j k l:= h.sparse x y j i l k
 apart x i j:= h.apart x j i
 left:= h.right
 right:= h.left
 free x i j:= h.free x j i
abbrev Ind (D:Cuts n m):= Fin D.u.length ⊕ Bool
def idx (D:Cuts n m):Ind D→ ℕ
 | .inl k => D.u.get k
 | .inr false => n-2
 | .inr true => n-1
lemma tree_index {i:ℕ} (h:D.tree i):∃ e:Ind D, idx D e=i:= by
 rcases h with h|h|h
 ·obtain ⟨j,rfl⟩:= List.mem_iff_get.mp h
  exact ⟨.inl j,rfl⟩
 ·exact ⟨.inr false, by simp [idx]; omega⟩
 ·exact ⟨.inr true, by simp [idx]; omega⟩
lemma mark_index {i:ℕ} {j:Fin m} (h:D.mark i j):D.tree i:= by
 rcases h with ⟨k,hk,rfl,_⟩|⟨hi,_⟩|⟨hi,_⟩
 ·exact Or.inl (List.getElem_mem _)
 ·exact Or.inr (.inl hi)
 ·exact Or.inr (.inr hi)
def source (D E:Cuts n m) (L:Board a π B n m) (R:Board a π C n m)
  (j:ℕ):Ind D ⊕ Ind E→ Q
 | .inl e => L.col (idx D e+j)
 | .inr e => R.col (idx E e+j)
variable [Fintype Q]
lemma Pair.weights (h:Pair D E L R f) (hq:n=Fintype.card Q) (i:ℕ) :
  ∃ g:Q→ ℚ,
   (∀ j, D.tree j→ g (L.col j) + g (L.col (j+1))=if j=i then 1 else 0) ∧
   (∀ j, E.tree j→ g (R.col j) + g (R.col (j+1))=0):= by
 have sz:Fintype.card (Ind D ⊕ Ind E) + 1=Fintype.card Q:= by
  simp only [Ind,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin]
  have:= h.size
  omega
 have conn:∀ g:Q→ ℤ,
   (∀ e, g (source D E L R 0 e)=g (source D E L R 1 e))→ ∀ x y, g x=g y:= by
  intro g e
  apply h.linked
  ·intro j hj
   obtain ⟨z,rfl⟩:= tree_index hj
   exact e (.inl z)
  ·intro j hj
   obtain ⟨z,rfl⟩:= tree_index hj
   exact e (.inr z)
 obtain ⟨g,hg⟩:= GridAux.unsigned (L.col 0) _ _ sz conn
  (Sum.elim (fun e => if idx D e=i then 1 else 0) (fun _ => 0))
 refine ⟨g,?_,?_⟩
 ·intro j hj
  obtain ⟨z,rfl⟩:= tree_index hj
  exact hg (.inl z)
 ·intro j hj
  obtain ⟨z,rfl⟩:= tree_index hj
  exact hg (.inr z)
noncomputable def pulse (D:Cuts n m) (L:Board a π B n m) (f:A→ ℤ) (g:A→ ℚ) (x:A) :=
 if D.atPoint L x then g x * (jump a f x:ℚ) else 0
omit [Fintype Q] in
lemma Rule.both (h:Rule D L f) (g:A→ ℚ) (x:A) :
  pulse D L f g x + pulse D L f (g ∘ B) (B⁻¹ x) =
   if D.hit L x then g x * (jump a f x:ℚ) else 0:= by
 by_cases hx:D.atPoint L x
 ·have hh:D.hit L x:= (Cuts.hit_iff L D x).mpr (.inl hx)
  have nx:¬D.atPoint L (B⁻¹ x):= by
   intro h'
   exact h.sep _ h' (by simpa)
  simp only [pulse,ite_eq_left hx,ite_eq_left hh,ite_eq_right nx,add_zero]
 by_cases nx:D.atPoint L (B⁻¹ x)
 ·have hh:D.hit L x:= (Cuts.hit_iff L D x).mpr (.inr nx)
  simp only [pulse,ite_eq_right hx,ite_eq_left hh,ite_eq_left nx,zero_add,h.joint nx]
  simp
 have hh:¬D.hit L x:= fun e => ((Cuts.hit_iff L D x).mp e).elim hx nx
 simp only [pulse,ite_eq_right hx,ite_eq_right nx,ite_eq_right hh,add_zero]
variable [Fintype A]
noncomputable def flux (D:Cuts n m) (L:Board a π B n m) (f:A→ ℤ) (g:Q→ ℚ):ℚ :=
 ∑ x:A, if D.atPoint L x then
  (g (π x)+g (π (B x))) * (jump a f x:ℚ) else 0
omit [Fintype Q] in
lemma Rule.flux_eq (h:Rule D L f) (g:Q→ ℚ) :
  flux D L f g =
   ∑ x:A, if D.hit L x then g (π x) * (jump a f x:ℚ) else 0:= by
 have eq:flux D L f g=(∑ x, pulse D L f (g ∘ π) x) +
   ∑ x, pulse D L f ((g ∘ π) ∘ B) x:= by
  rw[flux,←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases e:D.atPoint L x <;> simp [pulse,e,add_mul]
 rw[eq,← Equiv.sum_comp (B⁻¹) (pulse D L f ((g ∘ π) ∘ B)),←sum_add_distrib]
 exact sum_congr rfl (fun x _ => h.both (g ∘ π) x)
omit [Fintype Q] in
lemma Pair.balance (h:Pair D E L R f) (g:Q→ ℚ) :
  flux D L f g + flux E R f g=0:= by
 let F:= fun x => g (π x) * (f x:ℚ)
 have eq:(∑ x, (F (x+a)-F x))=0:= by
  rw[sum_sub_distrib,sub_eq_zero]
  exact Equiv.sum_comp (Equiv.addRight a) F
 rw[h.left.flux_eq,h.right.flux_eq,←sum_add_distrib]
 refine Eq.trans ?_ eq
 apply sum_congr rfl
 intro x _
 have j:F (x+a) - F x=g (π x) * (jump a f x:ℚ):= by
  simp [F,L.col_step,jump,mul_sub]
 rw[j]
 by_cases hx:D.hit L x
 ·simp [hx,h.apart x hx]
 by_cases hy:E.hit R x
 ·simp [hx,hy]
 simp [hx,hy,h.free x hx hy]
lemma Pair.rows (h:Pair D E L R f) (hq:n=Fintype.card Q) (i:ℕ) :
  ∑ j∈Finset.univ.filter (D.mark i), jump a f (L.pos i j)=0:= by
 obtain ⟨g,dl,er⟩:= h.weights hq i
 have zr:flux E R f g=0:= by
  apply sum_eq_zero
  intro x _
  split
  next he =>
   obtain ⟨j,k,hk,rfl⟩:= he
   rw[R.along,R.proj,R.proj,er j (mark_index hk),zero_mul]
  rfl
 have zl:= h.balance g
 rw[zr,add_zero] at zl
 let H (x:A):= ∃ j, D.mark i j∧L.pos i j=x
 have hl:flux D L f g=∑ x∈Finset.univ.filter H, (jump a f x:ℚ):= by
  rw[flux,sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases hx:D.atPoint L x
  ·obtain ⟨r,j,hj,rfl⟩:= hx
   rw[ite_eq_left (show D.atPoint L (L.pos r j) from ⟨r,j,hj,rfl⟩),
    L.along,L.proj,L.proj,dl r (mark_index hj)]
   by_cases ri:r=i
   ·subst r
    rw[ite_eq_left rfl, ite_eq_left (show H _ from ⟨j,hj,rfl⟩),one_mul]
   have hn:¬H (L.pos r j):= by
    rintro ⟨k,hk,e⟩
    exact ri (L.exact (Cuts.lt hk) (Cuts.lt hj) e).1.symm
   rw[ite_eq_right ri,ite_eq_right hn,zero_mul]
  have hn:¬H x:= by
   rintro ⟨j,hj,e⟩
   exact hx ⟨i,j,hj,e⟩
  rw[ite_eq_right hx,ite_eq_right hn]
 have hi:(∑ j∈Finset.univ.filter (D.mark i), (jump a f (L.pos i j):ℚ)) =
   ∑ x∈Finset.univ.filter H, (jump a f x:ℚ):= by
  apply sum_bij (fun j _ => L.pos i j)
  ·exact fun j hj => mem_filter.mpr ⟨mem_univ _, j, (mem_filter.mp hj).2,rfl⟩
  ·exact fun _ _ _ _ e => L.rows _ e
  ·intro x hx
   obtain ⟨j,hj,e⟩:= (mem_filter.mp hx).2
   exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,e⟩
  ·intros; rfl
 rw[hl,←hi,←Int.cast_sum] at zl
 exact_mod_cast zl
omit [Fintype Q] [Fintype A] in
lemma pre_unique {i:ℕ} {j k:Fin m} (u:D.pre i j) (v:D.mark i k):k=j:= by
 have lt:= Cuts.pre_lt u
 rcases v with v|h|h
 ·obtain ⟨t,ht,et,rfl⟩:= u
  obtain ⟨r,hr,er,rfl⟩:= v
  have nd:D.u.Nodup:= D.sorted.imp (fun e => Nat.ne_of_lt e)
  have eq:r=t:= nd.getElem_inj_iff.mp (er.trans et.symm)
  subst r
  rfl
 ·omega
 ·omega
lemma Pair.pre_zero (h:Pair D E L R f) (hq:n=Fintype.card Q) {i:ℕ} {j:Fin m}
  (u:D.pre i j):jump a f (L.pos i j)=0:= by
 have eq:= h.rows hq i
 rw[sum_eq_single j] at eq
 ·exact eq
 ·exact fun k hk ne => (ne (pre_unique u (mem_filter.mp hk).2)).elim
 ·exact fun h => (h (mem_filter.mpr ⟨mem_univ _,Or.inl u⟩)).elim
end LiftSix.Tree
namespace LiftSix.Tree
open Equiv Finset
open scoped Fin.CommRing
open Classical
variable {m n i k:ℕ} [NeZero m] {A Q:Type} [AddCommGroup A]
  {a:A} {π:A→ Q} {B C:Perm A}
  {L:Board a π B n m} {R:Board a π C n m} {D E:Cuts n m}
  {f:A→ ℤ} {j r:Fin m} {x:A}
def Fan (n i:ℕ):Prop:= i+2=n∨i+1=n
def opposite (n i:ℕ):= if i+2=n then n else n-2
def Touch (D:Cuts n m) (L:Board a π B n m) (i:ℕ) (x:A) :=
 Fan n i∧∃ j, D.mark i j∧(L.pos i j=x∨L.pos (i+1) j=x)
lemma Rule.low (h:Rule D L f) (u:D.mark i j) :
  f (L.pos i j)=f (L.pos (i+1) j):= by
 rw[←L.along]
 exact h.lo _ ⟨i,j,u,rfl⟩
lemma Rule.high (h:Rule D L f) (u:D.mark i j) :
  f (L.pos i (j+1))=f (L.pos (i+1) (j+1)):= by
 rw[←L.up,←L.up,←L.along]
 exact h.hi _ ⟨i,j,u,rfl⟩
lemma Rule.flat (h:Rule D L f) (h1:0< j.val) (h2:j.val+1< D.d) :
  f (L.pos (n-2) j)=f (L.pos (n-1) j) ∧
  f (L.pos (n-1) j)=f (L.pos n j):= by
 have:= L.three
 have e1:n-2+1=n-1:= by omega
 have e2:n-1+1=n:= by omega
 have j0:j≠0:= by intro e; subst j; simp at h1
 have v:= Fin.val_sub_one_of_ne_zero j0
 by_cases hj:Even j.val
 ·have l:D.mark (n-2) j:= Or.inr (.inl ⟨by omega,h2,hj⟩)
  have r:D.mark (n-1) (j-1):= by
   rw[Nat.even_iff] at hj
   exact Or.inr (.inr ⟨e2,by omega, Nat.odd_iff.mpr (by omega)⟩)
  simpa only [e1,e2,sub_add_cancel] using And.intro (h.low l) (h.high r)
 ·rw[Nat.even_iff] at hj
  have l:D.mark (n-2) (j-1) :=
   Or.inr (.inl ⟨by omega,by omega,Nat.even_iff.mpr (by omega)⟩)
  have r:D.mark (n-1) j:= Or.inr (.inr ⟨e2,h2,Nat.odd_iff.mpr (by omega)⟩)
  simpa only [e1,e2,sub_add_cancel] using And.intro (h.high l) (h.low r)
lemma Rule.middle (h:Rule D L f) (hi:Fan n i) (h1:0< j.val) (h2:j.val+2< D.d) :
  jump a f (L.pos i j)=jump a f (L.pos (opposite n i) j):= by
 have:= L.width
 have:= D.dmax
 have v:(j+1).val=j.val+1:= by
  rw[Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1< m by omega),
   Nat.mod_eq_of_lt (by omega)]
 obtain ⟨e1,e2⟩:= h.flat h1 (by omega)
 obtain ⟨e3,e4⟩:= h.flat (j:=j+1) (by omega) (by omega)
 rw[jump,jump,L.up,L.up,opposite]
 rcases hi with hi|hi
 ·rw[ite_eq_left hi,show i=n-2 by omega,e1,e2,e3,e4]
 ·rw[ite_eq_right (show i+2≠n by omega),show i=n-1 by omega,e1,e3]
lemma fan_mark (hi:Fan n i) (u:D.mark i j) :
  j.val+1< D.d∧((i+2=n∧j.val % 2=0)∨(i+1=n∧j.val % 2=1)):= by
 rcases u with u|⟨e,v,p⟩|⟨e,v,p⟩
 ·have:= Cuts.pre_lt u
  unfold Fan at hi
  omega
 ·exact ⟨v,Or.inl ⟨e,Nat.even_iff.mp p⟩⟩
 ·exact ⟨v,Or.inr ⟨e,Nat.odd_iff.mp p⟩⟩
lemma fan_end (hi:Fan n i) (u:D.mark i j) (w:D.mark i r)
  (h1:¬(0< j.val∧j.val+2< D.d)) (h2:¬(0< r.val∧r.val+2< D.d)) :
  r=j:= by
 have hj:= fan_mark hi u
 have hr:= fan_mark hi w
 have:= Nat.odd_iff.mp D.odd
 apply Fin.ext
 omega
lemma triple_inj (L:Board a π B n m) (hi:n-2≤ i∧i≤ n) (hk:n-2≤ k∧k≤ n)
  (e:L.col i=L.col k):i=k:= by
 have:= L.three
 by_cases a:i=n
 ·subst i
  by_cases b:k=n
  ·exact b.symm
  rw[L.same] at e
  have:= L.inj 0 k (by omega) (by omega) e
  omega
 by_cases b:k=n
 ·subst k
  rw[L.same] at e
  have:= L.inj i 0 (by omega) (by omega) e
  omega
 exact L.inj _ _ (by omega) (by omega) e
lemma opp_three (L:Board a π B n m) (i:ℕ):Triple L (L.col (opposite n i)):= by
 unfold opposite
 split
 ·exact Or.inr (Or.inr rfl)
 ·exact Or.inl rfl
lemma Touch.point (t:Touch D L i x) :
  ∃ k j, (k=i∨k=i+1)∧D.mark i j∧L.pos k j=x:= by
 obtain ⟨hi,j,hj,e|e⟩:= t
 ·exact ⟨i,j,Or.inl rfl,hj,e⟩
 ·exact ⟨i+1,j,Or.inr rfl,hj,e⟩
lemma Touch.col (t:Touch D L i x) :
  Triple L (π x)∧π x≠L.col (opposite n i):= by
 have hi:= t.1
 unfold Fan at hi
 obtain ⟨k,j,hk,hj,rfl⟩:= t.point
 have:= L.three
 rw[L.proj]
 constructor
 ·rcases (show k=n-2∨k=n-1∨k=n by omega) with e|e|e
  ·exact .inl (congrArg _ e)
  ·exact .inr (.inl (congrArg _ e))
  ·exact .inr (.inr (congrArg _ e))
 intro e
 have eq:= triple_inj L (i:=k) (k:=opposite n i) (by omega) (by unfold opposite; split <;> omega) e
 unfold opposite at eq
 split at eq <;> omega
lemma opposite_clear (hi:Fan n i) (u:D.mark i j) :
  ¬ Touch D L k (L.pos (opposite n i) j):= by
 intro t
 have hk:= t.1
 obtain ⟨s,r,hs,hr,e⟩:= t.point
 have hs':n-2≤ s∧s≤ n:= by unfold Fan at hk; omega
 have hz:s=opposite n i:= triple_inj L hs' (by unfold opposite; split <;> omega)
  (by rw[←L.proj s r,e,L.proj])
 subst s
 have he:= L.rows _ e
 subst r
 have hu:= fan_mark hi u
 have hw:= fan_mark hk hr
 have:= L.three
 unfold opposite at hs
 split at hs <;> omega
end LiftSix.Tree
namespace LiftSix
namespace Tree
open Equiv Finset
open scoped Fin.CommRing
open Classical
variable {m n i k:ℕ} [NeZero m] {A Q:Type} [AddCommGroup A]
  {a:A} {π:A→ Q} {B C:Perm A}
  {L:Board a π B n m} {R:Board a π C n m} {D E:Cuts n m}
  {f:A→ ℤ} {j r:Fin m} {x:A}
lemma Rule.jump_eq (h:Rule D L f) (u:D.mark i j)
  (e:L.pos i j=x∨L.pos (i+1) j=x) :
  jump a f (L.pos i j)=jump a f x:= by
 rcases e with rfl|rfl
 ·rfl
 rw[←L.along]
 exact h.joint ⟨i,j,u,rfl⟩
variable [Fintype A] [Fintype Q]
lemma Pair.reason_left (h:Pair D E L R f) (hq:n=Fintype.card Q)
  (hx:jump a f x≠0) (e:D.hit L x):∃ i, Touch D L i x:= by
 obtain ⟨i,j,u,e⟩:= e
 by_cases t:D.pre i j
 ·exact (hx ((h.left.jump_eq u e).symm.trans (h.pre_zero hq t))).elim
 refine ⟨i,?_,j,u,e⟩
 rcases u with u|u|u
 ·exact (t u).elim
 ·exact Or.inl u.1
 ·exact Or.inr u.1
lemma Pair.reason (h:Pair D E L R f) (hq:n=Fintype.card Q)
  (hx:jump a f x≠0):(∃ i, Touch D L i x)∨∃ k, Touch E R k x:= by
 by_cases e:D.hit L x
 ·exact Or.inl (h.reason_left hq hx e)
 by_cases d:E.hit R x
 ·exact Or.inr (h.swap.reason_left hq hx d)
 exact (hx (h.free _ e d)).elim
lemma Pair.fan_zero (h:Pair D E L R f) (hq:n=Fintype.card Q)
  (hi:Fan n i)
  (clear:∀ y, π y=L.col (opposite n i)→ ∀ k, Touch E R k y→ jump a f y=0)
  (u:D.mark i j):jump a f (L.pos i j)=0:= by
 have inner:∀ r, D.mark i r→ (0< r.val∧r.val+2< D.d) →
   jump a f (L.pos i r)=0:= by
  intro r hr mid
  rw[h.left.middle hi mid.1 mid.2]
  by_contra hne
  rcases h.reason hq hne with ⟨k,t⟩|⟨k,t⟩
  ·exact opposite_clear hi hr t
  ·exact hne (clear _ (L.proj _ _) k t)
 by_cases hj:0< j.val∧j.val+2< D.d
 ·exact inner j u hj
 have eq:= h.rows hq i
 rw[sum_eq_single j] at eq
 ·exact eq
 ·intro r hr ne
  have w:= (mem_filter.mp hr).2
  exact inner r w (by by_contra hn; exact ne (fan_end hi u w hj hn))
 ·exact fun h => (h (mem_filter.mpr ⟨mem_univ _,u⟩)).elim
lemma Pair.touch_zero (h:Pair D E L R f) (hq:n=Fintype.card Q) (t:Touch D L i x)
  (clear:∀ y, π y=L.col (opposite n i)→ ∀ k, Touch E R k y→ jump a f y=0) :
  jump a f x=0:= by
 obtain ⟨hi,j,hj,e⟩:= t
 exact (h.left.jump_eq hj e).symm.trans (h.fan_zero hq hi clear hj)
lemma Pair.vanish (h:Pair D E L R f) (hq:n=Fintype.card Q) (t:Touch D L i x) :
  jump a f x=0:= by
 apply h.touch_zero hq t
 intro y ey k tk
 apply h.swap.touch_zero hq tk
 intro z ez l tl
 have e:= h.sparse (π y) (π z) (by rw[ey]; exact opp_three L i) tk.col.1 tl.col.1
  (by rw[ez]; exact opp_three R k)
 exact (tk.col.2 (e.trans ez)).elim
lemma Pair.zero (h:Pair D E L R f) (hq:n=Fintype.card Q) (x:A) :
  jump a f x=0:= by
 by_contra hx
 rcases h.reason hq hx with ⟨i,t⟩|⟨i,t⟩
 ·exact hx (h.vanish hq t)
 ·exact hx (h.swap.vanish hq t)
lemma Pair.fiber (h:Pair D E L R f) (hq:n=Fintype.card Q)
  {x y:A} (eq:π x=π y):f x=f y:= by
 have step:∀ z, f (z+a)=f z:= fun z => sub_eq_zero.mp (h.zero hq z)
 have prev:∀ z, f (z-a)=f z:= by
  intro z
  simpa only [sub_add_cancel] using (step (z-a)).symm
 have many:∀ t:ℤ, f (x+t • a)=f x:= by
  intro t
  induction t using Int.induction_on with
  | zero => simp
  | succ i ih => rw[add_smul,one_smul,←add_assoc,step,ih]
  | pred i ih => rw[sub_smul,one_smul,←add_sub_assoc,prev,ih]
 obtain ⟨k,hk⟩:= AddSubgroup.mem_zmultiples_iff.mp ((L.fibers _ _).mp eq)
 simpa only [hk,add_sub_cancel] using (many k).symm
omit [Fintype A] [Fintype Q] in
lemma exists_mark (w:D.tree i):∃ j, D.mark i j:= by
 have:= D.dmin
 have:= D.dmax
 rcases w with w|w|w
 ·obtain ⟨k,hk,e⟩:= List.mem_iff_getElem.mp w
  exact ⟨_,Or.inl ⟨k,hk,e,rfl⟩⟩
 ·exact ⟨0,Or.inr (.inl ⟨w,by simp; omega,by simp⟩)⟩
 ·have e:(1:Fin m).val=1:= by
   rw[Fin.val_one',Nat.mod_eq_of_lt (by omega)]
  exact ⟨1,Or.inr (.inr ⟨w,by omega,by rw[e]; exact odd_one⟩)⟩
omit [Fintype A] [Fintype Q] in
lemma Rule.agree (h:Rule D L f) {g:Q→ ℤ} (hg:∀ x, g (π x)=f x)
  (i) (w:D.tree i):g (L.col i)=g (L.col (i+1)):= by
 obtain ⟨j,hj⟩:= exists_mark w
 rw[←L.proj i j,←L.proj (i+1) j,hg,hg]
 exact h.low hj
lemma Pair.constant (h:Pair D E L R f) (hq:n=Fintype.card Q) (x y:A):f x=f y:= by
 let g:Q→ ℤ:= fun q => if e:∃ x, π x=q then f (Classical.choose e) else 0
 have hg:∀ x, g (π x)=f x:= by
  intro z
  have e:∃ x, π x=π z:= ⟨z,rfl⟩
  simp only [g,dite_eq_left e]
  exact h.fiber hq (Classical.choose_spec e)
 rw[←hg x,←hg y]
 exact h.linked g (h.left.agree hg) (h.right.agree hg) _ _
end Tree
theorem treeGoal:TreeGoal:= by
 intro m n hm A Q hA fa fq a π B C D E L R hq hs _fitD _fitE sm ln apart nd ne f free lo hi lo' hi'
 have h:Tree.Pair D E L R f:= by
  refine ⟨hs,ln,sm,apart,⟨lo,hi,nd⟩,⟨lo',hi',ne⟩,?_⟩
  intro x hL hR
  rw[Cuts.hit_iff,not_or] at hL hR
  exact sub_eq_zero.mpr (free _ hL.1 hL.2 hR.1 hR.2).symm
 exact h.constant hq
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
open Equiv GridAux
open scoped Fin.CommRing
variable {A Q:Type} [AddCommGroup A] {m n:ℕ} [NeZero m] {a:A} {π:A→ Q}
  {P B C:Perm A} {p q:Perm Q} {f:Fibers a π m}
variable [Fintype Q]
lemma Ready.board_at (D:Ready f n P p) (hn:n=Fintype.card Q)
  (hn3:3≤ n) (o:Q) :
  ∃ L:Board a π P n m, L.twist=D.u ∧
   L.col (n-2)=o∧L.col (n-1)=p o∧L.col n=p (p o):= by
 obtain ⟨L,t,e⟩:= D.board hn hn3 (p (p o))
 have ret (x:Q):(p^n) x=x:= by
  rw[hn,←Finset.card_univ,(circ D.lift.cyc).pow_card_apply (Finset.mem_univ _)]
 refine ⟨L,t,?_,?_,?_⟩
 ·rw[e,←Perm.mul_apply,←pow_succ,←Perm.mul_apply,←pow_succ,show n-2+1+1=n by omega,ret]
 ·rw[e,←Perm.mul_apply,←pow_succ,Nat.sub_add_cancel (by omega),ret]
 ·rw[e,ret]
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
namespace Choice6
def right {v:Fin m} {d:ℕ} (w:Count v d) (n:ℕ):Cuts n m :=
 ⟨d,w.three,w.width,w.odd,[],by simp,by simp,false⟩
lemma fits_right {d} (w:Count R.twist d):Fits (right w n) R:= by
 refine ⟨w.rule,?_⟩
 rintro _ _ ⟨k,hk,_⟩
 exact (Nat.not_lt_zero k hk).elim
end Choice6
end LiftSix
namespace LiftSix
open Equiv GridAux AddSubgroup HamDecomp SimpleGraph
open scoped Fin.CommRing
variable {A Q:Type} [AddCommGroup A] {n m d e:ℕ} [NeZero m]
 {a:A} {π:A→ Q} {B C:Perm A} {p q:Perm Q} {G:SimpleGraph A}
 {L:Board a π B n m} {R:Board a π C n m} {f:Fibers a π m}
lemma zm_neg {T:Type} [AddCommGroup T] (x:T):zmultiples (-x)=zmultiples x:= by
 apply le_antisymm
 ·exact zmultiples_le.mpr (neg_mem (mem_zmultiples _))
 apply zmultiples_le.mpr
 simp
lemma Count.rev {u:Fin m} (w:Count u d):Count (-u) d :=
 ⟨w.three,w.width,w.odd,fun j => by rw[zm_neg]; exact w.rule _⟩
variable [Fintype A] [Fintype Q]
omit [Fintype A] [Fintype Q] in
lemma Cover.inverse (b:Cover a π B p):Cover a π B⁻¹ p⁻¹:= by
 refine ⟨b.cyc.inv,fun x => ?_,fun x => ?_⟩
 ·apply p.injective
  rw[←b.proj]
  simp
 apply B.injective
 rw[b.step]
 simp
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
def Ready.reverse (b:Ready f n B p):Ready f n B⁻¹ p⁻¹ where
 lift:= b.lift.inverse
 u:= -b.u
 d:= b.d
 cnt:= b.cnt.rev
 pow x:= by
  rw[inv_pow]
  apply (B^n).injective
  rw[←Perm.mul_apply,mul_inv_cancel,Perm.one_apply,b.pow,map_neg]
  abel
open GridAux.Place Finset
lemma pow_ret (h:p.IsCycleOn Set.univ) (hn:n=Fintype.card Q):p^n=1:= by
 ext x
 rw[hn,←Finset.card_univ,(circ h).pow_card_apply (Finset.mem_univ _)]
 rfl
lemma range_step (hp:p.IsCycleOn Set.univ) (hq:q.IsCycleOn Set.univ)
  (hn:n=Fintype.card Q) (hs:5≤ n) (adj:∀ x, q x≠p x∧q x≠p⁻¹ x)
  (x:Q):∃ i:ℕ, 2≤ i∧i+2≤ n∧q x=(p^i) x:= by
 have hc:n=(univ:Finset Q).card:= hn.trans Finset.card_univ.symm
 obtain ⟨i,hi,e⟩:= (circ hp).exists_pow_eq (mem_univ x) (mem_univ (q x))
 rw[←hc] at hi
 have z:i≠0:= by
  rintro rfl
  exact (lengths hq (by omega) x).1 (by simpa using e.symm)
 have w:i≠1:= by
  rintro rfl
  exact (adj x).1 (by simpa using e.symm)
 have r:i+1≠n:= by
  intro eq
  apply (adj x).2
  apply p.injective
  rw[←e,←Perm.mul_apply,←pow_succ',eq,pow_ret hp hn]
  simp
 exact ⟨i,by omega,by omega,e.symm⟩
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
omit [Fintype A] in
lemma Cover.unit (h:Cover a π B p) (f:Fibers a π m) (_hn:n=Fintype.card Q)
  {u:Fin m} (hu:∀ x, (B^n) x=x + rung f.size u)
  (hc:count u=1):B.IsCycleOn Set.univ:= by
 apply all_cycle _ 0
 intro x
 obtain ⟨i,_,e⟩:= (circ h.cyc).exists_pow_eq (Finset.mem_univ (π 0)) (Finset.mem_univ (π x))
 obtain ⟨j,hj⟩:= f.reach _ _ ((h.project 0 i).trans e)
 have m:j∈zmultiples u:= (count_law f.width u).1 j |>.mpr (by rw[hc]; exact one_dvd _)
 have ht:rung f.size j∈closure ({rung f.size u}:Set A):= by
  rw[←zmultiples_eq_closure,mem_zmultiples_iff]
  obtain ⟨k,hk⟩:= mem_zmultiples_iff.mp m
  exact ⟨k,by rw[←map_zsmul,hk]⟩
 have step (z:A):B.SameCycle z (z+rung f.size u) :=
  ⟨(n:ℤ),by rw[zpow_natCast,hu]⟩
 have path:= additive_cycle B _ step ht ((B^i) 0)
 rw[hj] at path
 exact (show B.SameCycle 0 ((B^i) 0) from ⟨(i:ℤ),by rw[zpow_natCast]⟩).trans path
omit [Fintype A] in
lemma Cover.prepare (h:Cover a π B p) (f:Fibers a π m) (hn:n=Fintype.card Q)
  (h3:3≤ n) (hB:¬B.IsCycleOn Set.univ) :
  Nonempty (Ready f n B p) ∨
  ∃ u:Fin m, (∀ x, (B^n) x=x + rung f.size u)∧Even (count u):= by
 obtain ⟨u,hu⟩:= h.turn f hn 0
 have r:= h.orbit f hn h3 0 hu
 rcases Nat.even_or_odd (count u) with he|ho
 ·exact .inr ⟨u,r,he⟩
 have ne:count u≠1:= fun t => hB (h.unit f hn r t)
 obtain ⟨hl,hdiv⟩:= count_law f.width u
 exact .inl ⟨⟨h,u,count u,⟨by rw[Nat.odd_iff] at ho; omega,
  Nat.le_of_dvd (NeZero.pos m) hdiv,ho,hl⟩,r⟩⟩
end LiftSix
namespace LiftSix
open Equiv AddSubgroup HamDecomp SimpleGraph
open scoped Fin.CommRing
variable {A Q:Type} [AddCommGroup A] {n m d e x y z k r s:ℕ} [NeZero m]
 {a:A} {π:A→ Q} {B C:Perm A} {p q:Perm Q} {G:SimpleGraph A}
 {L:Board a π B n m} {R:Board a π C n m} {f:Fibers a π m}

inductive Plan : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop
| double5 : Plan 5 3 2 1 3 0 0
| double7 : Plan 7 5 4 3 5 1 2
| five : Plan 5 1 4 2 4 0 0
| first : Plan 7 1 6 2 6 2 3
| second : Plan 7 1 6 3 6 2 4
| third : Plan 7 1 6 4 6 2 3
| last : Plan 7 3 6 2 6 1 4

def links (n r s:ℕ) := if n=5 then [] else [r,s]
lemma Plan.sorted (h:Plan n x y z k r s) : (links n r s).Pairwise (·< ·) := by cases h <;> decide
lemma Plan.limit (h:Plan n x y z k r s) : ∀ i ∈ links n r s, i+2< n := by cases h <;> simp [links]
def Plan.fan (h:Plan n x y z k r s) (w:Count L.twist d):Cuts n m :=
 ⟨d,w.three,w.width,w.odd,links n r s,h.sorted,
  h.limit,false⟩
structure Meet (L:Board a π B n m) (R:Board a π C n m) (x y z:ℕ) : Prop where
 first : R.col (n-2)=L.col x
 middle : R.col (n-1)=L.col y
 last : R.col n=L.col z
lemma Meet.slide (mt:Meet L R x y z) (i:Fin m) : Meet L (R.slide i) x y z :=
 ⟨mt.first,mt.middle,mt.last⟩
lemma Meet.common (mt:Meet L R x y z) (h:Plan n x y z k r s) : L.col k=R.col k := by
 have hk:k=n-2 ∧ k=x ∨ k=n-1 ∧ k=y:=by cases h <;> decide
 rcases hk with ⟨a,b⟩|⟨a,b⟩
 ·exact (congrArg L.col b).trans (mt.first.symm.trans (congrArg R.col a.symm))
 exact (congrArg L.col b).trans (mt.middle.symm.trans (congrArg R.col a.symm))
lemma Meet.place (mt:Meet L R x y z) (h:Plan n x y z k r s)
  {i j:ℕ} (hi:n-2≤ i∧i≤ n) (hj:n-2≤ j∧j≤ n) (eq:L.col i=R.col j) :
  i=k∧j=k:=by
 have info : 0< x∧x< n∧0< y∧y< n∧0< z∧z+2< n∧
    ((k=n-2∧k=x∧y+2< n)∨(k=n-1∧k=y∧x+2< n)):=by cases h <;> decide
 have eq' : L.col (if i=n then 0 else i)=R.col j :=by split <;> grind [Board.same]
 have lt : (if i=n then 0 else i)< n:=by split <;> omega
 have jj:j=n-2∨j=n-1∨j=n:=by omega
 rcases jj with rfl|rfl|rfl
 ·have := L.inj _ _ lt (by omega) (eq'.trans mt.first)
  split at this <;> omega
 ·have := L.inj _ _ lt (by omega) (eq'.trans mt.middle)
  split at this <;> omega
 have := L.inj _ _ lt (by omega) (eq'.trans mt.last)
 split at this <;> omega

lemma Meet.sparse (mt:Meet L R x y z) (h:Plan n x y z k r s) : SparseMeet L R:=by
 have hit (o:Q) (u:Triple L o) (v:Triple R o) : o=L.col k:=by
  obtain ⟨i,hi,rfl⟩ : ∃ i, (n-2≤ i∧i≤ n)∧o=L.col i :=by
   rcases u with t|t|t <;> exact ⟨_,by constructor <;> omega,t⟩
  obtain ⟨j,hj,eq⟩ : ∃ j, (n-2≤ j∧j≤ n)∧L.col i=R.col j :=by
   rcases v with t|t|t <;> exact ⟨_,by constructor <;> omega,t⟩
  exact congrArg L.col (mt.place h hi hj eq).1
 exact fun _ _ u v w t => (hit _ u v).trans (hit _ w t).symm

set_option maxHeartbeats 4000000 in
lemma Meet.link (mt:Meet L R x y z) (h:Plan n x y z k r s)
  (sur:Function.Surjective π) (w:Count L.twist d) (v:Count R.twist e):
  Linked (h.fan w) (Choice6.right v n) L R:=by
 intro g l t
 have hn:=L.three
 have a:=t (n-2) (.inr (.inl (by omega)))
 have b:=t (n-1) (.inr (.inr (by omega)))
 rw[show n-2+1=n-1 by omega,mt.first,mt.middle] at a
 rw[show n-1+1=n by omega,mt.middle,mt.last] at b
 have u:=l (n-2) (.inr (.inl (by omega)))
 have v:=l (n-1) (.inr (.inr (by omega)))
 rw[show n-2+1=n-1 by omega] at u
 rw[show n-1+1=n by omega,L.same] at v
 have all (o:Q):g o=g (L.col 0):=by
  obtain ⟨w',rfl⟩:=sur o
  obtain ⟨i,hi,j,rfl⟩:=L.onto w'
  rw[L.proj]
  by_cases hn5:n=5
  ·have hx:x=3∧y=2∧z=1∨x=1∧y=4∧z=2:=by cases h <;> omega
   subst n
   rcases hx with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> interval_cases i <;> grind
  have h1:=l r (.inl (by simp [Plan.fan,links,hn5]))
  have h2:=l s (.inl (by simp [Plan.fan,links,hn5]))
  cases h <;> first | contradiction | interval_cases i <;> grind
 intro a b
 rw[all a,all b]
lemma Plan.touch (h:Plan n x y z k r s) {l i:ℕ} {j:Fin m} {w:Count L.twist d}
   (hl:(h.fan w).pre i j) (hi:i=l∨i+1=l) (mem:l=x∨l=y∨l=z) :
   l=z ∧ l≠x ∧ l≠y ∧ j=((h.fan w).level (if z=r∨z=r+1 then 0 else 1):Fin m):=by
 obtain ⟨b,hb,eq,rfl⟩:=hl
 change b< (links n r s).length at hb
 have f:n=5∨n=7:=by cases h <;> decide
 rcases f with hn|hn
 ·simp [links,hn] at hb
 have bb:b=0∨b=1:=by simp [links,hn] at hb;omega
 rcases bb with rfl|rfl
 ·have eq':r=i:=by simpa [Plan.fan,links,hn] using eq
  have a:l=z ∧ l≠x ∧ l≠y ∧ (z=r∨z=r+1):=by cases h <;> omega
  exact ⟨a.1,a.2.1,a.2.2.1,by rw[ite_eq_left a.2.2.2]⟩
 have eq':s=i:=by simpa [Plan.fan,links,hn] using eq
 have a:l=z ∧ l≠x ∧ l≠y ∧ ¬(z=r∨z=r+1):=by cases h <;> omega
 exact ⟨a.1,a.2.1,a.2.2.1,by rw[ite_eq_right a.2.2.2]⟩

lemma right_hit (R:Board a π C n m) {w:Count R.twist e} {o:A}
  (h:(Choice6.right w n).hit R o) :
  ∃ l j, (n-2≤ l∧l≤ n) ∧ j.val+1< e ∧ (l=n → Odd j.val) ∧ R.pos l j=o:=by
 obtain ⟨i,j,(⟨b,hb,_⟩|⟨u,v,t⟩|⟨u,v,t⟩),rfl|rfl⟩:=h
 ·exact (Nat.not_lt_zero b hb).elim
 ·exact (Nat.not_lt_zero b hb).elim
 ·exact ⟨i,j,by omega,v,by omega,rfl⟩
 ·exact ⟨i+1,j,by omega,v,by omega,rfl⟩
 ·exact ⟨i,j,by omega,v,by omega,rfl⟩
 exact ⟨i+1,j,by omega,v,fun _ => t,rfl⟩

lemma interfere (mt:Meet L R x y z) (h:Plan n x y z k r s)
  (al:∀ j,R.pos k j=L.pos k j) (w:Count L.twist d) (v:Count R.twist e)
  (t:Fin m) (lo:d≤ t.val) (hi:t.val+e≤ m+1)
  (bad:¬Apart (h.fan w) (Choice6.right v n) L (R.slide t)) :
  ∃ j:Fin m, j.val+1< e ∧ Odd j.val ∧
    R.pos n (t+j)=L.pos z ((h.fan w).level (if z=r∨z=r+1 then 0 else 1)):=by
 unfold Apart at bad
 push Not at bad
 obtain ⟨o,hl,hr⟩:=bad
 obtain ⟨l,j,hl',hj,oj,rfl⟩:=right_hit (w:=show Count (R.slide t).twist e from v) _ hr
 obtain ⟨i,u,mrk,eq⟩:=hl
 obtain ⟨b,hb,eu⟩ : ∃ b,(i=b∨i+1=b)∧L.pos b u=R.pos l (t+j):=by
  rcases eq with eq|eq
  ·exact ⟨i,.inl rfl,eq⟩
  exact ⟨i+1,.inr rfl,eq⟩
 have ec:L.col b=R.col l:=by rw[←L.proj b u,eu,R.proj]
 rcases mrk with pre|mark
 ·have lt:=Cuts.pre_lt pre
  have info:0< x∧x< n∧0< y∧y< n∧0< z∧z+2< n:=by cases h <;> decide
  have jl:l=n-2∨l=n-1∨l=n:=by omega
  rcases jl with rfl|rfl|rfl
  ·have e:=L.inj _ _ (by omega) (by omega) (ec.trans mt.first)
   exact ((h.touch pre hb (.inl e)).2.1 e).elim
  ·have e:=L.inj _ _ (by omega) (by omega) (ec.trans mt.middle)
   exact ((h.touch pre hb (.inr (.inl e))).2.2.1 e).elim
  have e:=L.inj _ _ (by omega) (by omega) (ec.trans mt.last)
  have a:=(h.touch pre hb (.inr (.inr e))).2.2.2
  exact ⟨j,hj,oj rfl,by rw[←eu,a,e]⟩
 have bnd:u.val+1< d∧n-2≤ b∧b≤ n:=by
  rcases mark with m|m <;> exact ⟨m.2.1,by omega⟩
 obtain ⟨rfl,rfl⟩:=mt.place h bnd.2 hl' ec
 rw[al] at eu
 have eq:=congrArg Fin.val (L.rows _ eu)
 rw[Fin.val_add,Nat.mod_eq_of_lt (by omega)] at eq
 omega
lemma Count.half {u:Fin m} (w:Count u d) (ev:Even m) : 2*d≤ m:=by
 have ew:=w.width
 have eo:=Nat.odd_iff.mp w.odd
 rw[Nat.even_iff] at ev
 let j:Fin m:=⟨d,by omega⟩
 have x:=(w.rule j).mpr (dvd_refl d)
 have dv:=(w.rule (-j)).mp ((zmultiples _).neg_mem x)
 have jv:j.val=d:=rfl
 have hd:=w.three
 rw[Fin.val_neg',jv,Nat.mod_eq_of_lt (by omega)] at dv
 have :=Nat.le_of_dvd (by omega) dv
 omega
variable [Fintype Q] [Fintype A]
lemma apply_plan (mt:Meet L R x y z) (h:Plan n x y z k r s)
  (hn:n=Fintype.card Q) (em:Even m) (fr:Frame a B C G) (fs:Fibers a π m)
  (w:Count L.twist d) (v:Count R.twist e) : PermDecomp G 3:=by
 obtain ⟨t,eq⟩:=L.align R (mt.common h) fs.size
 let U:=R.slide t
 have mt':Meet L U x y z:=mt.slide t
 have v':Count U.twist e:=v
 have fit:Fits (h.fan w) L:=by
  refine ⟨w.rule,?_⟩
  rintro _ _ ⟨b,hb,eq',_⟩ rfl
  have mem:0∈links n r s:=eq' ▸ List.getElem_mem hb
  cases h <;> simp [links] at mem
 by_contra bad
 have fail (u:Fin m):¬Apart (h.fan w) (Choice6.right v' n) L (U.slide u):=by
  intro clear
  apply bad
  apply solve_tree treeGoal fr (h.fan w) (Choice6.right v' n) L (U.slide u) hn _
   fit (Choice6.fits_right (R:=U.slide u) v') ((mt'.slide u).sparse h)
   ((mt'.slide u).link h fs.onto w v') clear
  cases h <;> rfl
 have ed:=w.half em
 have ee:=v.half em
 have e3:=v.three
 let a:Fin m:=⟨d,by omega⟩
 have av:a.val=d:=rfl
 have av':(a+1).val=d+1:=by rw[val_next (by omega),av]
 obtain ⟨i,hi,oi,qi⟩:=interfere mt' h eq w v' a (by omega) (by omega) (fail a)
 obtain ⟨j,hj,oj,qj⟩:=interfere mt' h eq w v' (a+1) (by omega) (by omega) (fail (a+1))
 have r:=U.rows _ (qi.trans qj.symm)
 rw[add_assoc,add_comm 1 j] at r
 have z:=congrArg Fin.val (add_left_cancel r)
 rw[val_next (by omega)] at z
 rw[Nat.odd_iff] at oi oj
 omega
lemma Plan.minSize (h:Plan n x y z k r s):3≤ n:=by cases h <;> decide
omit [Fintype Q] in
lemma go_back (p:Perm Q) (o:Q):p (p⁻¹ o)=o:=by simp
omit [Fintype Q] in
lemma back_go (p:Perm Q) (o:Q):p⁻¹ (p o)=o:=by simp
def Pattern (n i j:ℕ) := ∃ u v,Plan n (i-1) (n-1) (j-1) (n-1) u v
lemma patterns (hn:n=5∨n=7) {i j:ℕ} (hi:2≤ i∧i+2≤ n) (hj:2≤ j∧j+2≤ n) (ne:i≠j) :
    Pattern n i j ∨ Pattern n j i ∨ Pattern n (n-i) (n-j) ∨ Pattern n (n-j) (n-i) := by
 have small : n=5 → i=2∧j=3∨i=3∧j=2:=by omega
 rcases hn with hn|hn
 ·specialize small hn
  subst n
  have e : Pattern 5 2 3:=⟨0,0,Plan.five⟩
  rcases small with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> tauto
 subst n
 have go (u v:ℕ) (h:u=2∧3≤ v∧v≤ 5∨u=4∧v=3):Pattern 7 u v:=by
  rcases h with ⟨rfl,h,g⟩|⟨rfl,rfl⟩
  ·interval_cases v
   ·exact ⟨2,3,Plan.first⟩
   ·exact ⟨2,4,Plan.second⟩
   exact ⟨2,3,Plan.third⟩
  exact ⟨1,4,Plan.last⟩
 by_contra! bad
 have a:=mt (go _ _) bad.1
 have b:=mt (go _ _) bad.2.1
 have c:=mt (go _ _) bad.2.2.1
 have d:=mt (go _ _) bad.2.2.2
 omega

lemma centered (hn:n=Fintype.card Q) (em:Even m) (fr:Frame a B C G)
  (b:Ready f n B p) (c:Ready f n C q) (o:Q) {i j:ℕ}
  (hi:2≤ i) (hj:2≤ j) (pat:Pattern n i j)
  (l:q⁻¹ o=(p^i) o) (r:q o=(p^j) o) : PermDecomp G 3:=by
 obtain ⟨u,v,h⟩:=pat
 have lo:3≤ n:=h.minSize
 obtain ⟨L,lw,le⟩:=b.board hn lo (p o)
 obtain ⟨R,rw,r1,r2,r3⟩:=c.board_at hn lo (q⁻¹ o)
 have head (k:ℕ) (hk:1≤ k):L.col (k-1)=(p^k) o:=by
  rw[le,←Perm.mul_apply,←pow_succ,Nat.sub_add_cancel hk]
 apply apply_plan (L:=L) (R:=R) _ h hn em fr f (lw.symm ▸ b.cnt) (rw.symm ▸ c.cnt)
 constructor
 ·rw[head i (by omega),r1,l]
 ·rw[head n (by omega),r2,pow_ret b.lift.cyc hn]
  simp
 rw[head j (by omega),r3,go_back,r]

lemma facing (hn:n=Fintype.card Q) (em:Even m) (fr:Frame a B C G)
  (b:Ready f n B p) (c:Ready f n C q) (sz:n=5∨n=7) (dir:q=p⁻¹) : PermDecomp G 3:=by
 obtain ⟨o⟩:=Fintype.card_pos_iff.mp (show 0< Fintype.card Q by omega)
 have lo:3≤ n:=by omega
 obtain ⟨L,lw,le⟩:=b.board hn lo (p (p o))
 obtain ⟨R,rw,r1,r2,r3⟩:=c.board_at hn lo o
 have head (k:ℕ) (hk:2≤ k):L.col (k-2)=(p^k) o:=by
  rw[le,←Perm.mul_apply,←pow_succ,←Perm.mul_apply,←pow_succ,show k-2+1+1=k by omega]
 have pat:∃u v,Plan n (n-2) (n-3) (n-4) (n-2) u v:=by
  rcases sz with rfl|rfl
  ·exact ⟨0,0,Plan.double5⟩
  exact ⟨1,2,Plan.double7⟩
 obtain ⟨u,v,h⟩:=pat
 apply apply_plan (L:=L) (R:=R) _ h hn em fr f (lw.symm ▸ b.cnt) (rw.symm ▸ c.cnt)
 constructor
 ·rw[head n (by omega),r1,pow_ret b.lift.cyc hn]
  rfl
 ·apply p.injective
  rw[r2,dir,go_back,show n-3=n-1-2 by omega,head _ (by omega),
    ←Perm.mul_apply,←pow_succ',Nat.sub_add_cancel (by omega),pow_ret b.lift.cyc hn]
  rfl
 apply p.injective
 apply p.injective
 rw[r3,dir,go_back,go_back,show n-4=n-2-2 by omega,head _ (by omega),
   ←Perm.mul_apply,←pow_two,←Perm.mul_apply,←pow_add,show 2+(n-2)=n by omega,pow_ret b.lift.cyc hn]
 rfl

lemma tiny_pair (hn:n=Fintype.card Q) (em:Even m) (fr:Frame a B C G)
  (b:Ready f n B p) (c:Ready f n C q) (sz:n=5∨n=7)
  (pos:p=q∨p=q⁻¹∨(∀ x,q x≠p x∧q x≠p⁻¹ x)) : PermDecomp G 3:=by
 rcases pos with eq|eq|adj
 ·exact facing hn em fr.swap.rev.swap b c.reverse sz (by rw[eq])
 ·exact facing hn em fr b c sz (by rw[eq,inv_inv])
 obtain ⟨o⟩:=Fintype.card_pos_iff.mp (show 0< Fintype.card Q by omega)
 have back (x:Q): q⁻¹ x≠p x ∧ q⁻¹ x≠p⁻¹ x:=by
  constructor
  ·intro t
   apply (adj (p x)).2
   rw[back_go,←t,go_back]
  intro t
  apply (adj (p⁻¹ x)).1
  rw[go_back,←t,go_back]
 obtain ⟨i,il,iu,ie⟩:=range_step b.lift.cyc c.lift.cyc.inv hn (by omega) back o
 obtain ⟨j,jl,ju,je⟩:=range_step b.lift.cyc c.lift.cyc hn (by omega) adj o
 have ne:i≠j:=by
  rintro rfl
  apply (GridAux.Place.lengths c.lift.cyc (by omega) o).2.1
  rw[je,←ie,go_back]
 have inv (u:ℕ) (hu:u≤ n):(p^u) o=(p⁻¹^(n-u)) o:=by
  apply (p^(n-u)).injective
  rw[←Perm.mul_apply,←pow_add,Nat.sub_add_cancel hu,pow_ret b.lift.cyc hn,
    inv_pow,←Perm.mul_apply,mul_inv_cancel]
 rcases patterns sz ⟨il,iu⟩ ⟨jl,ju⟩ ne with pat|pat|pat|pat
 ·exact centered hn em fr b c o il jl pat ie je
 ·exact centered hn em fr.swap.rev.swap b c.reverse o jl il pat (by rw[inv_inv];exact je) ie
 ·exact centered hn em fr.rev b.reverse c o (by omega) (by omega) pat (ie.trans (inv _ (by omega))) (je.trans (inv _ (by omega)))
 exact centered hn em fr.rev.swap.rev.swap b.reverse c.reverse o (by omega) (by omega) pat
   (by rw[inv_inv];exact je.trans (inv _ (by omega))) (ie.trans (inv _ (by omega)))

theorem tiny (hn:n=Fintype.card Q) (em:Even m) (fr:Frame a B C G) (f:Fibers a π m)
  (b:Cover a π B p) (c:Cover a π C q) (sz:n=5∨n=7)
  (pos:p=q∨p=q⁻¹∨(∀ x,q x≠p x∧q x≠p⁻¹ x))
  (odd:∀ u, ((B^n) 0=0+rung f.size u ∨ (C^n) 0=0+rung f.size u) → Odd (count u)):
  PermDecomp G 3:=by
 have ha:3≤ addOrderOf a:=f.size ▸ f.width
 by_cases hB:B.IsCycleOn Set.univ
 ·exact fr.one c b (by omega) ha f.eq hB
 by_cases hC:C.IsCycleOn Set.univ
 ·exact fr.swap.one b c (by omega) ha f.eq hC
 have prep {P:Perm A} {r:Perm Q} (d:Cover a π P r) (hd:¬ P.IsCycleOn Set.univ) (pe:P=B∨P=C):
   Nonempty (Ready f n P r):=by
  refine (d.prepare f hn (by omega) hd).resolve_right ?_
  rintro ⟨u,eq,hu⟩
  apply Nat.not_even_iff_odd.mpr _ hu
  apply odd u
  rcases pe with rfl|rfl
  ·exact .inl (eq 0)
  exact .inr (eq 0)
 obtain ⟨l⟩:=prep b hB (.inl rfl)
 obtain ⟨r⟩:=prep c hC (.inr rfl)
 exact tiny_pair hn em fr l r sz pos
end LiftSix
namespace LiftSix
open AddSubgroup HamDecomp SimpleGraph Equiv Finset
variable {A:Type} [AddCommGroup A] [Fintype A] {a b c:A}

def Separated (x y:A):Prop := x≠y∧x≠-y
omit [Fintype A] in
lemma Separated.flip (h:Separated a b):Separated b a :=
  ⟨h.1.symm,fun e => h.2 (neg_eq_iff_eq_neg.mp e.symm)⟩

structure Gen (a b c:A):Prop where
  a0:a≠0
  b0:b≠0
  c0:c≠0
  bc:Separated b c
  top:zmultiples a ⊔ (zmultiples b ⊔ zmultiples c)=⊤
omit [Fintype A] in
lemma right_cycle (ht:zmultiples a=⊤):
    (Equiv.addRight a).IsCycleOn Set.univ:= by
  apply all_cycle _ 0
  intro y
  have hy:y∈AddSubgroup.closure ({a}:Set A):= by
    rw [← zmultiples_eq_closure,ht]
    trivial
  simpa only [zero_add] using
    (additive_cycle (Equiv.addRight a) a (fun x => (Equiv.Perm.SameCycle.refl _ x).apply_right) hy 0)
variable [DecidableEq A] {S:Finset A} {x:A}

def rest (S:Finset A) (a:A) := S \ {a,-a}
omit [Fintype A] in
@[simp] lemma mem_rest:x∈rest S a↔x∈S∧x≠a∧x≠-a:= by
  simp [rest]
omit [Fintype A] in
lemma remove_pair (hn:a≠-a)
    (hz:(0:A)∉S) (hs:∀ x∈S, -x∈S) (ha:a∈S):
    (rest S a).card=S.card - 2∧(0:A)∉rest S a ∧
    (∀ x∈rest S a, -x∈rest S a) ∧
    (S:Set A)=insert a (insert (-a) (rest S a:Set A)):= by
  have sub:({a,-a}:Finset A) ⊆ S:= by
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact ha
    · rw [mem_singleton.mp hx]
      exact hs _ ha
  refine ⟨?_,fun h => hz (mem_rest.mp h).1,?_,?_⟩
  · rw [rest,card_sdiff_of_subset sub,card_pair hn]
  · intro x hx
    obtain ⟨m,p,q⟩ := mem_rest.mp hx
    exact mem_rest.mpr ⟨hs _ m,fun e => q (neg_eq_iff_eq_neg.mp e),fun e => p (neg_inj.mp e)⟩
  · ext x
    simp only [mem_coe,Set.mem_insert_iff,mem_rest]
    have hn' := hs _ ha
    grind
omit [Fintype A] in
lemma select (ha:a∈S)
    (hz:(0:A)∉S) (hs:∀ x∈S, -x∈S) (hc:S.card=6)
    (ht:AddSubgroup.closure (S:Set A)=⊤) (hn:∀ x∈S, x+x≠0)
    (hi:∀ x∈S, x≠a→ x≠-a→ x+x∉zmultiples a):
    ∃ b c:A, Gen a b c∧b+b∉zmultiples a∧c+c∉zmultiples a ∧
      (S:Set A)={a,-a,b,-b,c,-c}:= by
  have ns (x) (hx:x∈S):x≠-x := mt eq_neg_iff_add_eq_zero.mp (hn x hx)
  obtain ⟨hca,hza,hsa,ea⟩ := remove_pair (ns a ha) hz hs ha
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (rest S a).card by omega)
  obtain ⟨hcb,hzb,hsb,eb⟩ := remove_pair (ns b (mem_rest.mp hb).1) hza hsa hb
  obtain ⟨c,hc'⟩ := card_pos.mp (show 0 < (rest (rest S a) b).card by omega)
  obtain ⟨hcc,_,_,ec⟩ := remove_pair (ns c (mem_rest.mp (mem_rest.mp hc').1).1) hzb hsb hc'
  have he:rest (rest (rest S a) b) c=∅ := card_eq_zero.mp (by omega)
  have eq:(S:Set A)={a,-a,b,-b,c,-c}:= by
    rw [ea,eb,ec,he,coe_empty]
    ext x
    simp
  obtain ⟨bm,ba⟩ := mem_rest.mp hb
  obtain ⟨cm',cb⟩ := mem_rest.mp hc'
  obtain ⟨cm,ca⟩ := mem_rest.mp cm'
  have nz (x) (m:x∈S):x≠0 := fun e => hz (e ▸ m)
  refine ⟨b,c,⟨nz a ha,nz b bm,nz c cm,
    Separated.flip cb,?_⟩,hi b bm ba.1 ba.2,hi c cm ca.1 ca.2,eq⟩
  apply eq_top_iff.mpr
  rw [← ht,eq]
  apply (AddSubgroup.closure_le _).mpr
  intro x hx
  have am:a∈zmultiples a ⊔ (zmultiples b ⊔ zmultiples c) := mem_sup_left (mem_zmultiples _)
  have bm':b∈zmultiples a ⊔ (zmultiples b ⊔ zmultiples c) :=
    mem_sup_right (mem_sup_left (mem_zmultiples _))
  have cm'':c∈zmultiples a ⊔ (zmultiples b ⊔ zmultiples c) :=
    mem_sup_right (mem_sup_right (mem_zmultiples _))
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  · exact am
  · exact neg_mem am
  · exact bm'
  · exact neg_mem bm'
  · exact cm''
  · exact neg_mem cm''
end LiftSix
namespace LiftSix
open AddSubgroup HamDecomp SimpleGraph Equiv Finset
variable {A:Type} [AddCommGroup A] {a b c:A}
lemma avoid_shift (hs:Separated a b) (x:A):x+a≠x+b∧x≠x+a+b:= by
  simp only [ne_eq,add_right_inj,add_assoc]
  exact ⟨hs.1,fun e => hs.2 (add_eq_zero_iff_eq_neg.mp (add_left_cancel
    (show x+(a+b)=x+0 by rw [add_zero,e.symm])))⟩
end LiftSix
namespace LiftSix
open Equiv AddSubgroup HamDecomp SimpleGraph
open scoped Fin.CommRing
variable {A Q:Type} [AddCommGroup A] [Fintype A] [AddCommGroup Q] [Fintype Q]
    {a b c:A} {m n:ℕ} [NeZero m]

omit [Fintype A] [NeZero m] in
lemma twice {u:Fin m} (hm:Even m) (h:Even u):Even u.val := by
  obtain ⟨j,rfl⟩ := h
  rw [Fin.val_add,Nat.even_iff]
  have eq := Nat.mod_add_div (j.val+j.val) m
  have he := hm.mul_right ((j.val+j.val) / m)
  rw [Nat.even_iff] at he
  omega

omit [Fintype A] in
lemma parity (a:A) (sz:m=addOrderOf a) (lo:3 ≤ m) (hm:Even m) (u:Fin m) :
    Even (count u)↔rung sz u∈zmultiples (a+a) := by
  obtain ⟨law,d⟩ := count_law lo u
  constructor
  · intro h
    have hu:Even u.val :=
      even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp h) ((law u).mp (mem_zmultiples _)))
    obtain ⟨j,hj⟩ := hu
    change u.val • a∈_
    rw [hj,add_smul,←smul_add]
    exact (zmultiples _).nsmul_mem (mem_zmultiples _) _
  intro h
  obtain ⟨z,hz⟩ := mem_zmultiples_iff.mp h
  have eu:Even u := by
    refine ⟨z • (1:Fin m),rung_inj sz ?_⟩
    rw [map_add,map_zsmul,rung_one sz lo,←smul_add,hz]
  rcases (Nat.le_of_dvd (NeZero.pos m) d).eq_or_lt with e|e
  · rwa [e]
  let j:Fin m := ⟨count u,e⟩
  obtain ⟨i,hi⟩ := mem_zmultiples_iff.mp ((law j).mpr (dvd_refl _))
  apply twice (u:=j) hm
  rw [←hi]
  obtain ⟨k,hk⟩ := eu
  exact ⟨i • k,by rw [hk,smul_add]⟩

omit [Fintype A] in
lemma turn_right (b:A) (n:ℕ):(Equiv.addRight b ^ n) 0=n • b := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',Perm.mul_apply,ih,succ_nsmul];rfl

theorem primeOdd [DecidableEq A] (S:Finset A)
    (hv:(0:A)∉S∧(∀ s∈S, -s∈S)∧S.card=6∧closure (S:Set A)=⊤)
    (ht:∀ s∈S, s+s≠0)
    (he:∃ a∈S, ∃ n:ℕ, (n=5∨n=7) ∧ n * addOrderOf a=Fintype.card A ∧
      Even (addOrderOf a) ∧ ∀ s∈S, s≠a→ s≠-a→
       s+s∉zmultiples a ∧ n • s∉zmultiples (a+a)):
    HasHamiltonDecomp (addCayley (S:Set A)) 3:=by
  obtain ⟨hz,hs,hn,hg⟩:=hv
  obtain ⟨a,ha,n,sz,ca,hm,hi⟩:=he
  obtain ⟨b,c,g,ub,uc,eq⟩:=select ha hz hs hn hg ht (fun x hx l r => (hi x hx l r).1)
  rw[eq]
  apply (perm_iff _ _ (by have:=Finset.card_le_univ S;omega)).mpr
  let K:=zmultiples a
  let φ:=QuotientAddGroup.mk' K
  let _:=Fintype.ofFinite (A ⧸ K)
  have sur:Function.Surjective φ:=QuotientAddGroup.mk'_surjective K
  have hk:φ.ker=zmultiples a:=QuotientAddGroup.ker_mk' K
  have card:n=Fintype.card (A ⧸ K):=by
    apply Nat.eq_of_mul_eq_mul_right (addOrderOf_pos a)
    rw[ca,← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,
      ← AddSubgroup.index_eq_card,←Nat.card_zmultiples]
    exact (K.index_mul_card).symm
  let _:Fact n.Prime:=⟨by rcases sz with rfl|rfl <;> decide⟩
  let _:NeZero (addOrderOf a):=⟨(addOrderOf_pos a).ne'⟩
  have fib:Fibers a φ (addOrderOf a):=by
    refine ⟨HamFour.order_ge_three (mt neg_eq_iff_add_eq_zero.mp (ht a ha)),rfl,sur,?_⟩
    intro x y
    rw[←hk,AddMonoidHom.mem_ker,map_sub,sub_eq_zero,eq_comm]
  have gen {x:A} (hx:x+x∉zmultiples a):
      Cover a φ (Equiv.addRight x) (Equiv.addRight (φ x)):=by
    have t:φ x≠0:=by
      intro h
      apply hx
      rw[←hk,AddMonoidHom.mem_ker,map_add,h,add_zero]
    have z:=zmultiples_eq_top_of_prime_card (Nat.card_eq_fintype_card.trans card.symm) t
    exact ⟨right_cycle z,fun u =>map_add φ u x,fun u =>add_right_comm u a x⟩
  have odd {x:A} (hx:x+x∉zmultiples a) (xs:x∈S) {u:Fin (addOrderOf a)}
      (e:(Equiv.addRight x^n) 0=0+rung fib.size u) : Odd (count u):=by
    rw[turn_right,zero_add] at e
    apply Nat.not_even_iff_odd.mp
    rw[parity a fib.size fib.width hm,←e]
    apply (hi x xs _ _).2
    ·rintro rfl
     exact hx (add_mem (mem_zmultiples _) (mem_zmultiples _))
    rintro rfl
    exact hx (add_mem (neg_mem (mem_zmultiples _)) (neg_mem (mem_zmultiples _)))
  apply tiny card hm _ fib (gen ub) (gen uc) sz
  ·by_cases e:φ b=φ c
   ·exact .inl (by rw[e])
   by_cases e':φ b= -φ c
   ·exact .inr (.inl (by ext;simp [e']))
   refine .inr (.inr fun x => ⟨?_,?_⟩)
   ·exact (avoid_shift ⟨e,e'⟩ x).1.symm
   intro v
   apply (avoid_shift (Separated.flip ⟨e,e'⟩) x).2
   change x=Equiv.addRight (φ b) (Equiv.addRight (φ c) x)
   rw[v];simp
  ·rintro u (e|e)
   ·exact odd ub (by change b∈(S:Set A);rw[eq];simp) e
   exact odd uc (by change c∈(S:Set A);rw[eq];simp) e
  constructor
  ·intro x
   refine ⟨(avoid_shift g.bc x).1,fun e => (avoid_shift g.bc x).2 ?_⟩
   change x=Equiv.addRight c (Equiv.addRight b x)
   rw[e];simp
  intro x y
  rw[insert_adj g.a0,pair_adj g.b0 g.c0]
  rfl
end LiftSix
end TinyCase
