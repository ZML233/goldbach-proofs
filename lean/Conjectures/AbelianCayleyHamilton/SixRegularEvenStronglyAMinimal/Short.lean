import Mathlib
import Conjectures.AbelianCayleyHamilton.FourRegularComplete
namespace ShortCase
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
  (hn:6≤ Fintype.card Q) (a:Q) :
  P a≠a∧P (P a)≠a∧P (P (P a))≠a∧P (P (P (P a)))≠a:= by
 have p (k:ℕ) (h:0< k) (h':k≤ 4):= power_ne hp h (show k< Fintype.card Q by omega) a
 refine ⟨?_,?_,?_,?_⟩
 ·simpa using p 1 (by decide) (by decide)
 ·simpa [pow_succ',Perm.mul_apply] using p 2 (by decide) (by decide)
 ·simpa [pow_succ',Perm.mul_apply] using p 3 (by decide) (by decide)
 ·simpa [pow_succ',Perm.mul_apply] using p 4 (by decide) (by decide)
variable [DecidableEq Q]
def win (P:Perm Q) (x:Q):Finset Q:= {x,P.symm x,P.symm (P.symm x)}
omit [Fintype Q] in
lemma win_card (P:Perm Q) (x:Q):(win P x).card≤ 3:= by
 unfold win
 have:= card_insert_le x ({P.symm x,P.symm (P.symm x)}:Finset Q)
 have:= card_insert_le (P.symm x) ({P.symm (P.symm x)}:Finset Q)
 simp only [card_singleton] at *
 omega
omit [Fintype Q] in
lemma win_mem (P:Perm Q) (x y:Q):x∈win P y↔x=y∨P x=y∨P (P x)=y:= by
 simp only [win,mem_insert,mem_singleton,P.eq_symm_apply]
lemma win_inj {P:Perm Q} (hp:P.IsCycleOn Set.univ) (hn:9≤ Fintype.card Q)
    {x y:Q} (e:win P x=win P y):x=y:= by
  have hx:x∈win P y := e ▸ (win_mem P x x).mpr (Or.inl rfl)
  have hy:y∈win P x := e.symm ▸ (win_mem P y y).mpr (Or.inl rfl)
  rw[win_mem] at hx hy
  have h := lengths hp (by omega) x
  grind only

lemma initial {P J:Perm Q} (hp:P.IsCycleOn Set.univ) (hj:J.IsCycleOn Set.univ)
    (hn:9≤ Fintype.card Q):
    ∃ x r:Q, r∉win P x ∪ win P (J x) ∪ win P (J (J x)):= by
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card Q by omega)
  by_contra! hall
  let F := win P (J x) ∪ win P (J (J x))
  have cf:F.card≤ 6 := (card_union_le _ _).trans
    (Nat.add_le_add (win_card _ _) (win_card _ _))
  let R := univ \ F
  have cr:3≤ R.card:= by
    unfold R
    rw[card_sdiff_of_subset (subset_univ _),card_univ]
    omega
  have h1:R ⊆ win P x:= by
    intro r hr
    have e := (mem_sdiff.mp hr).2
    have h := hall x r
    simp only [F,mem_union] at e h
    tauto
  have h2:R ⊆ win P (J (J (J x))):= by
    intro r hr
    exact (mem_union.mp (hall (J x) r)).resolve_left (mem_sdiff.mp hr).2
  have eq := (eq_of_subset_of_card_le h2 ((win_card _ _).trans cr)).symm.trans
    (eq_of_subset_of_card_le h1 ((win_card _ _).trans cr))
  exact (lengths hj (by omega) x).2.2.1 (win_inj hp hn eq)

def Size {Q:Type} (n:ℕ) (p q:Perm Q) :=
  9≤ n∨(6≤ n∧(p=q∨p=q⁻¹))

lemma small {P J:Perm Q} (hp:P.IsCycleOn Set.univ) (hj:J.IsCycleOn Set.univ)
    (hn:Size (Fintype.card Q) P J):
    ∃ x r:Q, r∉win P x ∪ win P (J x) ∪ win P (J (J x)):= by
  rcases hn with hn | ⟨hn,h⟩
  · exact initial hp hj hn
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card Q by omega)
  have h3 := power_ne hp (show 0 < 3 by decide) (by omega) x
  have h4 := power_ne hp (show 0 < 4 by decide) (by omega) x
  have h5 := power_ne hp (show 0 < 5 by decide) (by omega) x
  norm_num [pow_succ',Perm.mul_apply] at h3 h4 h5
  have h1 := (lengths hp (by omega) x).1
  have h2 := (lengths hp (by omega) x).2.1
  have n:P (P (P x))∉win P x ∪ win P (P x) ∪ win P (P (P x)):= by
    simp only [mem_union,win_mem,P.injective.eq_iff]
    tauto
  rcases h with h|h
  · subst J
    exact ⟨x,_,n⟩
  have eq:J=P⁻¹ := by simp [h]
  refine ⟨P (P x),P (P (P x)),?_⟩
  rw[eq]
  simp only [Perm.inv_def,Equiv.symm_apply_apply,mem_union] at n ⊢
  tauto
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
def Spot (n x:ℕ):Prop:= 0< x∧x+2<n
structure Three (n x y z:ℕ):Prop where
 first:Spot n x
 second:Spot n y
 third:Spot n z
 xy:x≠y
 xz:x≠z
 yz:y≠z
structure Match (L:Board a π B n m) (R:Board a π C n m) (x y z:ℕ):Prop where
 seq:Three n x y z
 first:R.col (n-2)=L.col x
 second:R.col (n-1)=L.col y
 third:R.col n=L.col z
lemma Match.slide {L:Board a π B n m} {R:Board a π C n m} {x y z}
  (s:Match L R x y z) (j:Fin m):Match L (R.slide j) x y z :=
 ⟨s.seq,s.first,s.second,s.third⟩
lemma Match.sparse {L:Board a π B n m} {R:Board a π C n m} {x y z}
  (s:Match L R x y z):SparseMeet L R:= by
 intro r t hr hr' _ _
 obtain ⟨⟨hx1,hx2⟩,⟨hy1,hy2⟩,⟨hz1,hz2⟩,_⟩:= s.seq
 rw[Triple,s.first,s.second,s.third] at hr'
 rw[Triple,L.same] at hr
 have:= L.three
 rcases hr' with rfl|rfl|rfl <;> rcases hr with h|h|h <;>
  have hh:= L.inj _ _ (by omega) (by omega) h <;> omega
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
lemma triple_layout (U:Ready f n B p) (V:Ready f n C q) (hn:n=Fintype.card Q)
  [DecidableEq Q] (h9:6≤ n)
  (sep:∃ s r, r∉Place.win p s ∪ Place.win p (q s) ∪ Place.win p (q (q s))) :
  ∃ (L:Board a π B n m) (R:Board a π C n m) (x y z:ℕ),
   L.twist=U.u∧R.twist=V.u∧Match L R x y z:= by
 classical
 obtain ⟨s,r,h⟩:= sep
 obtain ⟨L,lw,l1,l2,l3⟩:= U.board_at hn (by omega) r
 obtain ⟨R,rw,r1,r2,r3⟩:= V.board_at hn (by omega) s
 simp only [Finset.mem_union,not_or,Place.win_mem] at h
 have place (o:Q) (e:r≠o∧p r≠o∧p (p r)≠o) :
   ∃ i:ℕ, Spot n i∧o=L.col i:= by
  obtain ⟨t,rfl⟩:= f.onto o
  obtain ⟨i,hi,j,rfl⟩:= L.onto t
  rw[L.proj] at e ⊢
  refine ⟨i,?_,rfl⟩
  rw[←l3,←l2,←l1,L.same] at e
  unfold Spot
  by_contra! w
  rcases (show i=n-2∨i=n-1∨i=0 by omega) with e'|e'|e' <;> rw[e'] at e <;> tauto
 obtain ⟨x,hx,ex⟩:= place _ h.1.1
 obtain ⟨y,hy,ey⟩:= place _ h.1.2
 obtain ⟨z,hz,ez⟩:= place _ h.2
 have sep:= Place.lengths V.lift.cyc (hn ▸ h9) s
 have sep':= Place.lengths V.lift.cyc (hn ▸ h9) (q s)
 refine ⟨L,R,x,y,z,lw,rw,⟨⟨hx,hy,hz,?_,?_,?_⟩,r1.trans ex,r2.trans ey,r3.trans ez⟩⟩
 ·exact fun e => sep.1 (ey.trans ((congrArg L.col e.symm).trans ex.symm))
 ·exact fun e => sep.2.1 (ez.trans ((congrArg L.col e.symm).trans ex.symm))
 exact fun e => sep'.1 (ez.trans ((congrArg L.col e.symm).trans ey.symm))
end LiftSix
namespace LiftSix
structure Choice6 (n x y z:ℕ) where
 u:List ℕ
 sorted:u.Pairwise (·< ·)
 short:∀ i∈u, i+2<n
 size:n=u.length + 5
 free:∀ i∈u, i≠y∧i+1≠y
 single:∀ i∈u, ∀ j∈u, (i=z∨i+1=z)→ (j=z∨j+1=z)→ i=j
 conn:∀ g:ℕ→ ℤ, g n=g 0→ g x=g y→ g y=g z →
  (∀ i, i∈u∨i+2=n∨i+1=n→ g i=g (i+1)) →
  ∀ i< n, g i=g 0
def Choice6Goal:Prop:= ∀ {n x y z:ℕ}, 6≤ n→ Three n x y z→ Nonempty (Choice6 n x y z)
end LiftSix
namespace LiftSix
namespace Segments
def inner (y w i:ℕ):Prop:= (w< i∧i< y)∨(y< i∧i≤ w)
def outer (y w i:ℕ):Prop:= (i≤ w∧i< y)∨(w< i∧y< i)
lemma choose {n x y z:ℕ} (h:Three n x y z) :
  ∃ w, (w=z∨w+1=z) ∧
  ((inner y w x∧outer y w z)∨(inner y w z∧outer y w x)):= by
 obtain ⟨⟨hx,hx'⟩,⟨hy,hy'⟩,⟨hz,hz'⟩,xy,xz,yz⟩:= h
 unfold inner outer
 by_cases t:(x< z∧z< y)∨(z< y∧y< x)∨(y< x∧x< z)
 ·exact ⟨z-1,by omega⟩
 ·exact ⟨z,by omega⟩
lemma chain {g:ℕ→ ℤ} {a b:ℕ} (hab:a≤ b)
  (step:∀ i, a≤ i→ i< b→ g i=g (i+1)):g a=g b:= by
 induction b, hab using Nat.le_induction with
 | base => rfl
 | succ b hb ih =>
  exact (ih (fun i lo hi => step i lo (by omega))).trans (step b hb (by omega))
lemma connected {n x y z w:ℕ} (hx:x< n) (hz:z< n)
  (sx:inner y w x) (sz:outer y w z) (g:ℕ→ ℤ)
  (circ:g n=g 0) (ex:g x=g y) (ez:g y=g z)
  (step:∀ i, i< n→ i≠y→ i+1≠y→ i≠w→ g i=g (i+1)) :
  ∀ i< n, g i=g 0:= by
 have outside (i:ℕ) (hi:i< n) (t:outer y w i):g i=g 0:= by
  rcases t with t|t
  ·exact (chain (Nat.zero_le i) (fun j lo hj => step j (by omega) (by omega)
    (by omega) (by omega))).symm
  ·exact (chain hi.le (fun j lo hj => step j hj (by omega) (by omega)
    (by omega))).trans circ
 have gy:= ez.trans (outside z hz sz)
 have gx:= ex.trans gy
 intro i hi
 by_cases o:outer y w i
 ·exact outside i hi o
 by_cases e:i=y
 ·exact e ▸ gy
 unfold inner at sx
 unfold outer at o
 rcases le_total i x with lo|lo
 ·exact (chain lo (fun j h1 h2 => step j (by omega) (by omega) (by omega)
   (by omega))).trans gx
 ·exact (chain lo (fun j h1 h2 => step j (by omega) (by omega) (by omega)
   (by omega))).symm.trans gx
end Segments
open Segments Finset
theorem selection:Choice6Goal:= by
 intro n x y z hn h
 obtain ⟨w,hw,hs⟩:= Segments.choose h
 obtain ⟨⟨hx,hx'⟩,⟨hy,hy'⟩,⟨hz,hz'⟩,xy,xz,yz⟩:= h
 have sep:w≠y∧w+1≠y:= by unfold Segments.inner at hs; omega
 let holes:Finset ℕ:= {w,y,y-1}
 let s:= Finset.range (n-2) \ holes
 let u:= s.sort (·≤ ·)
 have mem (i:ℕ):i∈u↔i+2< n∧i≠y∧i+1≠y∧i≠w:= by
  simp only [u,s,holes,Finset.mem_sort,mem_sdiff,mem_range,mem_insert,mem_singleton]
  omega
 have hsub:holes ⊆ Finset.range (n-2):= by
  intro i hi
  simp only [holes,mem_insert,mem_singleton] at hi
  rw[mem_range]
  omega
 have count:holes.card=3:= by
  unfold holes
  rw[card_insert_of_notMem,card_insert_of_notMem,card_singleton]
  ·simp only [mem_singleton]
   omega
  ·simp only [mem_insert,mem_singleton]
   omega
 refine ⟨⟨u,s.sortedLT_sort.pairwise,fun i hi => ((mem i).mp hi).1,?_,?_,?_,?_⟩⟩
 ·simp only [u,s,Finset.length_sort,card_sdiff_of_subset hsub,count,card_range]
  omega
 ·intro i hi
  rw[mem] at hi
  omega
 ·intro i hi j hj ti tj
  rw[mem] at hi hj
  omega
 ·intro g circ ex ez edge
  have step (i:ℕ) (hi:i< n) (a:i≠y) (b:i+1≠y) (c:i≠w) :
    g i=g (i+1):= by
   apply edge
   rw[mem]
   omega
  rcases hs with ⟨sx,sz⟩|⟨sz,sx⟩
  ·exact Segments.connected (by omega) (by omega) sx sz g circ ex ez step
  ·exact Segments.connected (by omega) (by omega) sz sx g circ ez.symm ex.symm step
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
variable (U:Choice6 n x y z)
def left {v:Fin m} {d:ℕ} (w:Count v d) (s:Bool):Cuts n m :=
 ⟨d,w.three,w.width,w.odd,U.u,U.sorted,U.short,s⟩
def right {v:Fin m} {d:ℕ} (w:Count v d) (n:ℕ):Cuts n m :=
 ⟨d,w.three,w.width,w.odd,[],by simp,by simp,false⟩
lemma fits_left {d} (w:Count L.twist d) (s):Fits (U.left w s) L:= by
 refine ⟨w.rule,?_⟩
 rintro i j ⟨k,hk,h,rfl⟩ rfl r hr orr e
 have z:k=0:= by
  by_contra! ne
  have t:= List.pairwise_iff_getElem.mp U.sorted 0 k (by exact Nat.pos_of_ne_zero ne |>.trans_le (show k≤U.u.length from le_of_lt hk)) hk (Nat.pos_of_ne_zero ne)
  change U.u[k]=0 at h
  omega
 subst k
 change r.val+1< d at hr
 by_cases even:Even U.u.length
 ·rw[show (U.left w s).level 0=0 by simp [Cuts.level,left,even],Int.cast_zero] at e
  have hn:r≠0:= by intro h; rw[h] at orr; simp at orr
  have hz:r∈AddSubgroup.zmultiples L.twist:= by
   rw[eq_neg_of_add_eq_zero_left e]
   exact (AddSubgroup.zmultiples _).neg_mem (AddSubgroup.mem_zmultiples _)
  have dv:= (w.rule r).mp hz
  have:= Nat.le_of_dvd (Fin.pos_iff_ne_zero.mpr hn) dv
  omega
 rw[show (U.left w s).level 0=-1 by simp [Cuts.level,left,even],Int.cast_neg,Int.cast_one] at e
 exact low_miss L.width w.width w.rule hr (by rw[←e,add_sub_cancel_left]; exact AddSubgroup.mem_zmultiples _)
lemma fits_right {d} (w:Count R.twist d):Fits (right w n) R:= by
 refine ⟨w.rule,?_⟩
 rintro _ _ ⟨k,hk,_⟩
 exact (Nat.not_lt_zero k hk).elim
lemma linked (surj:Function.Surjective π) (h:Match L R x y z) {d e} {u v:Fin m} (w:Count u d) (g:Count v e)
  (s):Linked (U.left w s) (right g n) L R:= by
 intro f l r
 have hn:= L.three
 have h₁:= r (n-2) (Or.inr (Or.inl (by omega)))
 have h₂:= r (n-1) (Or.inr (Or.inr (by omega)))
 rw[show n-2+1=n-1 by omega,h.first,h.second] at h₁
 rw[show n-1+1=n by omega,h.second,h.third] at h₂
 have eq:= U.conn (fun i => f (L.col i)) (congrArg f L.same) h₁ h₂ l
 have all (q:Q):f q=f (L.col 0):= by
  obtain ⟨a,ha⟩:= surj q
  obtain ⟨i,hi,j,rfl⟩:= L.onto a
  rw[←ha,L.proj]
  exact eq _ hi
 intro p q; rw[all p,all q]
end Choice6
end LiftSix
namespace LiftSix
open Equiv
open scoped Fin.CommRing
variable {A Q:Type} [AddCommGroup A] {m n:ℕ} [NeZero m] {a:A} {π:A→ Q}
  {B C:Perm A} {L:Board a π B n m} {R:Board a π C n m}
  {x y z:ℕ} {d e:ℕ} {u v:Fin m}
def touchIndex (i z:ℕ):Prop:= i=z∨i+1=z
lemma at_inner (L:Board a π B n m) {D:Cuts n m} {t} (ht:Spot n t)
  {q:A} (h:D.hit L q) (hs:π q=L.col t) :
  ∃ k, ∃ hk:k< D.u.length, touchIndex D.u[k] t∧L.pos t (D.level k:Fin m)=q:= by
 obtain ⟨i,j,h,hq⟩:= h
 obtain ⟨lo,hi⟩:= ht
 have hlt:= Cuts.lt h
 have hv:touchIndex i t:= by
  rcases hq with rfl|rfl
  ·rw[L.proj] at hs
   exact Or.inl (L.inj _ _ hlt (by omega) hs)
  rw[L.proj] at hs
  rcases (show i+1≤ n from hlt).eq_or_lt with e|e
  ·rw[e,L.same] at hs
   have:= L.inj _ _ (by omega) (by omega) hs
   omega
  exact Or.inr (L.inj _ _ e (by omega) hs)
 unfold touchIndex at hv
 rcases h with ⟨k,hk,rfl,rfl⟩|h|h
 ·refine ⟨k,hk,hv,?_⟩
  rcases hq with rfl|rfl
  ·rw[L.proj] at hs
   rw[L.inj _ _ (by omega) (by omega) hs]
  rw[L.proj] at hs
  rw[L.inj _ _ (by omega) (by omega) hs]
 ·omega
 ·omega
lemma right_hit (R:Board a π C n m) {g:Count v e} {q:A}
  (h:(Choice6.right g n).hit R q) :
  (∃ j, R.pos (n-2) j=q∧j.val+2< m∧Even j.val) ∨
   π q=R.col (n-1)∨(∃ j, R.pos n j=q∧j.val+1< e∧Odd j.val):= by
 obtain ⟨i,j,(⟨k,hk,_⟩|⟨b,c,p⟩|⟨b,c,p⟩),rfl|rfl⟩:= h
 ·exact (Nat.not_lt_zero k hk).elim
 ·exact (Nat.not_lt_zero k hk).elim
 ·exact Or.inl ⟨j,by rw[show n-2=i by omega],by change j.val+1< e at c; have:= g.width; have o:= Nat.odd_iff.mp g.odd; rw[Nat.even_iff] at p; omega,p⟩
 ·exact Or.inr (Or.inl (by rw[R.proj,show n-1=i+1 by omega]))
 ·exact Or.inr (Or.inl (by rw[R.proj,show n-1=i by omega]))
 exact Or.inr (Or.inr ⟨j,by rw[b],c,p⟩)
def shift (m l:ℕ) [NeZero m]:Fin m:= if Even l then 0 else -1
def pitch (m l:ℕ) [NeZero m] (s:Bool):Fin m:= shift m l + if s then 1+1 else 1
lemma label (D:Cuts n m) (k):(D.level k:Fin m) =
  shift m D.u.length + if Even k then 0 else if D.sign then 1 else -1:= by
 simp only [Cuts.level,shift,Int.cast_add,apply_ite (Int.cast:ℤ→ Fin m),Int.cast_zero,
  Int.cast_neg,Int.cast_one]
lemma level_gap {D:Cuts n m} (hm:3≤ m) (k) (r:Fin m)
  (hr:r.val+2< m) (_he:Even r.val) :
  pitch m D.u.length D.sign + r≠(D.level k:Fin m):= by
 rw[pitch,label,add_assoc,ne_eq,add_right_inj]
 have v:= val_next (j:=r) (by omega)
 have v':= val_next (j:=r+1) (by omega)
 intro h
 rw[add_comm] at h
 have hc:= congrArg Fin.val h
 cases s:D.sign <;> by_cases l:Even k <;>
  simp only [l,s,Bool.false_eq_true,ite_false,ite_true,←add_assoc,
   minus_one_val hm,Fin.val_zero,val_one hm] at hc <;> omega
namespace Choice6
variable {U:Choice6 n x y z}
def Blocked (U:Choice6 n x y z) (L:Board a π B n m) (R:Board a π C n m)
  (w:Count u d) (g:Count v e) (s:Bool):Prop :=
 ∃ q, (U.left w s).hit L q∧(right g n).hit (R.slide (pitch m U.u.length s)) q
lemma clash {w:Count u d} {g:Count v e} {s}
  (mt:Match L R x y z) (al:∀ r, R.pos (n-2) r=L.pos x r)
  (h:U.Blocked L R w g s) :
  ∃ k, ∃ hk:k< U.u.length, touchIndex U.u[k] z∧∃ j:Fin m, j.val+1< m∧Odd j.val ∧
   L.pos z ((U.left w s).level k:Fin m)=R.pos n (pitch m U.u.length s + j):= by
 obtain ⟨q,b,c⟩:= h
 rcases right_hit _ c with ⟨j,rfl,hr,he⟩|mid|⟨j,rfl,hr,he⟩
 ·obtain ⟨k,hk,th,hp⟩:= at_inner L mt.seq.first b (by rw[(R.slide (pitch m U.u.length s)).proj]; exact mt.first)
  change L.pos x _=R.pos (n-2) (pitch m U.u.length s + j) at hp
  rw[al] at hp
  exact (level_gap (D:=U.left w s) L.width k j hr he (L.rows x hp.symm)).elim
 ·obtain ⟨k,hk,th,_⟩:= at_inner L mt.seq.second b (mid.trans mt.second)
  have f:= U.free U.u[k] (List.getElem_mem _)
  exact (th.elim f.1 f.2).elim
 obtain ⟨k,hk,th,hp⟩:= at_inner L mt.seq.third b (by rw[(R.slide (pitch m U.u.length s)).proj]; exact mt.third)
 exact ⟨k,hk,th,j,hr.trans_le g.width,he,hp⟩
lemma no_odd_step {i j:Fin m} (hi:i.val+1< m) (oi:Odd i.val)
  (oj:Odd j.val):j≠i+1:= by
 intro h
 rw[h,val_next hi] at oj
 rw[Nat.odd_iff] at oi oj
 omega
lemma apart (U:Choice6 n x y z)
  (w:Count u d) (g:Count v e)
  (mt:Match L R x y z) (al:∀ r, R.pos (n-2) r=L.pos x r) :
  ∃ s, Apart (U.left w s) (right g n) L (R.slide (pitch m U.u.length s)):= by
 by_contra! fail
 have h (s):U.Blocked L R w g s:= by
  by_contra bad
  exact fail s (fun q b c => bad ⟨q,b,c⟩)
 obtain ⟨i,hi,hz,j,hj,oj,ha⟩:= clash mt al (h false)
 obtain ⟨l,hl,hy,r,hr,orr,b⟩:= clash mt al (h true)
 have eq:i=l:= U.sorted.nodup.getElem_inj_iff.mp
  (U.single _ (List.getElem_mem hi) _ (List.getElem_mem hl) hz hy)
 subst l
 let t:= shift m U.u.length
 by_cases he:Even i
 ·simp only [label,left,he,ite_true,add_zero,pitch,ite_false,Bool.false_eq_true] at ha b
  have z:= R.rows n (ha.symm.trans b)
  have e:j=r+1:= by
   apply add_left_cancel (a:=t+1)
   rw[z]; unfold t
   abel
  exact no_odd_step hr orr oj e
 ·simp only [label,left,he,ite_true,pitch,ite_false,Bool.false_eq_true] at ha b
  have h₂:= congrArg (fun t:A => t+a+a) ha
  change L.pos z (t+ -1) + a + a=R.pos n (t+1+j) + a + a at h₂
  rw[L.up,L.up,R.up,R.up,add_assoc t (-1) 1,neg_add_cancel,add_zero,b] at h₂
  have t₂:= R.rows n h₂
  have e:r=j+1:= by
   apply add_left_cancel (a:=t+(1+1))
   rw[t₂]
   abel
  exact no_odd_step hj oj orr e
end Choice6
end LiftSix
namespace LiftSix
open Equiv AddSubgroup HamDecomp SimpleGraph
open scoped Fin.CommRing
variable {A Q:Type} [AddCommGroup A] [Fintype A] [Fintype Q] {m n:ℕ} [NeZero m]
  {a:A} {π:A→ Q} {f:Fibers a π m}
  {B C:Perm A} {p q:Perm Q} {G:SimpleGraph A}
open GridAux.Place
lemma ready_pair [DecidableEq Q] (hn:n=Fintype.card Q) (h9:6≤ n)
  (sep:∃ s r, r∉win p s ∪ win p (q s) ∪ win p (q (q s)))
  (w:Frame a B C G) (b:Ready f n B p) (c:Ready f n C q):PermDecomp G 3:= by
 obtain ⟨L,R,x,y,z,lw,rw,mt⟩:= triple_layout b c hn h9 sep
 obtain ⟨U⟩:= selection h9 mt.seq
 obtain ⟨t,eq⟩:= L.align R mt.first.symm f.size
 have b₁:Count L.twist b.d:= lw.symm ▸ b.cnt
 have c₁:Count R.twist c.d:= rw.symm ▸ c.cnt
 obtain ⟨s,ha⟩:= U.apart b₁ c₁ (mt.slide t) eq
 have fin:= (mt.slide t).slide (pitch m U.u.length s)
 apply solve_tree treeGoal w (U.left b₁ s) (Choice6.right c₁ n)
  L ((R.slide t).slide (pitch m U.u.length s)) hn U.size (U.fits_left b₁ s)
  (Choice6.fits_right (R:=((R.slide t).slide (pitch m U.u.length s))) c₁) fin.sparse _ ha
 exact U.linked f.onto fin b₁ c₁ s
end LiftSix
namespace LiftSix
open Equiv GridAux AddSubgroup HamDecomp SimpleGraph
open scoped Fin.CommRing
variable {A Q:Type} [AddCommGroup A] {n m d e:ℕ} [NeZero m]
 {a:A} {π:A→ Q} {B C:Perm A} {p q:Perm Q} {G:SimpleGraph A}
 {L:Board a π B n m} {R:Board a π C n m} {f:Fibers a π m}
def short (n:ℕ):= n=6∨n=8
def arms (n:ℕ):= if n=6 then [2] else [2,3,5]
def fan (s:short n) (w:Count L.twist d):Cuts n m :=
 ⟨d,w.three,w.width,w.odd,arms n,by rcases s with h|h <;> rw[h] <;> decide,
  by rcases s with h|h <;> simp [arms,h],true⟩
def bend (n m:ℕ) [NeZero m]:Fin m:= if n=6 then -1 else 1
def low (n m:ℕ) [NeZero m]:Fin m:= if n=6 then -1 else 0
structure Meet (L:Board a π B n m) (R:Board a π C n m):Prop where
 size:short n
 first:R.col (n-2)=L.col (n-2)
 second:R.col (n-1)=L.col 1
 third:R.col n=L.col (n/2)
lemma Meet.slide (h:Meet L R) (i):Meet L (R.slide i):= ⟨h.size,h.first,h.second,h.third⟩
lemma Meet.sparse (h:Meet L R):SparseMeet L R:= by
 have hn:= h.size
 unfold short at hn
 have hit (x) (l:Triple L x) (r:Triple R x):x=L.col (n-2):= by
  rw[Triple,h.first,h.second,h.third] at r
  rw[Triple,L.same] at l
  rcases l with f|f|f
  ·exact f
  all_goals
   rw[f] at r
   rcases r with e|e|e <;> have:= L.inj _ _ (by omega) (by omega) e <;> omega
 exact fun x y l r k s => (hit x l r).trans (hit y k s).symm
lemma Meet.link (h:Meet L R) (sur:Function.Surjective π) (w:Count L.twist d)
  (v:Count R.twist e):Linked (fan h.size w) (Choice6.right v n) L R:= by
 intro g l r
 have hn:= h.size
 unfold short at hn
 have a:= r (n-2) (.inr (.inl (by omega)))
 have b:= r (n-1) (.inr (.inr (by omega)))
 rw[show n-2+1=n-1 by omega,h.first,h.second] at a
 rw[show n-1+1=n by omega,h.second,h.third] at b
 have x:= l (n-2) (.inr (.inl (by omega)))
 have y:= l (n-1) (.inr (.inr (by omega)))
 rw[show n-2+1=n-1 by omega] at x
 rw[show n-1+1=n by omega,L.same] at y
 have c:= l 2 (.inl (by simp [fan,arms];split <;> simp))
 have all (o:Q):g o=g (L.col 0):= by
  obtain ⟨u,rfl⟩:= sur o
  obtain ⟨i,hi,j,rfl⟩:= L.onto u
  rw[L.proj]
  rcases hn with hn|hn
  ·subst n
   interval_cases i <;> grind
  have f:= l 3 (.inl (by simp [fan,arms,hn]))
  have t:= l 5 (.inl (by simp [fan,arms,hn]))
  subst n
  interval_cases i <;> grind
 intro u v;rw[all u,all v]
def LeftEdge (n:ℕ) (j:Fin m):= (Even j.val∧j.val+2< m)∨(n=8∧j= -1)
lemma short_hit (s:short n) (w:Count L.twist d) {x:A} {k:ℕ}
  (hit:(fan s w).hit L x) (ex:π x=L.col k) (hk:k=n-2∨k=1∨k=n/2) :
  (k=n-2∧∃ j, LeftEdge n j∧x=L.pos k j) ∨
  (k=n/2∧x=L.pos k (low n m)):= by
 obtain ⟨i,j,mi,e⟩:= hit
 have hn:= s
 unfold short at hn
 have lt:= Cuts.lt mi
 have p:i=k∨i+1=k:= by
  rcases e with rfl|rfl
  ·rw[L.proj] at ex;exact .inl (L.inj i k lt (by omega) ex)
  rw[L.proj] at ex
  by_cases a:i+1=n
  ·rw[a,L.same] at ex
   have:= L.inj _ _ (by omega) (by omega) ex;omega
  exact .inr (L.inj _ _ (by omega) (by omega) ex)
 have hp:x=L.pos k j:= by
  rcases e with rfl|rfl
  ·rw[L.proj] at ex;rw[L.inj _ _ lt (by omega) ex]
  rw[L.proj] at ex;rw[L.inj _ _ (by omega) (by omega) ex]
 have res:(k=n-2∧LeftEdge n j)∨(k=n/2∧j=low n m):= by
  rcases mi with ⟨l,hl,eq,rfl⟩|⟨b,c,f⟩|b
  ·change l< (arms n).length at hl
   rcases hn with hn|hn
   ·have eq0:l=0:= by simp [arms,hn] at hl;omega
    subst l
    have hi:i=2:= by simpa [fan,arms,hn] using eq.symm
    exact .inr ⟨by omega,by simp [fan,arms,hn,Cuts.level,low]⟩
   have le:l=0∨l=1∨l=2:= by simp [arms,hn] at hl;omega
   rcases le with rfl|rfl|rfl
   ·have hi:i=2:= by simpa [fan,arms,hn] using eq.symm
    omega
   ·have hi:i=3:= by simpa [fan,arms,hn] using eq.symm
    exact .inr ⟨by omega,by norm_num [fan,arms,hn,Cuts.level,low]⟩
   have hi:i=5:= by simpa [fan,arms,hn] using eq.symm
   exact .inl ⟨by omega,.inr ⟨hn,by norm_num [fan,arms,hn,Cuts.level]⟩⟩
  ·have:= w.width
   have od:= Nat.odd_iff.mp w.odd
   change j.val+1<d at c
   have:= Nat.even_iff.mp f
   exact .inl ⟨by omega,.inl ⟨f,by omega⟩⟩
  omega
 rcases res with ⟨u,v⟩|⟨u,v⟩
 ·exact .inl ⟨u,j,v,hp⟩
 exact .inr ⟨u,by rwa [←v]⟩
lemma avoid (s:short n) (hm:3≤ m) {j i:Fin m}
  (hj:LeftEdge n j) (hi:i.val+2< m) (ei:Even i.val):j≠bend n m+i:= by
 intro e
 rw[Nat.even_iff] at ei
 rcases s with h|h
 ·rw[bend,ite_eq_left h,add_comm,←sub_eq_add_neg] at e
  rcases hj with ⟨ej,hj⟩|hj
  ·rw[Nat.even_iff] at ej
   by_cases z:i=0
   ·rw[z,zero_sub] at e
    rw[e,minus_one_val hm] at hj
    omega
   have nz:i.val≠0:= fun h => z (Fin.ext h)
   rw[e,Fin.val_sub_one_of_ne_zero z] at ej
   omega
  omega
 rw[bend,ite_eq_right (by omega),add_comm] at e
 rcases hj with ⟨ej,hj⟩|⟨_,hj⟩
 ·rw[e,val_next (by omega),Nat.even_iff] at ej;omega
 have w:= congrArg Fin.val e
 rw[hj,minus_one_val hm,val_next (by omega)] at w
 omega
lemma obstruction (h:Meet L R)
  (al:∀ j, R.pos (n-2) j=L.pos (n-2) j)
  (w:Count L.twist d) (v:Count R.twist e)
  (bad:¬Apart (fan h.size w) (Choice6.right v n) L (R.slide (bend n m))) :
  ∃ j:Fin m, j.val+1< e∧Odd j.val ∧
   L.pos (n/2) (low n m)=R.pos n (bend n m+j):= by
 unfold Apart at bad
 push Not at bad
 obtain ⟨x,hl,hr⟩:= bad
 have hn:= h.size
 unfold short at hn
 rcases right_hit _ hr with ⟨j,rfl,b,c⟩|r|⟨j,rfl,b,c⟩
 ·have ex:= short_hit h.size w hl (((R.slide (bend n m)).proj _ _).trans h.first) (.inl rfl)
  rcases ex with ⟨_,i,k,eq⟩|t
  ·change R.pos (n-2) (bend n m+j)=L.pos (n-2) i at eq
   rw[al] at eq
   exact (avoid h.size L.width k b c (L.rows _ eq.symm)).elim
  omega
 ·have ex:= short_hit h.size w hl (r.trans h.second) (.inr (.inl rfl))
  omega
 have ex:= short_hit h.size w hl (((R.slide (bend n m)).proj _ _).trans h.third) (.inr (.inr rfl))
 exact ⟨j,b,c,(ex.resolve_left (by omega)).2.symm⟩
lemma zm_neg {T:Type} [AddCommGroup T] (x:T):zmultiples (-x)=zmultiples x:= by
 apply le_antisymm
 ·exact zmultiples_le.mpr (neg_mem (mem_zmultiples _))
 apply zmultiples_le.mpr
 simp
def Board.mirror (L:Board a π B n m):Board (-a) π B n m where
 pos i j:= L.pos i (-j)
 col:= L.col
 twist:= -L.twist
 three:= L.three
 width:= L.width
 onto x:= by
  obtain ⟨i,hi,j,rfl⟩:= L.onto x
  exact ⟨i,hi,-j,by simp⟩
 proj i j:= L.proj _ _
 inj:= L.inj
 same:= L.same
 rows i _ _ h:= neg_inj.mp (L.rows _ h)
 along i j:= L.along _ _
 up i j:= by rw[←sub_eq_add_neg,L.prev];congr 1;abel
 seam j:= by rw[L.seam];congr 1;abel
 fibers x y:= by rw[zm_neg];exact L.fibers _ _
lemma Frame.mirror (w:Frame a B C G):Frame (-a) B C G:= by
 refine ⟨w.sep,fun x y => ?_⟩
 rw[w.adj,←sub_eq_add_neg,←sub_eq_add_neg,eq_sub_iff_add_eq,eq_sub_iff_add_eq]
 grind
lemma Count.rev {u:Fin m} (w:Count u d):Count (-u) d :=
 ⟨w.three,w.width,w.odd,fun j => by rw[zm_neg]; exact w.rule _⟩
lemma Meet.mirror (h:Meet L R):Meet L.mirror R.mirror :=
 ⟨h.size,h.first,h.second,h.third⟩
variable [Fintype A] [Fintype Q]
lemma solved (h:Meet L R) (sur:Function.Surjective π)
  (w:Count L.twist d) (v:Count R.twist e) (hn:n=Fintype.card Q)
  (fr:Frame a B C G)
  (clear:Apart (fan h.size w) (Choice6.right v n) L (R.slide (bend n m))) :
  PermDecomp G 3:= by
 have s:= h.size
 have fit:Fits (fan h.size w) L:= by
  refine ⟨w.rule,?_⟩
  rintro _ _ ⟨k,hk,eq,_⟩ rfl
  have mem:0∈arms n:= eq ▸ List.getElem_mem hk
  simp [arms] at mem;split at mem <;> simp at mem
 apply solve_tree treeGoal fr (fan h.size w) (Choice6.right v n) L (R.slide (bend n m)) hn _
  fit (Choice6.fits_right (R:=R.slide (bend n m)) v) (h.slide _).sparse ((h.slide _).link sur w v) clear
 rcases s with k|k <;> simp [fan,arms,Choice6.right,k]
lemma shared (h:Meet L R) (sur:Function.Surjective π)
  (al:∀ j, R.pos (n-2) j=L.pos (n-2) j)
  (w:Count L.twist d) (v:Count R.twist e) (hn:n=Fintype.card Q)
  (fr:Frame a B C G):PermDecomp G 3:= by
 by_contra bad
 obtain ⟨i,hi,oi,eqi⟩:= obstruction h al w v (fun t => bad (solved h sur w v hn fr t))
 have own:Count L.mirror.twist d:= w.rev
 have oth:Count R.mirror.twist e:= v.rev
 obtain ⟨j,hj,oj,eqj⟩:= obstruction h.mirror (fun k => al (-k)) own oth
  (fun t => bad (solved h.mirror sur own oth hn fr.mirror t))
 change L.pos (n/2) (-(low n m))=R.pos n (-(bend n m+j)) at eqj
 have k:= h.size
 have ew:= v.width
 have e3:= v.three
 have eo:= Nat.odd_iff.mp v.odd
 have spare : e=m ∨ 2*e ≤ m:= by
  rcases ew.eq_or_lt with u|u
  ·exact .inl u
  let j : Fin m:= ⟨e,u⟩
  have x:= (v.rule j).mpr (dvd_refl e)
  have dv:= (v.rule (-j)).mp ((zmultiples _).neg_mem x)
  have jv : j.val=e:= rfl
  rw[Fin.val_neg',jv,Nat.mod_eq_of_lt (by omega)] at dv
  have := Nat.le_of_dvd (by omega) dv
  omega
 rw[Nat.odd_iff] at oi oj
 rcases k with hn|hn
 ·have u:= congrArg (fun x:A => x+a) eqi
  have v:= congrArg (fun x:A => x-a) eqj
  simp only [L.up,R.up,L.prev,R.prev,low,bend,hn,ite_true,neg_add_cancel,
   neg_neg,sub_self,show (-1:Fin m)+i+1=i by abel,
   show -((-1:Fin m)+j)-1= -j by abel] at u v
  have a:= congrArg Fin.val (R.rows _ (u.symm.trans v))
  rw[Fin.val_neg',Nat.mod_eq_of_lt (by omega)] at a
  omega
 simp only [low,bend,hn,show (8=6)=False by decide,ite_false,neg_zero] at eqi eqj
 have a:= congrArg Fin.val (R.rows _ (eqi.symm.trans eqj))
 rw[add_comm 1 i,add_comm 1 j,Fin.val_neg',val_next (hi.trans_le ew),val_next (hj.trans_le ew),Nat.mod_eq_of_lt (by omega)] at a
 omega
lemma aimed (s:short n) (hn:n=Fintype.card Q)
  (w:Frame a B C G) (b:Ready f n B p) (c:Ready f n C q)
  (o:Q) (u:q o=(p^3) o) (v:q (q o)=(p^(n/2+2)) o):PermDecomp G 3:= by
 have s3:3≤ n:= by unfold short at s;omega
 obtain ⟨L,lw,le⟩:= b.board hn s3 (p (p o))
 obtain ⟨R,rw,r1,r2,r3⟩:= c.board_at hn s3 o
 have rt:(p^n) o=o:= by
  rw[hn,←Finset.card_univ,(circ b.lift.cyc).pow_card_apply (Finset.mem_univ _)]
 have l (i):L.col i=(p^(i+2)) o:= by
  rw[le,←Perm.mul_apply,←pow_succ,←Perm.mul_apply,←pow_succ]
 have mt:Meet L R:= by
  refine ⟨s,?_,?_,?_⟩
  ·rw[r1,l,Nat.sub_add_cancel (by omega),rt]
  ·rw[r2,u,l]
  rw[r3,v,l]
 obtain ⟨t,eq⟩:= L.align R mt.first.symm f.size
 exact shared (mt.slide t) f.onto eq (lw.symm ▸ b.cnt)
  (show Count R.twist c.d from rw.symm ▸ c.cnt) hn w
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
abbrev forward (n i j:ℕ):= i=3∧i+j=n/2+2
abbrev backward (n i j:ℕ):= i+3=n∧i+j+(n/2+2)=2*n
abbrev meet3 (n i k:ℕ) :=
 Nat.mod k n=Nat.mod i n∨Nat.mod (k+1) n=Nat.mod i n∨Nat.mod (k+2) n=Nat.mod i n
abbrev all3 (n i j:ℕ) :=
 ∀ k:Fin 8, k.val<n→ meet3 n 0 k.val∨meet3 n i k.val∨meet3 n (i+j) k.val
abbrev residual (n i j:ℕ) :=
 (n=6∧(i=2∧(j=2∨j=3)∨i=4∧(j=4∨j=3))) ∨
 (n=8∧(i=2∧j=3∨i=3∧j=2∨i=5∧j=6∨i=6∧j=5))
abbrev check2 (n:ℕ) :=
 ∀ i j:Fin 8, 2≤ i.val→ i.val+2≤ n→ 2≤ j.val→ j.val+2≤ n→ i.val+j.val≠n →
  ¬ forward n i.val j.val→ ¬ backward n i.val j.val→ all3 n i.val j.val →
   residual n i.val j.val
lemma residue (s:short n):check2 n:= by
 rcases s with rfl|rfl <;> decide +kernel
lemma no_four {i j k l:ℕ} (s:short n)
  (a:residual n i j) (b:residual n j k) (c:residual n k l)
  (x:i+j+k≠n∧i+j+k≠2*n) (y:j+k+l≠n∧j+k+l≠2*n):False:= by
 rcases s with rfl|rfl <;> simp [residual] at a b c <;> omega
open GridAux.Place Finset
lemma pow_ret (h:p.IsCycleOn Set.univ) (hn:n=Fintype.card Q):p^n=1:= by
 ext x
 rw[hn,←Finset.card_univ,(circ h).pow_card_apply (Finset.mem_univ _)]
 rfl
lemma pow_index (h:p.IsCycleOn Set.univ) (hn:n=Fintype.card Q)
  (x:Q) (i j:ℕ) (e:(p^i) x=(p^j) x):Nat.mod i n=Nat.mod j n:= by
 have hn0:0<n:= by rw[hn];exact Fintype.card_pos_iff.mpr ⟨x⟩
 have red (t:ℕ):p^(Nat.mod t n)=p^t:= by
  conv => rhs;arg 2;rw[←Nat.mod_add_div t n]
  rw[pow_add,pow_mul,pow_ret h hn,one_pow,mul_one];rfl
 have hc:n=(univ:Finset Q).card:= hn.trans Finset.card_univ.symm
 apply (circ h).injOn_pow_apply (mem_univ x)
 ·change Nat.mod i n< (univ:Finset Q).card
  rw[←hc]
  exact Nat.mod_lt _ hn0
 ·change Nat.mod j n< (univ:Finset Q).card
  rw[←hc]
  exact Nat.mod_lt _ hn0
 change (p^Nat.mod i n) x=(p^Nat.mod j n) x
 rw[red,red,e]
lemma range_step (hp:p.IsCycleOn Set.univ) (hq:q.IsCycleOn Set.univ)
  (hn:n=Fintype.card Q) (hs:6≤ n) (adj:∀ x, q x≠p x∧q x≠p⁻¹ x)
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
lemma positions [DecidableEq Q] (hp:p.IsCycleOn Set.univ) (hq:q.IsCycleOn Set.univ)
  (hn:n=Fintype.card Q) (s:short n) (adj:∀ x, q x≠p x∧q x≠p⁻¹ x) :
  (∃ x r, r∉win p x ∪ win p (q x) ∪ win p (q (q x))) ∨
  (∃ x, q x=(p^3) x∧q (q x)=(p^(n/2+2)) x) ∨
  (∃ x, q x=(p⁻¹^3) x∧q (q x)=(p⁻¹^(n/2+2)) x):= by
 by_contra! wrong
 obtain ⟨all,fp,bp⟩:= wrong
 have hs:6≤ n:= by unfold short at s;omega
 have hn8:n≤ 8:= by unfold short at s;omega
 choose d lo hi e using range_step hp hq hn hs adj
 have ret:= pow_ret hp hn
 have back (x:Q) (i k:ℕ) (eq:i+k=n∨i+k=2*n) :
   (p^i) x=(p⁻¹^k) x:= by
  have ok:p^k*p^i=1:= by
   rw[←pow_add,add_comm]
   rcases eq with eq|eq
   ·rw[eq,ret]
   rw[eq,two_mul,pow_add,ret,one_mul]
  apply (p^k).injective
  rw[←Perm.mul_apply,ok,inv_pow,←Perm.mul_apply,mul_inv_cancel]
 have eq (x:Q):q (q x)=(p^(d x+d (q x))) x:= by
  rw[add_comm,pow_add,Perm.mul_apply,←e,←e]
 have step (x:Q):residual n (d x) (d (q x)):= by
  apply residue s ⟨d x,by have:= hi x;omega⟩ ⟨d (q x),by have:= hi (q x);omega⟩
   (lo x) (hi x) (lo _) (hi _)
  ·intro z
   apply (lengths hq (by omega) x).2.1
   rw[eq,show d x+d (q x)=n from z,ret]
   rfl
  ·rintro ⟨i,j⟩
   apply fp x ((e x).trans (congrArg (fun k:ℕ => (p^k) x) i))
   exact (eq x).trans (congrArg (fun k:ℕ => (p^k) x) j)
  ·rintro ⟨i,j⟩
   exact bp x ((e x).trans (back x _ _ (.inl i))) ((eq x).trans (back x _ _ (.inr j)))
  intro k _
  have t:= all x ((p^k.val) x)
  simp only [Finset.mem_union,win_mem] at t
  have part (j:ℕ) (y:Q) (r:y=(p^j) x)
    (u:(p^k.val) x=y∨p ((p^k.val) x)=y∨p (p ((p^k.val) x))=y) :
    meet3 n j k.val:= by
   rcases u with u|u|u
   ·exact .inl (pow_index hp hn x _ _ (u.trans r))
   ·exact .inr (.inl (pow_index hp hn x _ _ (by rw[pow_succ',Perm.mul_apply,u,r])))
   exact .inr (.inr (pow_index hp hn x _ _ (by rw[pow_succ',pow_succ',Perm.mul_apply,Perm.mul_apply,u,r])))
  rcases t with (t|t)|t
  ·exact .inl (part 0 _ (by simp) t)
  ·exact .inr (.inl (part _ _ (e x) t))
  exact .inr (.inr (part _ _ (eq x) t))
 have nr (x:Q) :
   d x+d (q x)+d (q (q x))≠n∧d x+d (q x)+d (q (q x))≠2*n:= by
  have e3:q (q (q x))=(p^(d x+d (q x)+d (q (q x)))) x:= by
   rw[add_comm _ (d (q (q x))),pow_add,Perm.mul_apply,←eq,←e]
  constructor <;> intro t <;> apply (lengths hq (by omega) x).2.2.1
  ·rw[e3,t,ret];rfl
  rw[e3,t,two_mul,pow_add,ret,one_mul];rfl
 obtain ⟨x⟩:= Fintype.card_pos_iff.mp (show 0<Fintype.card Q by omega)
 exact no_four s (step x) (step (q x)) (step (q (q x))) (nr x) (nr (q x))
theorem short_pair (w:Frame a B C G) (b:Ready f n B p) (c:Ready f n C q)
  (s:short n) (hn:n=Fintype.card Q)
  (adj:∀ x, q x≠p x∧q x≠p⁻¹ x):PermDecomp G 3:= by
 classical
 rcases positions b.lift.cyc c.lift.cyc hn s adj with good|⟨x,k,t⟩|⟨x,k,t⟩
 ·exact ready_pair hn (by unfold short at s;omega) good w b c
 ·exact aimed s hn w b c x k t
 exact aimed s hn w.rev b.reverse c x k t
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
theorem oddTurns (hn:6≤ Fintype.card Q)
  (sq:Fintype.card Q≠7 ∨ p=q ∨ p=q⁻¹)
  (pos:p=q∨p=q⁻¹∨(∀ x, q x≠p x∧q x≠p⁻¹ x))
  (w:Frame a B C G) (f:Fibers a π m) (b:Cover a π B p) (c:Cover a π C q)
  (hm:Odd m ∨ ∀ u, ((B^Fintype.card Q) 0=0+rung f.size u ∨
    (C^Fintype.card Q) 0=0+rung f.size u) → Odd (count u)) :
  PermDecomp G 3:= by
 have ha:3≤ addOrderOf a:= f.size ▸ f.width
 by_cases hB:B.IsCycleOn Set.univ
 ·exact w.one c b (by omega) ha f.eq hB
 by_cases hC:C.IsCycleOn Set.univ
 ·exact w.swap.one b c (by omega) ha f.eq hC
 have prep {P:Perm A} {r:Perm Q} (d:Cover a π P r) (hd:¬ P.IsCycleOn Set.univ) (pe:P=B∨P=C) :
   Nonempty (Ready f (Fintype.card Q) P r):= by
  refine (d.prepare f rfl (by omega) hd).resolve_right ?_
  rintro ⟨u,eq,hu⟩
  apply Nat.not_even_iff_odd.mpr _ hu
  rcases hm with o|o
  ·exact Odd.of_dvd_nat o (count_law f.width u).2
  apply o u
  rcases pe with rfl|rfl
  ·exact .inl (eq 0)
  exact .inr (eq 0)
 classical
 obtain ⟨r⟩:= prep b hB (.inl rfl)
 obtain ⟨t⟩:= prep c hC (.inr rfl)
 by_cases ok:GridAux.Place.Size (Fintype.card Q) p q
 ·exact ready_pair rfl hn (GridAux.Place.small b.cyc c.cyc ok) w r t
 unfold GridAux.Place.Size at ok
 apply short_pair w r t _ rfl
 ·rcases pos with u|u|u
  ·exact (ok (.inr ⟨hn,.inl u⟩)).elim
  ·exact (ok (.inr ⟨hn,.inr u⟩)).elim
  exact u
 unfold short
 have ne : Fintype.card Q≠7:= sq.resolve_right (fun k => ok (.inr ⟨hn,k⟩))
 omega
end LiftSix

namespace LiftSix
open Equiv AddSubgroup HamDecomp SimpleGraph

theorem oddLift {A Q : Type} [AddCommGroup A] [Fintype A] [DecidableEq A] [Fintype Q]
    {π : A → Q} {a : A} {B C : Perm A} {p q : Perm Q} {G : SimpleGraph A}
    (hm : Odd (addOrderOf a)) (hw : 3 ≤ addOrderOf a)
    (hn : 6 ≤ Fintype.card Q) (he : Even (Fintype.card Q))
    (sur : Function.Surjective π)
    (ker : ∀ x y, π x=π y ↔ y-x ∈ zmultiples a)
    (b : Cover a π B p) (c : Cover a π C q)
    (pos : p=q ∨ p=q⁻¹ ∨ (∀ x, q x≠p x ∧ q x≠p⁻¹ x))
    (fr : Frame a B C G) : HasHamiltonDecomp G 3 := by
  have := Fintype.card_le_of_surjective π sur
  let _ : NeZero (addOrderOf a) := ⟨(addOrderOf_pos a).ne'⟩
  exact (perm_iff _ _ (by omega)).mpr (oddTurns hn (.inl (by rw[Nat.even_iff] at he;omega)) pos fr ⟨hw,rfl,sur,ker⟩ b c (.inl hm))
end LiftSix
end ShortCase
