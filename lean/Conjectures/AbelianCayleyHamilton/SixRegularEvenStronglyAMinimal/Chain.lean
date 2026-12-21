import Mathlib
import Conjectures.AbelianCayleyHamilton.FourRegularComplete
namespace ChainCase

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
abbrev SixResult (a b c : A) : Prop :=
  PermDecomp (addCayley ({a,-a,b,-b,c,-c} : Set A)) 3
omit [Fintype A] in
lemma gen_span (ht : zmultiples a ⊔ zmultiples b = ⊤) : HamTorus.Spans a b := by
  intro x
  have m : x ∈ zmultiples a ⊔ zmultiples b := by rw [ht]; trivial
  obtain ⟨y,hy,z,hz,rfl⟩ := AddSubgroup.mem_sup.mp m
  obtain ⟨i,rfl⟩ := mem_zmultiples_iff.mp hy
  obtain ⟨j,rfl⟩ := mem_zmultiples_iff.mp hz
  exact ⟨i,j,rfl⟩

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

variable [DecidableEq A] {S : Finset A} {x : A}


def rest (S : Finset A) (a : A) := S \ {a,-a}

omit [Fintype A] in
@[simp] lemma mem_rest : x ∈ rest S a ↔ x ∈ S ∧ x ≠ a ∧ x ≠ -a := by
  simp [rest]

omit [Fintype A] in
lemma remove_pair (hn : a ≠ -a)
    (hz : (0:A) ∉ S) (hs : ∀ x ∈ S, -x ∈ S) (ha : a ∈ S) :
    (rest S a).card = S.card - 2 ∧ (0:A) ∉ rest S a ∧
    (∀ x ∈ rest S a, -x ∈ rest S a) ∧
    (S : Set A) = insert a (insert (-a) (rest S a : Set A)) := by
  have sub : ({a,-a} : Finset A) ⊆ S := by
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
lemma select (ha : a ∈ S)
    (hz : (0:A) ∉ S) (hs : ∀ x ∈ S, -x ∈ S) (hc : S.card = 6)
    (ht : AddSubgroup.closure (S : Set A) = ⊤) (hn : ∀ x ∈ S, x+x ≠ 0)
    (hi : ∀ x ∈ S, x ≠ a → x ≠ -a → x+x ∉ zmultiples a) :
    ∃ b c : A, Gen a b c ∧ b+b ∉ zmultiples a ∧ c+c ∉ zmultiples a ∧
      (S : Set A) = {a,-a,b,-b,c,-c} := by
  have ns (x) (hx : x ∈ S) : x ≠ -x := mt eq_neg_iff_add_eq_zero.mp (hn x hx)
  obtain ⟨hca,hza,hsa,ea⟩ := remove_pair (ns a ha) hz hs ha
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (rest S a).card by omega)
  obtain ⟨hcb,hzb,hsb,eb⟩ := remove_pair (ns b (mem_rest.mp hb).1) hza hsa hb
  obtain ⟨c,hc'⟩ := card_pos.mp (show 0 < (rest (rest S a) b).card by omega)
  obtain ⟨hcc,_,_,ec⟩ := remove_pair (ns c (mem_rest.mp (mem_rest.mp hc').1).1) hzb hsb hc'
  have he : rest (rest (rest S a) b) c = ∅ := card_eq_zero.mp (by omega)
  have eq : (S : Set A) = {a,-a,b,-b,c,-c} := by
    rw [ea,eb,ec,he,coe_empty]
    ext x
    simp
  obtain ⟨bm,ba⟩ := mem_rest.mp hb
  obtain ⟨cm',cb⟩ := mem_rest.mp hc'
  obtain ⟨cm,ca⟩ := mem_rest.mp cm'
  have nz (x) (m : x ∈ S) : x ≠ 0 := fun e => hz (e ▸ m)
  refine ⟨b,c,⟨nz a ha,nz b bm,nz c cm,
    Separated.flip cb,?_⟩,hi b bm ba.1 ba.2,hi c cm ca.1 ca.2,eq⟩
  apply eq_top_iff.mpr
  rw [← ht,eq]
  apply (AddSubgroup.closure_le _).mpr
  intro x hx
  have am : a ∈ zmultiples a ⊔ (zmultiples b ⊔ zmultiples c) := mem_sup_left (mem_zmultiples _)
  have bm' : b ∈ zmultiples a ⊔ (zmultiples b ⊔ zmultiples c) :=
    mem_sup_right (mem_sup_left (mem_zmultiples _))
  have cm'' : c ∈ zmultiples a ⊔ (zmultiples b ⊔ zmultiples c) :=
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

def LiftGoal (a b c : A) (Q : Type) [Fintype Q] : Prop :=
  ∀ (π : A → Q) (B C : Perm A) (p q : Perm Q) (G : SimpleGraph A),
    G = addCayley ({a,-a,b,-b,c,-c} : Set A) →
    Function.Surjective π → (∀ x y, π x = π y ↔ y-x ∈ zmultiples a) →
    Cover a π B p → Cover a π C q →
    (p=q ∨ p=q⁻¹) → B=Equiv.addRight b → C=Equiv.addRight c →
    (∀ x, B x ≠ C x ∧ B x ≠ C⁻¹ x) →
    (∀ x y, G.Adj x y ↔ y=x+a ∨ x=y+a ∨ y=B x ∨ x=B y ∨ y=C x ∨ x=C y) →
    HamDecomp.PermDecomp G 3

end LiftSix
namespace LiftSix
open AddSubgroup HamDecomp SimpleGraph Equiv Finset
variable {A Q : Type} [AddCommGroup A] [AddCommGroup Q] {a b c : A}
  {π : A →+ Q}

lemma kernel_eq (hk : π.ker = zmultiples a) (x y : A) :
    π x = π y ↔ y-x ∈ zmultiples a := by
  rw [← hk,AddMonoidHom.mem_ker,map_sub,sub_eq_zero,eq_comm]

lemma proj_gen (hs : Function.Surjective π) (hk : π.ker = zmultiples a)
    (ht : zmultiples a ⊔ (zmultiples b ⊔ zmultiples c) = ⊤) :
    zmultiples (π b) ⊔ zmultiples (π c) = ⊤ := by
  have ha : π a = 0 := AddMonoidHom.mem_ker.mp (by rw [hk]; exact mem_zmultiples _)
  have e := congrArg (AddSubgroup.map π) ht
  rw [AddSubgroup.map_sup,AddSubgroup.map_sup,π.map_zmultiples,π.map_zmultiples,
    π.map_zmultiples,zmultiples_eq_bot.mpr ha,bot_sup_eq,AddSubgroup.map_top,
    AddMonoidHom.range_eq_top.mpr hs] at e
  exact e

lemma proj_parallel (ht : zmultiples (π b) ⊔ zmultiples (π c) = ⊤)
    (hp : ¬ Separated (π b) (π c)) :
    zmultiples (π b) = ⊤ ∧ zmultiples (π c) = ⊤ := by
  have he : zmultiples (π b) = zmultiples (π c) := by
    by_cases eq : π b = π c
    · rw [eq]
    have en : π b = -π c := by_contra fun h => hp ⟨eq,h⟩
    rw [en]
    apply le_antisymm
    · exact zmultiples_le.mpr (neg_mem (mem_zmultiples _))
    · exact zmultiples_le.mpr (by simp)
  rw [he,sup_idem] at ht
  exact ⟨he.trans ht,ht⟩

lemma four_adj_diff (hb : b ≠ 0) (hc : c ≠ 0) (x y : A) :
    (addCayley ({b,-b,c,-c} : Set A)).Adj x y ↔ y-x ∈ ({b,-b,c,-c} : Set A) := by
  rw [pair_adj hb hc]
  have pos (u : A) : y-x=u ↔ y=x+u := by rw [sub_eq_neg_add,shift_eq]
  have neg (u : A) : y-x= -u ↔ x=y+u := by
    rw [← neg_inj,neg_sub,neg_neg,sub_eq_neg_add,shift_eq]
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  rw [neg b,neg c,pos b,pos c]

variable [Fintype A] [Fintype Q]

omit [Fintype A] in
lemma Gen.large_parallel (h : Gen a b c) (large : LiftGoal a b c Q)
    (hs : Function.Surjective π) (hk : π.ker = zmultiples a)
    (hb : zmultiples (π b) = ⊤) (hc : zmultiples (π c) = ⊤) (hp : ¬Separated (π b) (π c)) : SixResult a b c := by
  refine large π (Equiv.addRight b) (Equiv.addRight c)
    (Equiv.addRight (π b)) (Equiv.addRight (π c)) _ rfl hs
    (kernel_eq hk) ⟨right_cycle hb,fun x => map_add π x b,fun x => add_right_comm x a b⟩
    ⟨right_cycle hc,fun x => map_add π x c,fun x => add_right_comm x a c⟩ ?_ rfl rfl ?_ ?_
  · by_cases e : π b=π c
    · exact .inl (by rw [e])
    have t : π b= -π c := by_contra fun v => hp ⟨e,v⟩
    exact .inr (by ext; simp [t])
  · intro x
    refine ⟨(avoid_shift h.bc x).1,?_⟩
    intro e
    have h' : x+b+c = x := by
      change Equiv.addRight c (Equiv.addRight b x) = x
      rw [e]
      simp
    exact (avoid_shift h.bc x).2 h'.symm
  · intro x y
    rw [insert_adj h.a0,pair_adj h.b0 h.c0]
    rfl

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

lemma Paint.perm [Fintype V] {n : ℕ} (F : Paint G C) (e : Fin n ≃ C)
    (pc : ∀ i, (F.factor i).Connected) : PermDecomp G n := by
  refine factorDecomp (fun i => F.factor (e i)) (fun i => pc _) (fun i => F.two _) ?_ ?_
  · intro x y
    exact ⟨fun h => ⟨e.symm (F.color x y),h,(e.apply_symm_apply _).symm⟩,fun ⟨_,h,_⟩ => h⟩
  · intro i j ij x y ai aj
    exact ij (e.injective (ai.2.symm.trans aj.2))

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


end LiftSix
end
section
namespace LiftSix
open Equiv
open scoped Fin.CommRing
variable {m n : ℕ} [NeZero m] {A Q : Type} [AddCommGroup A] {a : A} {π : A → Q} {B C : Perm A}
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

variable [Fintype Q] [Fintype A]

omit [NeZero m] [Fintype A] [Fintype Q] in
lemma even_fin_add {u v : Fin m} (h : Even m) : Even (u+v).val ↔ (Even u.val ↔ Even v.val) := by
  rw [Fin.val_add]
  have e := Nat.mod_add_div (u.val+v.val) m
  have he : Even (m*((u.val+v.val)/m)) := h.mul_right _
  rw [Nat.even_iff] at h he ⊢
  rw [Nat.even_iff,Nat.even_iff]
  omega


omit [Fintype A] in
lemma Cover.evenStripe (fib : Fibers a π m) (b : Cover a π B p)
    (hn : n=Fintype.card Q) (hn5 : 4 ≤ n) (hm : Even m) (u : Fin m)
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

omit [Fintype A] [Fintype Q] in
lemma Stripe.adjust (h : Stripe a C r) (o : A) : ∃ w, Stripe a C w ∧ w o := by
  by_cases b : r o
  · exact ⟨r,h,b⟩
  exact ⟨fun x => ¬r x,⟨fun x => not_congr (h.flip x),fun x => not_congr (h.flat x)⟩,b⟩


open AddSubgroup

def LowLaw {m : ℕ} [NeZero m] (u : Fin m) (d : ℕ) : Prop :=
  ∀ j : Fin m, j ∈ zmultiples u ↔ d ∣ j.val

lemma order_one {_m : ℕ} [NeZero _m] (_hm : 3 ≤ _m) (i : Fin _m) : i.val • (1:Fin _m) = i := by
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


end
end LiftSix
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

lemma spread (hd : 1 ≤ d)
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


namespace LiftSix
open Equiv HamDecomp SimpleGraph Finset GridAux AddSubgroup
open scoped Fin.CommRing
variable {m n : ℕ} [NeZero m] {u : Fin m} {X A B : Vec m}

lemma orbit_nat {i j : Fin m} (h : j-i ∈ zmultiples u) : ∃ k : ℕ, i + k • u=j := by
  obtain ⟨z,hz⟩ := mem_zmultiples_iff.mp h
  refine ⟨(z:Fin m).val,?_⟩
  rw [nsmul_eq_mul,Fin.cast_val_eq_self,←zsmul_eq_mul,hz,add_sub_cancel]

lemma hop {i j : Fin m} (ne : i ≠ j) (h : j-i ∈ zmultiples u)
    (step : ∀ r : Fin m, r-i ∈ zmultiples u → r ≠ i → r ≠ j → X r=X (r+u)) :
    X (i+u)=X j := by
  classical
  have ex := orbit_nat h
  let k := Nat.find ex
  have hk : i+k • u=j := Nat.find_spec ex
  have low (l : ℕ) (hl : l < k) : i+l • u≠j := Nat.find_min ex hl
  have pk : 0 < k := by
    by_contra! e
    rw [show k=0 by omega,zero_smul,add_zero] at hk
    exact ne hk
  have walk (l : ℕ) (lo : 0 < l) (hi : l ≤ k) : X (i+u) = X (i+l • u) := by
    induction l,lo using Nat.le_induction with
    | base => simp
    | succ l hl ih =>
      have ni : i+l • u ≠ i := by
        intro e
        apply low (k-l) (by omega)
        rw [←hk]
        conv => rhs; rw [show k=l+(k-l) by omega,add_smul,←add_assoc,e]
      rw [succ_nsmul,←add_assoc]
      apply (ih (by omega)).trans
      exact step _ (by rw [add_sub_cancel_left];exact (zmultiples _).nsmul_mem (mem_zmultiples _) l)
        ni (low l hi)
  rw [walk k pk le_rfl,hk]

def cap1 (_two flip : Bool) : Fin m := if flip then 1 else 1+1
def cap2 (two flip : Bool) : Fin m := if flip then (if two then 0 else 1+1) else 1

set_option maxHeartbeats 2000000 in
lemma end_caps (hm : 4 ≤ m) {two flip : Bool}
    (law : if two then LowLaw u 2 else LowLaw u 4)
    (c : Cap 0 X A) (d : Cap (cap1 two flip) A B)
    (e : Cap (cap2 two flip) B (fun j => X (j+u))) :
    Uniform X (X 0) ∧ Uniform A (X 0) ∧ Uniform B (X 0) := by
  let Y := fun i => X (i+u)
  let z : Fin m := 1+1
  let w := z+1
  have v0 := Fin.val_zero (n:=m)
  have v1 := val_one (m:=m) (by omega)
  have v2 : z.val=2 := val_two (by omega)
  have v3 : w.val=3 := by unfold w;rw [val_next (by omega),v2]
  have a := c.left
  have a' := c.right
  rw [zero_add] at a a'
  have az := c.straight z (by omega) (by rw [zero_add];omega)
  have aw := c.straight w (by omega) (by rw [zero_add];omega)
  have vz : ((1:Fin m)+1+1).val=3 := v3
  have top (i : Fin m) (hi : 4 ≤ i.val) : X i=Y i ∧ X i=A i ∧ A i=B i := by
    have l := c.straight i (by omega) (by rw [zero_add];omega)
    have r : A i=B i := by
      apply d.straight <;> unfold cap1 <;> split <;> omega
    have k : B i=Y i := by
      apply e.straight <;> unfold cap2 <;> split_ifs <;> (try simp only [zero_add]) <;> omega
    exact ⟨l.trans (r.trans k),l,r⟩
  have few (i : Fin m) (hi : i.val < 4) : i=0 ∨ i=1 ∨ i=z ∨ i=w := by omega
  have stop (h : ∀ i, X i=X 0)
      (g : A 0=X 0 ∧ A 1=X 0 ∧ A z=X 0 ∧ A w=X 0)
      (b : B 0=X 0 ∧ B 1=X 0 ∧ B z=X 0 ∧ B w=X 0) :
      Uniform X (X 0) ∧ Uniform A (X 0) ∧ Uniform B (X 0) := by
    refine ⟨h,?_,?_⟩
    · intro i
      by_cases hi : i.val < 4
      · rcases few i hi with rfl|rfl|rfl|rfl <;> tauto
      exact (top i (by omega)).2.1.symm.trans (h i)
    intro i
    by_cases hi : i.val < 4
    · rcases few i hi with rfl|rfl|rfl|rfl <;> tauto
    obtain ⟨_,l,r⟩ := top i (by omega)
    exact (l.trans r).symm.trans (h i)
  cases two
  · simp only [Bool.false_eq_true,ite_false] at law
    have per : Function.Periodic X u := invariant law (fun i hi => (top i hi).1)
    have yx : Y=X := funext per
    change Cap _ B Y at e
    rw [yx] at e
    cases flip
    · change Cap z A B at d
      change Cap 1 B X at e
      have da := d.left
      have db := d.right
      have d0 := d.straight 0 (by omega) (by omega)
      have d1 := d.straight 1 (by omega) (by omega)
      have eb := e.left
      have ex := e.right
      have e0 := e.straight 0 (by omega) (by omega)
      have ew := e.straight w (by omega) (by omega)
      apply stop (spread (by omega) law per ?_) <;> grind
    · change Cap 1 A B at d
      change Cap z B X at e
      have da := d.left
      have db := d.right
      have d0 := d.straight 0 (by omega) (by omega)
      have dw := d.straight w (by omega) (by omega)
      have eb := e.left
      have ex := e.right
      have e0 := e.straight 0 (by omega) (by omega)
      have e1 := e.straight 1 (by omega) (by omega)
      apply stop (spread (by omega) law per ?_) <;> grind
  · simp only [ite_true] at law
    cases flip
    · change Cap z A B at d
      change Cap 1 B Y at e
      have da := d.left
      have db := d.right
      have d0 := d.straight 0 (by omega) (by omega)
      have d1 := d.straight 1 (by omega) (by omega)
      have eb := e.left
      have ey := e.right
      have e0 := e.straight 0 (by omega) (by omega)
      have ew := e.straight w (by omega) (by omega)
      have hit0 : z-0 ∈ zmultiples u := (law _).mpr (by rw [sub_zero,v2])
      have hit1 : w-1 ∈ zmultiples u := (law _).mpr (by simp only [w,add_sub_cancel_right,v2];decide)
      have pair0 (i : Fin m) (hi : i-0 ∈ zmultiples u) (k : i≠0) (l : i≠z) : X i=Y i := by
        rw [sub_zero,law] at hi
        exact (top _ (by omega)).1
      have pair1 (i : Fin m) (hi : i-1 ∈ zmultiples u) (k : i≠1) (l : i≠w) : X i=Y i := by
        refine (top _ ?_).1
        by_cases q : i=0
        · rw [q,zero_sub,law] at hi
          have hne : (-1:Fin m) ∉ zmultiples u := by
            intro hn
            have w : (1:Fin m) ∈ zmultiples u := by simpa using (zmultiples _).neg_mem hn
            rw [law,v1] at w;omega
          exact (hne ((law _).mpr hi)).elim
        rw [law,Fin.val_sub_one_of_ne_zero q] at hi;omega
      have r0 : Y 0=X z := hop (by omega) hit0 pair0
      have r1 : Y 1=X w := hop (by omega) hit1 pair1
      have r2 : Y z=X 0 := by
        apply hop (X:=X) (u:=u) (i:=z) (j:=0) (by omega) (by simpa using (zmultiples u).neg_mem hit0)
        exact fun i m e q => pair0 i (by simpa using (zmultiples u).add_mem m hit0) q e
      have r3 : Y w=X 1 := by
        apply hop (X:=X) (u:=u) (i:=w) (j:=1) (by omega) (by simpa using (zmultiples u).neg_mem hit1)
        exact fun i m e q => pair1 i (by simpa using (zmultiples u).add_mem m hit1) q e
      have per : Function.Periodic X u := by
        apply invariant law
        intro i hi
        by_cases h : i.val < 4
        · change X i=Y i
          rcases few i h with rfl|rfl|rfl|rfl <;> first | omega | grind
        exact (top i (by omega)).1
      apply stop (spread (by omega) law per ?_) <;> grind
    · change Cap 1 A B at d
      change Cap 0 B Y at e
      obtain ⟨joined,ex⟩ := c.slide d e (by omega) (.inl (by simp))
      have per : Function.Periodic X u := invariant law (fun i hi =>
        joined.straight i (by omega) (by rw [zero_add];omega))
      have uni := spread (by omega) law per (by
        intro i hi
        have eq : i=0 := by omega
        rw [eq,zero_add,a])
      exact ⟨uni,ex _ uni (fun j => uni _)⟩
end LiftSix


namespace LiftSix
open Equiv HamDecomp SimpleGraph Finset GridAux AddSubgroup
open scoped Fin.CommRing
variable {A Q : Type} [AddCommGroup A] {m n : ℕ} [NeZero m] {a : A} {π : A → Q}
  {B C : Perm A} {p q : Perm Q} {G : SimpleGraph A}
  {L : Board a π B n m} {two flip : Bool} {r : A → Prop}

def ht (m : ℕ) [NeZero m] (two flip : Bool) (i : ℕ) : Fin m :=
  if i=0 then 0 else if Even i then cap2 two flip else cap1 two flip

structure Ring (L : Board a π B n m) (C : Perm A) (r : A → Prop) (two flip : Bool) : Prop where
  order : 4 ≤ n
  size : 4 ≤ m
  even : Even n
  law : if two then LowLaw L.twist 2 else LowLaw L.twist 4
  gate : Gate a π C r (L.col 0) (L.col (n-1))
  beg : r (L.pos 0 0)
  last : ¬r (L.pos (n-1) (cap2 two flip))

def mark (L : Board a π B n m) (two flip : Bool) (x : A) :=
  ∃ i, i+1<n ∧ x=L.pos i (ht m two flip i)

def gift (L : Board a π B n m) (two flip : Bool) (x : A) :=
  mark L two flip x ∨ mark L two flip (B⁻¹ x)
def sent (L : Board a π B n m) (two flip : Bool) (x : A) :=
  mark L two flip x ∨ mark L two flip (x-a)

lemma marked {i : ℕ} (hi : i<n) {j} :
    mark L two flip (L.pos i j) ↔ i+1<n ∧ j=ht m two flip i := by
  constructor
  · rintro ⟨k,hk,e⟩
    obtain ⟨rfl,r⟩ := L.exact hi (by omega) e
    exact ⟨hk,r⟩
  exact fun ⟨h,e⟩ => ⟨i,h,congrArg (L.pos _) e⟩

lemma heights (hm : 4 ≤ m) (two flip : Bool) (i : ℕ) :
    ht m two flip i ≠ ht m two flip (i+1) := by
  have a : (0:Fin m) ≠ 1 := by simpa using (three_ne (by omega : 3 ≤ m) 0).1
  have b := (three_ne (by omega : 3 ≤ m) (0 : Fin m)).2
  rw [zero_add] at b
  cases two <;> cases flip <;> by_cases z : i=0 <;> by_cases e : Even i <;>
    simp [ht,cap1,cap2,z,e,Nat.even_add_one] <;> grind

lemma paid (L : Board a π B n m) (hm : 4 ≤ m) :
    Paid a B (sent L two flip) (gift L two flip) := by
  have pay : Paid a B (fun _ => False) (fun _ => False) := fun _ => rfl
  have h1 (x) (e : mark L two flip x) : ¬mark L two flip (x+a) := by
    obtain ⟨i,hi,rfl⟩ := e
    rw [L.up,marked (by omega)]
    exact fun w => (three_ne L.width _).1 w.2.symm
  have h2 (x) (e : mark L two flip x) : ¬mark L two flip (B x) := by
    obtain ⟨i,hi,rfl⟩ := e
    rw [L.along,marked hi]
    exact fun w => heights hm _ _ _ w.2
  have u := add_marks (M:=mark L two flip) pay L.comm
    (fun x hx => ⟨id,id,h1 x hx⟩) (fun x hx => ⟨id,id,h2 x hx⟩)
  simpa only [Paid,lost,used,false_or,sent,gift] using u

lemma Ring.free (h : Ring L C r two flip) (x) (hx : gift L two flip x) :
    ¬bar π r (L.col 0) (L.col (n-1)) x := by
  have n4 := h.order
  rcases hx with ⟨i,hi,rfl⟩|⟨i,hi,e⟩
  · have ne : L.col i ≠ L.col (n-1) := fun e => by
      have := L.inj _ _ (by omega) (by omega) e;omega
    by_cases z : i=0
    · subst i;simp [ht,bar,L.proj,ne,h.beg]
    have z' : L.col i ≠ L.col 0 := fun e => z (L.inj _ _ (by omega) (by omega) e)
    simp [bar,L.proj,z',ne]
  have e := B.symm_apply_eq.mp e
  rw [e,L.along]
  have ne : L.col (i+1) ≠ L.col 0 := fun e => by have := L.inj _ _ hi (by omega) e;omega
  by_cases z : i+1=n-1
  · have ev : Even i := by rw [Nat.even_iff];have := Nat.even_iff.mp h.even; omega
    simp [ht,bar,L.proj,z,h.gate.diff.symm,show i≠0 by omega,ev,h.last]
  have z' : L.col (i+1) ≠ L.col (n-1) := fun e => z (L.inj _ _ hi (by omega) e)
  simp [bar,L.proj,ne,z']

lemma Ring.blue (h : Ring L C r two flip) : Whole a B (sent L two flip) (gift L two flip) := by
  intro F leg vert
  have nn := h.order
  let V (i : ℕ) (j : Fin m) := F (L.pos i j)
  have line (i) (hi : i+1<n) : Cap (ht m two flip i) (V i) (V (i+1)) := by
    have w : mark L two flip (L.pos i (ht m two flip i)) := ⟨i,hi,rfl⟩
    constructor
    · unfold V
      rw [←L.up]
      exact vert _ (.inl w)
    · unfold V
      rw [←L.up,←L.along]
      exact vert _ (.inr (by simpa))
    intro j ne et
    unfold V
    rw [←L.along]
    apply leg
    rw [sent,L.prev,marked (by omega),marked (by omega),sub_eq_iff_eq_add]
    tauto
  let seq (k : ℕ) : ℤ :=
    if Even k then (if flip then (if two then 0 else 2) else 1) else (if flip then 1 else 2)
  have of_seq (k) : (seq k : Fin m)=ht m two flip (k+2) := by
    cases two <;> cases flip <;> by_cases e : Even k <;>
      norm_num [seq,ht,cap1,cap2,Nat.even_add_one,e,one_add_one_eq_two]
  have st (i) (_ : i<n-4) : seq (i+1)=seq i+1 ∨ seq i=seq (i+1)+1 := by
    cases two <;> cases flip <;> by_cases e : Even i <;> norm_num [seq,Nat.even_add_one,e]
  have ev : Even (n-4) := by rw [Nat.even_iff];have := Nat.even_iff.mp h.even;omega
  have path (k) (hk : k≤ n-4) : Cap (seq k : Fin m) (V (k+2)) (V (k+1+2)) := by
    rw [of_seq,show k+1+2=k+2+1 by omega]
    exact line _ (by omega)
  obtain ⟨last,ex⟩ := trace_close L.width (n-4) seq (fun k => V (k+2))
    (by simp [seq,ev]) st path
  have e0 := line 0 (by omega)
  have e1 := line 1 (by omega)
  rw [show ht m two flip 0=0 by simp [ht]] at e0
  rw [show ht m two flip 1=cap1 two flip by simp [ht]] at e1
  have shift : V n=fun j => V 0 (j+L.twist) := funext (fun j => congrArg F (L.seam j))
  rw [show (seq 0:Fin m)=cap2 two flip by rw [of_seq];simp [ht],
    show n-4+1+2=n-1 by omega] at last
  have pole : V (n-1)=V n := by
    funext j
    unfold V
    rw [show L.pos n j=B (L.pos (n-1) j) by rw [L.along,show n-1+1=n by omega]]
    apply leg
    rw [sent,L.prev,marked (by omega),marked (by omega)]
    omega
  rw [pole,shift] at last
  obtain ⟨x,y,z⟩ := end_caps h.size h.law e0 e1 last
  have endrow : Uniform (V (n-4+1+2)) (V 0 0) := by
    rw [show n-4+1+2=n-1 by omega,pole,shift]
    exact fun i => x _
  have all (p : A) : F p=V 0 0 := by
    obtain ⟨i,hi,j,rfl⟩ := L.onto p
    rcases (show i=0 ∨ i=1 ∨ i≥2 by omega) with rfl|rfl|h
    · exact x _
    · exact y _
    have e := ex _ z endrow (i-2) (by omega) j
    rwa [Nat.sub_add_cancel h] at e
  intro a b
  rw [all a,all b]

def gap (v : Vec m) (i : Fin m) := v (i+1)-v i

lemma sums {v : Vec m} {i j : Fin m} (ne : i≠j)
    (free : ∀ k, k≠i → k≠j → gap v k=0) : gap v i + gap v j = 0 := by
  classical
  have z : ∑ k, gap v k=0 := by
    unfold gap
    rw [sum_sub_distrib,sub_eq_zero]
    exact Equiv.sum_comp (Equiv.addRight 1) v
  have e : ∑ k ∈ ({i,j} : Finset _), gap v k = ∑ k, gap v k :=
    sum_subset (subset_univ _) (fun k _ notin => by simp at notin; exact free _ notin.1 notin.2)
  rwa [sum_pair ne,z] at e

lemma Ring.red (h : Ring L C r two flip) (c : Cover a π C q)
    (F : A → ℤ)
    (stay : ∀ x, ¬ gift L two flip x → ¬bar π r (L.col 0) (L.col (n-1)) x → F x=F (x+a))
    (bl : ∀ x, sent L two flip x → F x=F (B x))
    (gr : ∀ x, π x=L.col 0 → F x=F (C x)) : ∀ x y, F x=F y := by
  have nn := h.order
  have ev := Nat.even_iff.mp h.even
  let V (i : ℕ) (j : Fin m) := F (L.pos i j)
  let H := ht m two flip
  let J (i) := gap (V i) (H i)
  have ht0 : H 0=0 := by simp [H,ht]
  have kn : n-2+1=n-1 := by omega
  have last : H (n-2)=cap2 two flip := by
    simp [H,ht,show n-2≠0 by omega,show Even (n-2) from Nat.even_iff.mpr (by omega)]
  have fg (x) (v : ¬gift L two flip x) (w : ¬bar π r (L.col 0) (L.col (n-1)) x) :
      F (x+a) - F x=0 := sub_eq_zero.mpr (stay _ v w).symm
  have right (i) (hi : i+1<n) : gap (V (i+1)) (H i)=J i := by
    have k : mark L two flip (L.pos i (H i)) := ⟨i,hi,rfl⟩
    have e := bl _ (.inl k)
    have p := bl (L.pos i (H i)+a) (.inr (by simpa))
    rw [L.along] at e
    rw [L.up,L.along] at p
    unfold J gap V
    rw [p,e]
  have interior (i : ℕ) (hi : i+2<n) (j : Fin m) (e : j≠H i) (z : j≠H (i+1)) :
      gap (V (i+1)) j=0 := by
    have x : L.col (i+1)≠L.col 0 := fun t => by
      have := L.inj _ _ (by omega) (by omega) t;omega
    have y : L.col (i+1)≠L.col (n-1) := fun t => by
      have := L.inj _ _ (by omega) (by omega) t;omega
    unfold gap V
    rw [←L.up]
    apply fg _ _ (by simp [bar,L.proj,x,y])
    rw [gift,not_or]
    constructor
    · exact fun mk => z ((marked (by omega)).mp mk).2
    rw [←L.along,show B⁻¹ (B (L.pos i j))=L.pos i j by simp]
    exact fun mk => e ((marked (by omega)).mp mk).2
  have val (i : ℕ) (hi : i+1<n) : J i=if Even i then J 0 else -J 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have e := sums (heights h.size two flip i) (interior i hi)
      change gap (V (i+1)) (H i)+J (i+1)=0 at e
      rw [right i (by omega),ih (by omega)] at e
      simp only [Nat.even_add_one]
      split_ifs at * <;> omega
  have send (j : Fin m) (k : Fin m) (e : C (L.pos 0 j)=L.pos (n-1) k) :
      gap (V 0) j=gap (V (n-1)) k := by
    have y := gr _ (L.proj 0 j)
    have z := gr _ ((L.col_step (L.pos 0 j)).trans (L.proj 0 j))
    rw [c.step,e,L.up,L.up] at z
    rw [e] at y
    unfold gap V
    rw [z,y]
  have f0 (j) (e : j ≠ H 0) (rj : r (L.pos 0 j)) : gap (V 0) j=0 := by
    unfold gap V
    rw [←L.up]
    apply fg _ _ (by simp [bar,L.proj,h.gate.diff,rj])
    rw [gift,not_or]
    refine ⟨fun k => e ((marked (by omega)).mp k).2,?_⟩
    rintro ⟨i,hi,k⟩
    have w := B.symm_apply_eq.mp k
    rw [L.along] at w
    have := (L.exact (by omega) hi w).1;omega
  have fn (j) (e : j≠H (n-2)) (rj : ¬r (L.pos (n-1) j)) : gap (V (n-1)) j=0 := by
    unfold gap V
    rw [←L.up]
    apply fg _ _ (by simp [bar,L.proj,h.gate.diff.symm,rj])
    rw [gift,not_or]
    constructor
    · rw [marked (by omega)]
      omega
    rintro ⟨i,hi,k⟩
    have w := B.symm_apply_eq.mp k
    rw [L.along] at w
    obtain ⟨eq,r⟩ := L.exact (by omega) hi w
    exact e (by rw [r,show i=n-2 by omega])
  have src (k) : ∃ j, C (L.pos 0 j)=L.pos (n-1) k := by
    obtain ⟨i,hi,j,e⟩ := L.onto (C⁻¹ (L.pos (n-1) k))
    have ne : C (L.pos i j)=L.pos (n-1) k := by rw [e];simp
    have ii := L.inj i 0 hi (by omega) ((L.proj i j).symm.trans
      ((h.gate.step _).mpr (by rw [ne,L.proj])))
    exact ⟨j,ii ▸ ne⟩
  have dst (j) : ∃ k, C (L.pos 0 j)=L.pos (n-1) k := by
    obtain ⟨i,hi,k,e⟩ := L.onto (C (L.pos 0 j))
    have ii := L.inj i (n-1) hi (by omega) ((L.proj i k).symm.trans
      ((congrArg π e).trans ((h.gate.step _).mp (L.proj _ _))))
    exact ⟨k,by rw [←ii,e]⟩
  obtain ⟨j,hj⟩ := src (H (n-2))
  have ne : H 0≠j := by
    intro eq
    apply h.last
    rw [←last,←hj,h.gate.strip.flat,←eq,ht0]
    exact h.beg
  have fg0 (k) (e : k≠H 0) (w : k≠j) : gap (V 0) k=0 := by
    by_cases z : r (L.pos 0 k)
    · exact f0 _ e z
    obtain ⟨l,hl⟩ := dst k
    rw [send k l hl]
    exact fn _ (fun eq => w (L.rows _ (C.injective (by rw [hl,hj,eq]))))
      (by rw [←hl,h.gate.strip.flat];exact z)
  have atj : gap (V 0) j=J 0 := by
    have z := right (n-2) (by omega)
    rw [kn] at z
    rw [send j _ hj,z,val _ (by omega),ite_eq_left (Nat.even_iff.mpr (by omega))]
  have init : J 0=0 := by
    have s := sums ne fg0
    rw [atj] at s
    change J 0+J 0=0 at s
    omega
  have pad (i) (hi : i+1<n) : J i=0 := by rw [val _ hi,init];simp
  have all0 (k) : gap (V 0) k=0 := by
    by_cases e : k=H 0
    · subst k;exact init
    by_cases eq : k=j
    · rwa [eq,atj]
    exact fg0 k e eq
  have flat (i : ℕ) (hi : i<n) (k) : gap (V i) k=0 := by
    by_cases last : i=n-1
    · subst i
      obtain ⟨l,hl⟩ := src k
      rw [←send l k hl,all0]
    cases i with
    | zero => exact all0 _
    | succ i =>
      by_cases e : k=H i
      · rw [e,right i hi,pad i hi]
      by_cases z : k=H (i+1)
      · subst k;exact pad _ (by omega)
      exact interior _ (by omega) k e z
  have const (i) (hi : i<n) : Uniform (V i) (V i 0) :=
    const_vec (fun j _ => (sub_eq_zero.mp (flat i hi j)).symm)
  have walk (i) (hi : i<n) : V i 0=V 0 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have e := bl _ (.inl ⟨i,hi,rfl⟩)
      rw [L.along] at e
      exact (const _ hi _).symm.trans (e.symm.trans ((const i (by omega) _).trans (ih (by omega))))
  have uni (x : A) : F x=V 0 0 := by
    obtain ⟨i,hi,k,rfl⟩ := L.onto x
    exact (const i hi k).trans (walk _ hi)
  intro x y
  rw [uni x,uni y]

variable [Fintype A] [Fintype Q]

theorem Ring.solve (h : Ring L C r two flip) (fib : Fibers a π m)
    (w : Frame a B C G) (b : Cover a π B p) (c : Cover a π C q)
    (hn : n=Fintype.card Q) : PermDecomp G 3 := by
  have ht (x : A) : x+a+a ≠ x := by
    obtain ⟨i,hi,j,rfl⟩ := L.onto x
    rw [L.up,L.up]
    exact fun e => (three_ne L.width j).2.2 (L.rows _ e).symm
  exact exchange w b c (by have := h.order;omega) L.col_step ht _ _ _ _ (paid L h.size)
    h.gate.paid h.free h.blue (h.gate.whole fib c) (h.red c)

theorem joinChain (fib : Fibers a π m) (w : Frame a B C G)
    (b : Cover a π B p) (c : Cover a π C q) (qp : q=p⁻¹)
    (hn : n=Fintype.card Q) (h4 : 4 ≤ n) (he : Even n) (hm : 4 ≤ m)
    {u : Fin m} (hu : (B^n) 0=0+rung fib.size u) (hu' : count u=2 ∨ count u=4)
    (h : Stripe a C r) : PermDecomp G 3 := by
  obtain ⟨L,tw,po,co⟩ := b.build fib hn (by omega) 0 hu
  have seam : p (L.col (n-1)) = L.col 0 := by
    rw [co,←Perm.mul_apply,←pow_succ',Nat.sub_add_cancel (by omega),←co,L.same]
  obtain ⟨R,st,init⟩ := h.adjust (L.pos 0 0)
  have gate : Gate a π C R (L.col 0) (L.col (n-1)) := by
    refine ⟨st,L.col_step,fun x => ?_,fun e => ?_⟩
    · rw [c.proj,qp,←seam]
      exact (p.symm_apply_eq).symm
    have := L.inj _ _ (by omega) (by omega) e
    omega
  let two := decide (count u=2)
  have law : if two then LowLaw L.twist 2 else LowLaw L.twist 4 := by
    have law := (count_law fib.width u).1
    rw [tw]
    rcases hu' with eq|eq <;> rw [eq] at law <;> simpa [two,eq] using law
  have stop : ∃ flip, ¬ R (L.pos (n-1) (cap2 two flip)) := by
    by_cases y : R (L.pos (n-1) 1)
    · refine ⟨true,?_⟩
      cases two
      · have no := st.flip (L.pos (n-1) 1)
        rw [L.up] at no
        exact fun e => (no.mp e) y
      · intro e
        have no := st.flip (L.pos (n-1) 0)
        rw [L.up,zero_add] at no
        exact (no.mp y) e
    exact ⟨false,y⟩
  obtain ⟨f,last⟩ := stop
  have key : Ring L C R two f := ⟨h4,hm,he,law,gate,init,last⟩
  exact key.solve fib w b c hn

end LiftSix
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

end Stroke
end LiftSix
end

namespace LiftSix
open scoped Fin.CommRing
open GridAux Finset
variable {m d : ℕ} [NeZero m] {u : Fin m} {X A B : Vec m}

lemma minus_one_val (hm : 3 ≤ m) : (-1:Fin m).val = m-1 := by
  rw [←zero_sub,Fin.val_sub,val_one hm,Fin.val_zero,add_zero,Nat.mod_eq_of_lt (by omega)]

lemma Stroke.more {e : Bool} (hm : 3 ≤ m) (hd : 3 ≤ d) (dm : d+1 ≤ m)
    (law : LowLaw u (d+1)) (cap : Cap (-1) X A) (h : Stroke d e A B)
    (g : Stroke d (!e) B (fun i => X (i+u))) :
    Uniform X (X 0) ∧ Uniform A (X 0) ∧ Uniform B (X 0) := by
  let Y := fun i => X (i-1)
  have far (i : Fin m) (hi : d ≤ i.val) : A i = X (i+u) :=
    (h.cross_high hd _ hi).trans (g.cross_high hd _ hi)
  have per : Function.Periodic Y u := by
    apply invariant law
    intro j hj
    have p := Fin.val_sub_one_of_ne_zero (show j≠0 by rintro rfl; simp at hj)
    unfold Y
    rw [add_sub_right_comm]
    apply Eq.trans _ (far _ (by omega))
    apply cap.straight
    · intro e; rw [e,minus_one_val hm] at p; omega
    intro e; rw [e,neg_add_cancel,Fin.val_zero] at p; omega
  have rep (i) : X (i+u)=X i := by
    simpa only [Y,add_right_comm i 1 u,add_sub_cancel_right] using per (i+1)
  have same : X=A := by
    have e : X (-1)=A (-1) := (rep _).symm.trans (far _ (by rw [minus_one_val hm];omega)).symm
    funext i
    by_cases t : i= -1
    · rwa [t]
    by_cases t' : i= -1+1
    · rw [t',←cap.left,←cap.right,e]
    exact cap.straight i t t'
  subst A
  have all : ∀ j, Y j=Y 0 := by
    apply spread (by omega) law per
    intro i hi
    unfold Y
    rw [add_sub_cancel_right]
    by_cases z : i=0
    · simpa [z] using cap.left
    have h1 := Fin.val_sub_one_of_ne_zero z
    by_cases he : (Even (i-1).val ↔ e=true)
    · simpa using (h.both _ ⟨by omega,he⟩).1
    · have q := (g.both (i-1) ⟨by omega,by cases e <;> simp at he ⊢ <;> tauto⟩).2
      simpa only [sub_add_cancel,rep] using q
  have ax (i) : X i=X 0 := by simpa [Y] using (all (i+1)).trans (all (0+1)).symm
  refine ⟨ax,ax,?_⟩
  have cross (r : Bool) (h : r=false) : ¬line d r (0:Fin m) ∧ ¬line d r ((0:Fin m)-1) := by
    rw [zero_sub]
    exact ⟨by simp [line,h],by intro t;have := t.1;rw [minus_one_val hm] at this;omega⟩
  have b0 : B 0=X 0 := by
    cases e
    · exact (h.cross _ (cross false rfl).1 (cross false rfl).2).symm
    exact (g.cross _ (cross false rfl).1 (cross false rfl).2).trans (ax _)
  intro i
  by_cases hi : d ≤ i.val
  · exact (h.cross_high hd i hi).symm.trans (ax _)
  apply Eq.trans _ b0
  apply plain (d:=d) _ _ (by omega)
  intro j hj
  by_cases he : (Even j.val ↔ e=true)
  · exact (h.both _ ⟨hj,he⟩).2
  exact (g.both _ ⟨hj,by cases e <;> simp at he ⊢ <;> tauto⟩).1


end LiftSix

namespace LiftSix
namespace Band
open Equiv HamDecomp SimpleGraph Finset GridAux AddSubgroup
open scoped Fin.CommRing
variable {m n d i : ℕ} [NeZero m] {e : Bool} {j : Fin m}

def alt (i : ℕ) : ℤ := if Even i then -1 else 0

def atRow (n d : ℕ) (e : Bool) (i : ℕ) (j : Fin m) :=
  (i ≤ n ∧ j=(alt i:Fin m)) ∨ (i=n+1 ∧ line d e j) ∨ (i=n+2 ∧ line d (!e) j)

lemma row_bound (h : atRow n d e i j) : i<n+3 := by unfold atRow at h; omega

lemma row_early (hi : i ≤ n) : atRow n d e i j ↔ j=(alt i:Fin m) := by
  unfold atRow;omega

lemma row_one : atRow n d e (n+1) j ↔ line d e j := by simp [atRow]
lemma row_two : atRow n d e (n+2) j ↔ line d (!e) j := by simp [atRow]

omit [NeZero m] in
lemma line_neg (w : ¬(Even j.val ↔ e=true)) : (Even j.val ↔ (!e)=true) := by
  cases e <;> simp_all

omit [NeZero m] in
lemma exclusive (h : line d e j) : ¬line d (!e) j := by
  intro w
  have a := h.2
  have b := w.2
  cases e <;> simp_all

omit [NeZero m] in
lemma side (l : j.val+1<d) : line d e j ∨ line d (!e) j := by
  by_cases a : Even j.val ↔ e=true
  · exact .inl ⟨l,a⟩
  exact .inr ⟨l,line_neg a⟩

lemma exists_line (hm : 3 ≤ m) (hd : 3 ≤ d) (e : Bool) : ∃ j : Fin m, line d e j := by
  cases e
  · exact ⟨1,by rw [line,val_one hm];simp;omega⟩
  exact ⟨0,by simp [line];omega⟩

lemma row_succ (hm : 3 ≤ m) (hd : d+1 ≤ m) (u : atRow n d e i j) :
    ¬atRow n d e i (j+1) := by
  have sep (k : Bool) (h : line d k j) : ¬line d k (j+1) := by
    intro v
    have := h.1
    have t := h.2.trans v.2.symm
    rw [val_next (by omega),Nat.even_add_one] at t
    tauto
  rcases u with ⟨hi,r⟩|⟨rfl,h⟩|⟨rfl,h⟩
  · rw [row_early hi,←r];exact (three_ne hm j).1.symm
  · rw [row_one];exact sep _ h
  rw [row_two];exact sep _ h

lemma altn (even : Even n) : (alt n : Fin m)= -1 := by simp [alt,even]

lemma row_next (hm : 3 ≤ m) (hd : d+1 ≤ m) (even : Even n) (u : atRow n d e i j) :
    ¬atRow n d e (i+1) j := by
  intro r
  have := row_bound r
  rcases u with ⟨hi,rfl⟩|⟨rfl,h⟩|⟨rfl,h⟩
  · rcases hi.eq_or_lt with rfl|le
    · have a := ((row_one.mp r)).1
      rw [altn even,minus_one_val hm] at a;omega
    have a := (row_early le).mp r
    have z : (0:Fin m)≠ -1 := by
      intro x
      have := congrArg Fin.val x
      rw [Fin.val_zero,minus_one_val hm] at this;omega
    by_cases l : Even i <;> simp [alt,Nat.even_add_one,l,z,z.symm] at a
  · exact exclusive h (row_two.mp r)
  omega

variable {A Q : Type} [AddCommGroup A] {a : A} {π : A → Q}
  {B C : Perm A} {p q : Perm Q} {G : SimpleGraph A} {r : A → Prop}
  {L : Board a π B (n+4) m}

def cuts (L : Board a π B (n+4) m) (d : ℕ) (e : Bool) (x : A) :=
  ∃ i j, atRow n d e i j ∧ x=L.pos i j

def give (L : Board a π B (n+4) m) (d : ℕ) (e : Bool) (x : A) :=
  cuts L d e x ∨ cuts L d e (B⁻¹ x)

def send (L : Board a π B (n+4) m) (d : ℕ) (e : Bool) (x : A) :=
  cuts L d e x ∨ cuts L d e (x-a)

lemma cut_at (hi : i < n+4) : cuts L d e (L.pos i j) ↔ atRow n d e i j := by
  constructor
  · rintro ⟨t,w,g,eq⟩
    have := row_bound g
    obtain ⟨rfl,rfl⟩ := L.exact hi (by omega) eq
    exact g
  exact fun g => ⟨i,j,g,rfl⟩

lemma given_at (hi : i < n+3) :
    give L d e (L.pos (i+1) j) ↔ atRow n d e (i+1) j ∨ atRow n d e i j := by
  rw [give,cut_at (by omega),←L.along]
  simp only [Perm.inv_def,symm_apply_apply,cut_at (show i<n+4 by omega)]

lemma give_zero (h : give L d e (L.pos 0 j)) : j= -1 := by
  rcases h with u|⟨i,k,g,eq⟩
  · simpa [alt] using (row_early (Nat.zero_le n)).mp ((cut_at (by omega)).mp u)
  have := row_bound g
  have a := B.symm_apply_eq.mp eq
  rw [L.along] at a
  have := (L.exact (by omega) (by omega) a).1
  omega

structure Plan (L : Board a π B (n+4) m) (C : Perm A) (r : A → Prop) (d : ℕ) (e : Bool) : Prop where
  even : Even n
  low : 3 ≤ d
  high : d+1 ≤ m
  odd : Odd d
  law : LowLaw L.twist (d+1)
  gate : Gate a π C r (L.col 0) (L.col (n+3))
  beg : r (L.pos 0 (-1))
  last : ∀ j, line d (!e) j → ¬r (L.pos (n+3) j)

lemma Plan.paid (h : Plan L C r d e) : Paid a B (send L d e) (give L d e) := by
  have pay : Paid a B (fun _ => False) (fun _ => False) := fun _ => rfl
  have v (x) (hx : cuts L d e x) : ¬cuts L d e (x+a) := by
    obtain ⟨i,j,hj,rfl⟩ := hx
    have := row_bound hj
    rw [L.up,cut_at (by omega)]
    exact row_succ L.width h.high hj
  have w (x) (hx : cuts L d e x) : ¬cuts L d e (B x) := by
    obtain ⟨i,j,hj,rfl⟩ := hx
    have := row_bound hj
    rw [L.along,cut_at (by omega)]
    exact row_next L.width h.high h.even hj
  simpa only [Paid,lost,used,false_or,send,give] using add_marks (M:=cuts L d e) pay L.comm
    (fun x hx => ⟨id,id,v x hx⟩) (fun x hx => ⟨id,id,w x hx⟩)

lemma Plan.free (h : Plan L C r d e) (x : A) (u : give L d e x) :
    ¬bar π r (L.col 0) (L.col (n+3)) x := by
  obtain ⟨i,hi,j,rfl⟩ := L.onto x
  rintro (⟨k,v⟩|⟨k,v⟩)
  · rw [L.proj] at k
    have := L.inj _ _ hi (by omega) k
    subst i
    rw [give_zero u] at v
    exact v h.beg
  rw [L.proj] at k
  have := L.inj _ _ hi (by omega) k
  subst i
  rcases (given_at (i:=n+2) (by omega)).mp u with z|z
  · have := row_bound z;omega
  exact h.last j (row_two.mp z) v

lemma Plan.blue (h : Plan L C r d e) : Whole a B (send L d e) (give L d e) := by
  intro F leg vert
  let V (i : ℕ) (j : Fin m) := F (L.pos i j)
  have both (i j) (a : atRow n d e i j) :
      V i j=V i (j+1) ∧ V (i+1) j=V (i+1) (j+1) := by
    have b : cuts L d e (L.pos i j) := ⟨i,j,a,rfl⟩
    unfold V
    rw [←L.up,←L.up,←L.along]
    exact ⟨vert _ (.inl b),vert _ (.inr (by simpa))⟩
  have straight (i) (hi : i<n+4) (j) (z : ¬atRow n d e i j) (b : ¬atRow n d e i (j-1)) :
      V i j=V (i+1) j := by
    unfold V
    rw [←L.along]
    apply leg
    rw [send,L.prev,cut_at hi,cut_at hi,not_or];exact ⟨z,b⟩
  have early (i) (hi : i ≤ n) : Cap (alt i:Fin m) (V i) (V (i+1)) := by
    have c := both i _ ((row_early hi).mpr rfl)
    refine ⟨c.1,c.2,fun j ne nt => straight _ (by omega) j ?_ ?_⟩
    · rwa [row_early hi]
    rwa [row_early hi,sub_eq_iff_eq_add]
  have a₁ : Stroke d e (V (n+1)) (V (n+2)) :=
    ⟨fun j z b => straight _ (by omega) _ (mt row_one.mp z) (mt row_one.mp b),
      fun j a => both _ j (row_one.mpr a)⟩
  have a₂ : Stroke d (!e) (V (n+2)) (V (n+3)) :=
    ⟨fun j z b => straight _ (by omega) _ (mt row_two.mp z) (mt row_two.mp b),
      fun j a => both _ j (row_two.mpr a)⟩
  have eq : V (n+3)=fun j => V 0 (j+L.twist) := by
    funext j
    have t : ¬atRow n d e (n+3) j := fun b => (lt_irrefl _ (row_bound b))
    have c := straight (n+3) (by omega) j t (fun b => (lt_irrefl _ (row_bound b)))
    rw [c]
    exact congrArg F (L.seam j)
  rw [eq] at a₂
  have step (i) (_ : i<n) : alt (i+1)=alt i+1 ∨ alt i=alt (i+1)+1 := by
    by_cases b : Even i <;> norm_num [alt,Nat.even_add_one,b]
  obtain ⟨start,ex⟩ := trace_close L.width n alt V (by simp [alt,h.even]) step early
  rw [show (alt 0 : Fin m)= -1 by simp [alt]] at start
  obtain ⟨x,y,z⟩ := Stroke.more L.width h.low h.high h.law start a₁ a₂
  have all (u : A) : F u=V 0 0 := by
    obtain ⟨i,hi,j,rfl⟩ := L.onto u
    change V i j=_
    rcases (show i ≤ n+1 ∨ i=n+2 ∨ i=n+3 by omega) with w|w|w
    · exact ex _ x y _ w _
    · rw [w];exact z _
    rw [w,eq];exact x _
  exact fun x y => (all x).trans (all y).symm

lemma zero_gap (v : Vec m) : ∑ j, gap v j=0 := by
  unfold gap
  rw [sum_sub_distrib,sub_eq_zero]
  exact Equiv.sum_comp (Equiv.addRight 1) v

lemma wipe (hd : 3 ≤ d) (hm : d+1 ≤ m) (ho : Odd d) (X : Vec m) (b : Bool)
    (out : ∀ j, ¬line d b j → gap X j=0)
    (mid : ∀ j : Fin m, 0 < j.val → j.val+2 < d → gap X j=0) (k : Fin m) : gap X k=0 := by
  let z : Fin m := if b then 0 else ⟨d-2,by omega⟩
  apply sub_eq_zero.mpr
  symm
  apply no_one_jump X z
  intro j ne
  have h : gap X j=0 := by
    by_cases l : line d b j
    · obtain ⟨hj,p⟩ := l
      rw [Nat.even_iff] at p
      rw [Nat.odd_iff] at ho
      by_cases zero : j.val=0
      · have eq : b=true := p.mp (by omega)
        exact (ne (Fin.ext (by rw [show z=0 by simp [z,eq],Fin.val_zero,zero]))).elim
      by_cases last : j.val=d-2
      · have eq : b≠true := fun a => by have := p.mpr a;omega
        exact (ne (Fin.ext (by rw [show z=⟨d-2,by omega⟩ by simp [z,eq]];exact last))).elim
      exact mid j (by omega) (by omega)
    exact out j l
  exact (sub_eq_zero.mp h).symm

set_option maxHeartbeats 1000000 in
lemma lock (hd : 3 ≤ d) (hm : d+1 ≤ m) (ho : Odd d) (U V W : Vec m) (e : Bool)
    (t : Fin m) (J : ℤ) (u : gap U (-1)=J) (w : gap W t=J)
    (nt : ¬line d (!e) t)
    (left : ∀ j, line d e j → gap U j=gap V j)
    (right : ∀ j, line d (!e) j → gap W j=gap V j)
    (outU : ∀ j, j≠ -1 → ¬line d e j → gap U j=0)
    (outW : ∀ j, j≠t → ¬line d (!e) j → gap W j=0)
    (outV : ∀ j, ¬line d e j → ¬line d (!e) j → gap V j=0)
    (mid : ∀ j : Fin m, 0 < j.val → j.val+2<d → gap U j=gap W j) :
    J=0 ∧ (∀ j, gap U j=0) ∧ (∀ j, gap V j=0) ∧ (∀ j, gap W j=0) := by
  have ne : ¬line d e (-1:Fin m) := by
    intro h;have := h.1;rw [minus_one_val (by omega)] at this;omega
  have sub (j : Fin m) : gap U j + gap W j - gap V j =
      (if j= -1 then J else 0)+(if j=t then J else 0) := by
    have a : j= -1 → gap U j=J := fun z => z.symm ▸ u
    have b : j=t → gap W j=J := fun z => z.symm ▸ w
    have c : j= -1 → ¬line d e j := fun z => z.symm ▸ ne
    have g : j=t → ¬line d (!e) j := fun z => z.symm ▸ nt
    by_cases l : line d e j
    · have y := exclusive l
      have v := left j l
      have x := outW j
      split_ifs <;> grind
    by_cases r : line d (!e) j
    · have v := right j r
      have x := outU j
      split_ifs <;> grind
    rw [outV j l r]
    have x := outU j
    have y := outW j
    split_ifs <;> grind
  have z : J=0 := by
    have k := Finset.sum_congr (s₁:=univ) rfl (fun j _ => sub j)
    rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,zero_gap,zero_gap,zero_gap] at k
    simp at k
    omega
  have a (j) (l : ¬line d e j) : gap U j=0 := by
    by_cases h : j= -1
    · rw [h,u,z]
    exact outU _ h l
  have b (j) (l : ¬line d (!e) j) : gap W j=0 := by
    by_cases h : j=t
    · rw [h,w,z]
    exact outW _ h l
  have x : ∀ j, gap U j=0 := by
    apply wipe hd hm ho U e a
    intro j h k
    by_cases l : line d e j
    · exact (mid j h k).trans (b _ (exclusive l))
    exact a _ l
  have y : ∀ j, gap W j=0 :=
    wipe hd hm ho W (!e) b (fun j h k => (mid j h k).symm.trans (x j))
  refine ⟨z,x,fun j => ?_,y⟩
  by_cases l : line d e j
  · exact (left _ l).symm.trans (x _)
  by_cases r : line d (!e) j
  · exact (right _ r).symm.trans (y _)
  exact outV _ l r

lemma Plan.red (h : Plan L C r d e) (c : Cover a π C q)
    (F : A → ℤ)
    (stay : ∀ x, ¬give L d e x → ¬bar π r (L.col 0) (L.col (n+3)) x → F x=F (x+a))
    (bl : ∀ x, send L d e x → F x=F (B x))
    (gr : ∀ x, π x=L.col 0 → F x=F (C x)) : ∀ x y, F x=F y := by
  let V (i : ℕ) (j : Fin m) := F (L.pos i j)
  let H (i : ℕ) := (alt i:Fin m)
  let J (i : ℕ) := gap (V i) (H i)
  have ht0 : H 0= -1 := by simp [H,alt]
  have join (i j) (u : atRow n d e i j) :
      V i j=V (i+1) j ∧ V i (j+1)=V (i+1) (j+1) := by
    have m : cuts L d e (L.pos i j) := ⟨i,j,u,rfl⟩
    have b := bl _ (.inl m)
    have a := bl (L.pos i j+a) (.inr (by simpa))
    rw [L.along] at b
    rw [L.up,L.along] at a
    exact ⟨b,a⟩
  have jump (i j) (u : atRow n d e i j) : gap (V i) j=gap (V (i+1)) j := by
    unfold gap
    rw [(join _ _ u).1,(join _ _ u).2]
  have right (i) (hi : i ≤ n) : gap (V (i+1)) (H i)=J i :=
    (jump i _ ((row_early hi).mpr rfl)).symm
  have middle (i : ℕ) (hi : i ≤ n+1) (j : Fin m)
      (w : ¬atRow n d e i j) (z : ¬atRow n d e (i+1) j) : gap (V (i+1)) j=0 := by
    have x : L.col (i+1)≠L.col 0 := fun t => by
      have := L.inj _ _ (by omega) (by omega) t;omega
    have y : L.col (i+1)≠L.col (n+3) := fun t => by
      have := L.inj _ _ (by omega) (by omega) t;omega
    unfold gap V
    rw [←L.up,sub_eq_zero]
    exact (stay _ (by rw [given_at (by omega)];tauto) (by simp [bar,L.proj,x,y])).symm
  have interior (i) (hi : i<n) (j : Fin m) (z : j≠H i) (w : j≠H (i+1)) :
      gap (V (i+1)) j=0 :=
    middle i (by omega) j (mt (row_early hi.le).mp z) (mt (row_early hi).mp w)
  have val (i : ℕ) (hi : i ≤ n) : J i=if Even i then J 0 else -J 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have ne : H i ≠ H (i+1) :=
        fun k => row_next (e:=e) L.width h.high h.even ((row_early (by omega : i≤n)).mpr rfl)
          ((row_early hi).mpr k)
      have e := sums ne (interior i hi)
      change gap (V (i+1)) (H i)+J (i+1)=0 at e
      rw [right i (by omega),ih (by omega)] at e
      simp only [Nat.even_add_one]
      split_ifs at * <;> omega
  have send (j : Fin m) (k : Fin m) (e : C (L.pos 0 j)=L.pos (n+3) k) :
      gap (V 0) j=gap (V (n+3)) k := by
    have y := gr _ (L.proj 0 j)
    have z := gr _ ((L.col_step (L.pos 0 j)).trans (L.proj 0 j))
    rw [c.step,e,L.up,L.up] at z
    rw [e] at y
    unfold gap V
    rw [z,y]
  have src (k) : ∃ j, C (L.pos 0 j)=L.pos (n+3) k := by
    obtain ⟨i,hi,j,e⟩ := L.onto (C⁻¹ (L.pos (n+3) k))
    have ne : C (L.pos i j)=L.pos (n+3) k := by rw [e];simp
    have ii := L.inj i 0 hi (by omega) ((L.proj i j).symm.trans
      ((h.gate.step _).mpr (by rw [ne,L.proj])))
    exact ⟨j,ii ▸ ne⟩
  have dst (j) : ∃ k, C (L.pos 0 j)=L.pos (n+3) k := by
    obtain ⟨i,hi,k,e⟩ := L.onto (C (L.pos 0 j))
    have ii := L.inj i (n+3) hi (by omega) ((L.proj i k).symm.trans
      ((congrArg π e).trans ((h.gate.step _).mp (L.proj _ _))))
    exact ⟨k,by rw [←ii,e]⟩
  obtain ⟨t,et⟩ := dst (-1)
  have rt : r (L.pos (n+3) t) := by rw [←et,h.gate.strip.flat];exact h.beg
  have uw : gap (V (n+1)) (-1)=J 0 := by
    have z := right n le_rfl
    rw [val _ le_rfl,ite_eq_left h.even,show H n= -1 from altn h.even] at z
    exact z
  have ww : gap (V (n+3)) t=J 0 := by rw [←send _ _ et];unfold J;rw [ht0]
  have outW (j) (ne : j≠t) (a : ¬line d (!e) j) : gap (V (n+3)) j=0 := by
    by_cases b : r (L.pos (n+3) j)
    · obtain ⟨l,hl⟩ := src j
      have rl : r (L.pos 0 l) := by rwa [←hl,h.gate.strip.flat] at b
      rw [←send _ _ hl]
      unfold gap V
      rw [←L.up,sub_eq_zero]
      symm
      apply stay _ _ (by simp [bar,L.proj,h.gate.diff,rl])
      intro g
      exact ne (L.rows _ (by rw [←hl,←et,give_zero g]))
    unfold gap V
    rw [←L.up,sub_eq_zero]
    symm
    apply stay _ _ (by simp [bar,L.proj,h.gate.diff.symm,b])
    rw [given_at (i:=n+2) (by omega),row_two]
    exact fun v => v.elim (fun z => (lt_irrefl _ (row_bound z))) a
  have outU (j) (ne : j≠ -1) (a : ¬line d e j) : gap (V (n+1)) j=0 := by
    refine middle n (by omega) j ?_ ?_
    · rwa [row_early le_rfl,altn h.even]
    rwa [row_one]
  have outV (j) (a : ¬line d e j) (b : ¬line d (!e) j) : gap (V (n+2)) j=0 :=
    middle (n+1) le_rfl j (mt row_one.mp a) (mt row_two.mp b)
  have across (j : Fin m) (lo : 0<j.val) (hi : j.val+1<d) :
      V (n+1) j=V (n+3) j := by
    have z : j≠0 := by intro k;rw [k,Fin.val_zero] at lo;omega
    have l := Fin.val_sub_one_of_ne_zero z
    have u : line d e (j-1) ↔ ¬(Even j.val ↔ e=true) := by
      rw [line,l,Nat.even_iff,Nat.even_iff];cases e <;> simp <;> omega
    have v : line d (!e) (j-1) ↔ (Even j.val ↔ e=true) := by
      rw [line,l,Nat.even_iff,Nat.even_iff];cases e <;> simp <;> omega
    by_cases s : Even j.val ↔ e=true
    · have x := (join _ _ (row_one.mpr ⟨hi,s⟩)).1
      have y := (join _ _ (row_two.mpr (v.mpr s))).2
      rw [sub_add_cancel] at y
      exact x.trans y
    have x := (join _ _ (row_one.mpr (u.mpr s))).2
    rw [sub_add_cancel] at x
    exact x.trans (join _ _ (row_two.mpr ⟨hi,line_neg s⟩)).1
  have bridge (j : Fin m) (lo : 0<j.val) (hi : j.val+2<d) :
      gap (V (n+1)) j=gap (V (n+3)) j := by
    have hd := h.high
    have hj := val_next (j:=j) (by omega)
    unfold gap
    rw [across j lo (by omega),across (j+1) (by omega) (by omega)]
  obtain ⟨init,one,two,three⟩ := lock h.low h.high h.odd (V (n+1)) (V (n+2)) (V (n+3)) e t
    (J 0) uw ww (fun k => h.last _ k rt)
    (fun j k => jump _ j (row_one.mpr k)) (fun j k => (jump _ j (row_two.mpr k)).symm)
    outU outW outV bridge
  have pad (i) (hi : i ≤ n) : J i=0 := by rw [val _ hi,init];simp
  have flat (i : ℕ) (hi : i<n+4) (k) : gap (V i) k=0 := by
    rcases (show i ≤ n ∨ i=n+1 ∨ i=n+2 ∨ i=n+3 by omega) with w|w|w|w
    · cases i with
      | zero =>
        obtain ⟨l,hl⟩ := dst k
        rw [send k l hl,three]
      | succ i =>
        by_cases a : k=H i
        · rw [a,right i (by omega),pad i (by omega)]
        by_cases z : k=H (i+1)
        · subst k;exact pad _ w
        exact interior _ w k a z
    · rw [w];exact one _
    · rw [w];exact two _
    rw [w];exact three _
  have const (i) (hi : i<n+4) : Uniform (V i) (V i 0) :=
    const_vec (fun j _ => (sub_eq_zero.mp (flat i hi j)).symm)
  have steps (i) (hi : i<n+3) : ∃ j : Fin m, atRow n d e i j := by
    rcases (show i ≤ n ∨ i=n+1 ∨ i=n+2 by omega) with u|u|u
    · exact ⟨_,(row_early u).mpr rfl⟩
    · rw [u];simp only [row_one];exact exists_line L.width h.low _
    rw [u];simp only [row_two];exact exists_line L.width h.low _
  have walk (i) (hi : i<n+4) : V i 0=V 0 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      obtain ⟨j,z⟩ := steps i (by omega)
      exact (const _ hi _).symm.trans ((join _ j z).1.symm.trans
        ((const i (by omega) _).trans (ih (by omega))))
  have uni (x : A) : F x=V 0 0 := by
    obtain ⟨i,hi,k,rfl⟩ := L.onto x
    exact (const i hi k).trans (walk _ hi)
  intro x y
  rw [uni x,uni y]

variable [Fintype A] [Fintype Q]

theorem build (fib : Fibers a π m) (w : Frame a B C G)
    (b : Cover a π B p) (c : Cover a π C q) (qp : q=p⁻¹)
    (hn : n+4=Fintype.card Q) (he : Even n)
    {u : Fin m} (hu : (B^(n+4)) 0=0+rung fib.size u)
    (hu' : count u=d+1) (lo : 3 ≤ d) (ho : Odd d)
    (h : Stripe a C r) : PermDecomp G 3 := by
  obtain ⟨L,tw,_,co⟩ := b.build fib hn (by omega) 0 hu
  have seam : p (L.col (n+3)) = L.col 0 := by
    rw [co,←Perm.mul_apply,←pow_succ',←co,L.same]
  obtain ⟨R,st,init⟩ := h.adjust (L.pos 0 (-1))
  have gate : Gate a π C R (L.col 0) (L.col (n+3)) := by
    refine ⟨st,L.col_step,fun x => ?_,fun e => ?_⟩
    · rw [c.proj,qp,←seam]
      exact (p.symm_apply_eq).symm
    have := L.inj _ _ (by omega) (by omega) e
    omega
  obtain ⟨law,div⟩ := count_law fib.width u
  rw [hu'] at law div
  have stop : ∃ e : Bool, ∀ j, line d (!e) j → ¬R (L.pos (n+3) j) := by
    by_cases z : R (L.pos (n+3) 0)
    · refine ⟨true,fun j hj => ?_⟩
      rw [L.progress,st.mul z]
      exact fun x => Bool.false_ne_true (hj.2.mp x)
    have ns : Stripe a C (fun x => ¬R x) :=
      ⟨fun x => not_congr (st.flip x),fun x => not_congr (st.flat x)⟩
    refine ⟨false,fun j hj => ?_⟩
    rw [L.progress]
    exact (ns.mul z _).mpr (hj.2.mpr rfl)
  obtain ⟨e,last⟩ := stop
  have plan : Plan L C R d e :=
    ⟨he,lo,Nat.le_of_dvd (NeZero.pos m) div,ho,tw.symm ▸ law,gate,init,last⟩
  have ht (x : A) : x+a+a≠x := by
    obtain ⟨i,hi,j,rfl⟩ := L.onto x
    rw [L.up,L.up]
    exact fun e => (three_ne L.width j).2.2 (L.rows _ e).symm
  exact exchange w b c (by omega) L.col_step ht _ _ _ _ plan.paid
    gate.paid plan.free plan.blue (gate.whole fib c) (plan.red c)

theorem directed (fib : Fibers a π m) (w : Frame a B C G)
    (b : Cover a π B p) (c : Cover a π C q) (qp : q=p⁻¹)
    (hn : n=Fintype.card Q) (h4 : 4 ≤ n) (he : Even n) (hm : 4 ≤ m)
    {u : Fin m} (hu : (B^n) 0=0+rung fib.size u) (eu : Even (count u))
    (h : Stripe a C r) : PermDecomp G 3 := by
  by_cases z : count u=2
  · exact joinChain fib w b c qp hn h4 he hm hu (.inl z) h
  have pos : 0<count u := Nat.pos_of_dvd_of_pos (count_law fib.width u).2 (NeZero.pos m)
  obtain ⟨k,rfl⟩ : ∃ k, n=k+4 := ⟨n-4,by omega⟩
  rw [Nat.even_iff] at he eu
  exact build fib w b c qp hn (Nat.even_iff.mpr (by omega)) hu
    (show count u=count u-1+1 by omega) (by omega) (Nat.odd_iff.mpr (by omega)) h

theorem parallel (fib : Fibers a π m) (w : Frame a B C G)
    (b : Cover a π B p) (c : Cover a π C q) (qp : p=q ∨ p=q⁻¹)
    (hn : n=Fintype.card Q) (h4 : 4 ≤ n) (he : Even n) (hm : Even m)
    {u v : Fin m} (hu : (B^n) 0=0+rung fib.size u) (hv : (C^n) 0=0+rung fib.size v)
    (eu : count u=1 ∨ Even (count u)) (ev : count v=1 ∨ Even (count v)) :
    PermDecomp G 3 := by
  have ha : 3 ≤ addOrderOf a := fib.size ▸ fib.width
  rcases eu with z|z
  · exact w.one c b (by omega) ha fib.eq (b.unit fib hn (b.orbit fib hn (by omega) 0 hu) z)
  rcases ev with y|y
  · exact w.swap.one b c (by omega) ha fib.eq (c.unit fib hn (c.orbit fib hn (by omega) 0 hv) y)
  have ve := even_iff_two_dvd.mpr ((even_iff_two_dvd.mp y).trans
    (((count_law fib.width v).1 v).mp (mem_zmultiples _)))
  obtain ⟨s,st⟩ := c.evenStripe fib hn h4 hm _ hv ve
  have h4m : 4 ≤ m := by have := fib.width;rw [Nat.even_iff] at hm;omega
  rcases qp with k|k
  · exact directed fib w.swap.rev.swap b c.inverse (by rw [k]) hn h4 he h4m hu z st.inverse
  exact directed fib w b c (by simp [k]) hn h4 he h4m hu z st

end Band
end LiftSix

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

end LiftSix

namespace LiftSix
open Equiv AddSubgroup HamDecomp SimpleGraph
variable {A Q : Type} [AddCommGroup A] [AddCommGroup Q] [Fintype Q]
    {a b c : A}

lemma five (sb : b≠-b) (sc : c≠-c) (sep : Separated b c) [Fintype A] :
    5 ≤ Fintype.card A := by
  classical
  have b0 : b≠0 := fun e => sb (by rw [e,neg_zero])
  have c0 : c≠0 := fun e => sc (by rw [e,neg_zero])
  have bc := sep.1
  have nc := sep.2
  have nb := sep.flip.2
  let T : Finset A := {0,b,-b,c,-c}
  have ct : T.card=5 := by
    unfold T
    rw [Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem,Finset.card_singleton]
    all_goals simp only [Finset.mem_insert,Finset.mem_singleton,neg_inj]; grind
  exact ct.symm.trans_le (Finset.card_le_univ T)

variable [Fintype A]

theorem doubleEven [DecidableEq A] (S : Finset A)
    (hv : (0:A) ∉ S ∧ (∀ s ∈ S, -s ∈ S) ∧ S.card = 6 ∧ closure (S : Set A) = ⊤)
    (ht : ∀ s ∈ S, s+s ≠ 0)
    (he : ∃ a ∈ S, Even (addOrderOf a) ∧ Even (zmultiples a).index ∧
      4 ≤ (zmultiples a).index ∧
      ((∃ k : ℕ, addOrderOf a=2^k) ∨ ∀ x ∈ S, x+x ∉ zmultiples a →
        (zmultiples a).index • x ∈ zmultiples (a+a) ∨ zmultiples x=⊤) ∧
      ((zmultiples a).index=4 ∨ ∀ x ∈ S, ∀ y ∈ S, x+x ∉ zmultiples a → y+y ∉ zmultiples a →
        y-x ∈ zmultiples a ∨ -y-x ∈ zmultiples a) ∧
      ∀ s ∈ S, s ≠ a → s ≠ -a → s+s ∉ zmultiples a) :
    HasHamiltonDecomp (addCayley (S : Set A)) 3 := by
  obtain ⟨hz,hs,hn,hg⟩ := hv
  obtain ⟨a,ha,ho,ev,hq,par,he,hi⟩ := he
  obtain ⟨b,c,h,ub,uc,eq⟩ := select ha hz hs hn hg ht hi
  rw [eq]
  apply (perm_iff _ _ (by have := Finset.card_le_univ S;omega)).mpr
  let K := zmultiples a
  let φ := QuotientAddGroup.mk' K
  let _ := Fintype.ofFinite (A ⧸ K)
  have sur : Function.Surjective φ := QuotientAddGroup.mk'_surjective K
  have hk : φ.ker = zmultiples a := QuotientAddGroup.ker_mk' K
  have card : (zmultiples a).index=Fintype.card (A ⧸ K) := by
    rw [AddSubgroup.index_eq_card,Nat.card_eq_fintype_card]
  rw [card] at hq he ev par
  have no {x : A} (hx : x+x ∉ zmultiples a) : φ x ≠ -φ x := by
    intro e
    apply hx
    rw [←hk,AddMonoidHom.mem_ker,map_add,←eq_neg_iff_add_eq_zero]
    exact e
  have hp : ¬Separated (φ b) (φ c) := by
    intro sep
    rcases he with he|he
    · have := five (no ub) (no uc) sep
      omega
    have hb : b ∈ S := by change b ∈ (S:Set A); rw [eq];simp
    have hc : c ∈ S := by change c ∈ (S:Set A); rw [eq];simp
    have f := kernel_eq hk
    rcases he _ hb _ hc ub uc with d|d
    · exact sep.1 ((f _ _).mpr d)
    exact sep.2 (by rw [←map_neg];exact (f _ _).mpr d)
  obtain ⟨hb,hc⟩ := proj_parallel (proj_gen sur hk h.top) hp
  apply h.large_parallel _ sur hk hb hc hp
  intro π B C p q G _ sur' ker b' c' qp eB eC dis adj
  subst B C
  let _ : NeZero (addOrderOf a) := ⟨(addOrderOf_pos a).ne'⟩
  have lo := HamFour.order_ge_three (mt neg_eq_iff_add_eq_zero.mp (ht a ha))
  have fib : Fibers a π (addOrderOf a) := ⟨lo,rfl,sur',ker⟩
  have fr : Frame a (Equiv.addRight b) (Equiv.addRight c) G := ⟨dis,adj⟩
  by_cases genb : zmultiples b=⊤
  · exact fr.one c' b' hq lo ker (right_cycle genb)
  by_cases genc : zmultiples c=⊤
  · exact fr.swap.one b' c' hq lo ker (right_cycle genc)
  obtain ⟨u,hu⟩ := b'.turn fib rfl 0
  obtain ⟨v,hv⟩ := c'.turn fib rfl 0
  have flag (x : A) (hx : x ∈ S) (nx : x+x∉zmultiples a) (ng : zmultiples x≠⊤)
      (w : Fin (addOrderOf a)) (t : (Equiv.addRight x ^ Fintype.card (A ⧸ K)) 0=0+rung fib.size w) :
      count w=1 ∨ Even (count w) := by
    rcases par with ⟨k,pk⟩|z
    · have div := (count_law lo w).2
      have div := dvd_trans div (dvd_of_eq pk)
      obtain ⟨l,_,e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp div
      rw [e]
      cases l
      · exact .inl (by simp)
      rw [pow_succ]
      exact .inr (even_two.mul_left _)
    rw [turn_right,zero_add] at t
    apply Or.inr
    apply (parity a fib.size lo ho w).mpr
    rw [←t]
    exact (z x hx nx).resolve_right ng
  have mb : b ∈ S := by change b ∈ (S:Set A); rw [eq];simp
  have mc : c ∈ S := by change c ∈ (S:Set A); rw [eq];simp
  exact Band.parallel fib fr b' c' qp rfl hq ev ho hu hv
    (flag _ mb ub genb _ hu) (flag _ mc uc genc _ hv)

end LiftSix
namespace LiftSix
open AddSubgroup HamDecomp SimpleGraph
variable {A : Type} [AddCommGroup A] [Fintype A]
theorem doubleCycle [DecidableEq A] (S : Finset A)
    (hv : (0:A) ∉ S ∧ (∀ s ∈ S, -s ∈ S) ∧ S.card = 6 ∧ closure (S : Set A) = ⊤)
    (ht : ∀ s ∈ S, s+s ≠ 0)
    (he : ∃ a ∈ S, addOrderOf a=4 ∧ Even (zmultiples a).index ∧ 16 ≤ Fintype.card A ∧
      (Fintype.card A=16 ∨ ∀ x ∈ S, ∀ y ∈ S, x+x ∉ zmultiples a → y+y ∉ zmultiples a →
        y-x ∈ zmultiples a ∨ -y-x ∈ zmultiples a) ∧
      ∀ s ∈ S, s ≠ a → s ≠ -a → s+s ∉ zmultiples a) :
    HasHamiltonDecomp (addCayley (S : Set A)) 3 := by
  obtain ⟨a,ha,ho,ev,hq,he,hi⟩ := he
  have size : (zmultiples a).index * 4=Fintype.card A := by
    rw [←ho,←Nat.card_zmultiples,(zmultiples a).index_mul_card,Nat.card_eq_fintype_card]
  apply doubleEven S hv ht
  refine ⟨a,ha,by rw [ho];decide,ev,by omega,.inl ⟨2,ho⟩,?_,hi⟩
  rcases he with he|he
  · exact .inl (by omega)
  exact .inr he
end LiftSix
end ChainCase
