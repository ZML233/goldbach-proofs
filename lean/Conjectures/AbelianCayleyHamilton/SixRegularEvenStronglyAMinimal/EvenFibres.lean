import Mathlib
import Conjectures.AbelianCayleyHamilton.FourRegularComplete
namespace EvenCase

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
    (hb : zmultiples (π b) = ⊤) (hc : zmultiples (π c) = ⊤) : SixResult a b c := by
  refine large π (Equiv.addRight b) (Equiv.addRight c)
    (Equiv.addRight (π b)) (Equiv.addRight (π c)) _ rfl hs
    (kernel_eq hk) ⟨right_cycle hb,fun x => map_add π x b,fun x => add_right_comm x a b⟩
    ⟨right_cycle hc,fun x => map_add π x c,fun x => add_right_comm x a c⟩ ?_ ?_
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

omit [Fintype A] in
lemma Gen.large_four (h : Gen a b c) (large : LiftGoal a b c Q)
    (hs : Function.Surjective π) (hk : π.ker = zmultiples a)
    (sb : π b ≠ -π b) (sc : π c ≠ -π c) (hd : Separated (π b) (π c)) :
    SixResult a b c := by
  classical
  have hb : π b ≠ 0 := fun e => sb (by rw [e,neg_zero])
  have hc : π c ≠ 0 := fun e => sc (by rw [e,neg_zero])
  have span := gen_span (proj_gen hs hk h.top)
  obtain ⟨p,cy,adj,apart,cov⟩ := HamTorus.solveFour span
    (HamFour.order_ge_three sb.symm) (HamFour.order_ge_three sc.symm) hd.1 hd.2
  let S : Finset A := {b,-b,c,-c}
  have co : (S : Set A) = {b,-b,c,-c} := by simp [S]
  have img : π '' (S : Set A) = {π b,-π b,π c,-π c} := by simp [co]
  have rep (i) (y) : ∃ z ∈ S, π z=p i y-y := by
    have m := (four_adj_diff hb hc y _).mp (adj i y)
    rw [← img] at m
    exact m
  choose step hm he using rep
  let B := fun i => lifted π (p i) (step i) (he i)
  have formula (i) (x) : B i x = x + step i (π x) := rfl
  have proj (i) (x) : π (B i x) = p i (π x) := lift_proj π (p i) (step i) (he i) x
  have ha : π a = 0 := AddMonoidHom.mem_ker.mp (by rw [hk]; exact mem_zmultiples _)
  have cover (i : Fin 2) : Cover a π (B i) (p i) := by
    refine ⟨cy i,proj i,?_⟩
    intro x
    rw [formula,formula,map_add,ha,add_zero,add_right_comm]
  have hneg (s) (m : s ∈ S) : -s ∈ S := by
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at m ⊢
    rcases m with rfl|rfl|rfl|rfl <;> simp
  have hnz (s) (m : s ∈ S) : π s ≠ 0 := by
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl <;> simp [hb,hc]
  have hinj : Set.InjOn π (S : Set A) := by
    intro s ms t mt e
    rw [co] at ms mt
    have bc := hd.1
    have bn := hd.2
    have nb := hd.flip.2
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ms mt
    rcases ms with rfl|rfl|rfl|rfl <;> rcases mt with rfl|rfl|rfl|rfl <;>
      (try simp only [map_neg,neg_inj] at e) <;> grind
  rw [← img] at cov
  have edge := lift_coverage π S hneg hnz hinj p step hm he cov
  have badj (i) (x) : (addCayley ({b,-b,c,-c} : Set A)).Adj x (B i x) := by
    rw [four_adj_diff h.b0 h.c0,formula,add_sub_cancel_left,← co]
    exact hm i _
  rw [co] at edge
  have sep (x : A) : B 0 x ≠ B 1 x ∧ B 0 x ≠ (B 1)⁻¹ x := by
    have d := apart 1 0 (by decide) (π x)
    constructor
    · intro e
      exact d.1 (by rw [← proj,← proj,e])
    · intro e
      apply d.2
      have r : B 1 (B 0 x) = x := by rw [e]; simp
      apply (p 1).injective
      rw [← proj,← proj,r]
      simp
  refine large π (B 0) (B 1) (p 0) (p 1) _ rfl hs
    (kernel_eq hk) (cover 0) (cover 1) sep ?_
  intro x y
  rw [insert_adj h.a0,adjacent_cover B badj edge]
  simp only [Fin.exists_fin_two]
  tauto

lemma reduce (h : Gen a b c)
    (lift : ∀ [Fintype (A ⧸ zmultiples a)], LiftGoal a b c (A ⧸ zmultiples a))
    (ub : b+b ∉ zmultiples a) (uc : c+c ∉ zmultiples a) : SixResult a b c := by
  let K := zmultiples a
  let φ := QuotientAddGroup.mk' K
  let _ := Fintype.ofFinite (A ⧸ K)
  have hs : Function.Surjective φ := QuotientAddGroup.mk'_surjective K
  have hk : φ.ker = zmultiples a := QuotientAddGroup.ker_mk' K
  have nonself {x} (h : x+x ∉ zmultiples a) : φ x ≠ -φ x := by
    intro e
    apply h
    rw [← hk,AddMonoidHom.mem_ker,map_add,←eq_neg_iff_add_eq_zero]
    exact e
  by_cases d : Separated (φ b) (φ c)
  · exact h.large_four lift hs hk (nonself ub) (nonself uc) d
  obtain ⟨hb,hc⟩ := proj_parallel (proj_gen hs hk h.top) d
  exact h.large_parallel lift hs hk hb hc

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
  zero : s 0
  flip : ∀ x, s (x+a) ↔ ¬ s x
  flat : ∀ x, s (B x) ↔ s x

variable {s r : A → Prop} {X Y : Q}

lemma Stripe.mul (h : Stripe a B s) {x : A} (hx : s x) (k : ℕ) : s (x+k • a) ↔ Even k := by
  induction k with
  | zero => simp [hx]
  | succ k ih =>
    rw [succ_nsmul,←add_assoc,h.flip,ih,Nat.even_iff,Nat.even_iff]
    omega

lemma Stripe.agree (b : Stripe a B s) (c : Stripe a C r) (f : Fibers a π m)
    (x : A) (e : π x = π 0) : s x ↔ r x := by
  obtain ⟨j,hj⟩ := f.reach _ _ e.symm
  rw [←hj,show rung f.size j = j.val • a from rfl,b.mul b.zero,c.mul c.zero]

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

def active (n t i : ℕ) := 0 < i ∧ i ≠ t ∧ i+1 < n
def rank (t i : ℕ) := if i<t then i else i-1
def level (t i : ℕ) : Fin m := if Even (rank t i) then 0 else 1
def mark (L : Board a π B n m) (t : ℕ) (x : A) :=
  ∃ i, active n t i ∧ x=L.pos i (level t i)

structure Layout (L : Board a π B n m) (C : Perm A) (s r : A → Prop) (t : ℕ) : Prop where
  odd : Odd n
  five : 5 ≤ n
  pos : 0 < t
  lt : t+1 < n
  left : Gate a π B s (L.col (n-1)) (L.col 0)
  right : Gate a π C r (L.col 0) (L.col t)
  origin : L.pos 0 0 = 0
  align : ∀ x, π x=L.col 0 → (s x ↔ r x)
  sign : t=1 ∨ (r (L.pos t 0) ↔ Even t)

variable {t : ℕ} {L : Board a π B n m}

lemma rank_alternate (hm : 3 ≤ m) {i : ℕ} (hi : active n t i) (hj : active n t (i+1)) :
    level (m:=m) t i ≠ level t (i+1) := by
  have e : rank t (i+1) = rank t i+1 := by
    unfold active at hi hj
    unfold rank
    split_ifs <;> omega
  have ne : (0:Fin m) ≠ 1 := by simpa using (three_ne hm 0).1
  simp only [level,e,Nat.even_iff]
  split_ifs <;> first | exact ne | exact ne.symm | omega

lemma Layout.rows (h : Layout L C s r t) (i : ℕ) (j : Fin m) :
    s (L.pos i j) ↔ Even j.val := by
  have p : s (L.pos i 0) := by
    induction i with
    | zero => rw [h.origin]; exact h.left.strip.zero
    | succ i ih => rw [←L.along,h.left.strip.flat]; exact ih
  rw [L.progress,h.left.strip.mul p]

lemma Layout.marks (h : Layout L C s r t) {i : ℕ} (hi : active n t i) :
    ¬bar π s (L.col (n-1)) (L.col 0) (L.pos i (level t i)) ∧
    ¬bar π s (L.col (n-1)) (L.col 0) (L.pos (i+1) (level t i)) ∧
    ¬bar π r (L.col 0) (L.col t) (L.pos i (level t i)) ∧
    ¬bar π r (L.col 0) (L.col t) (L.pos (i+1) (level t i)) := by
  obtain ⟨a1,a2,a3⟩ := hi
  have h0 (k : ℕ) (hk : 0<k) (hkn : k<n) : L.col k ≠ L.col 0 :=
    fun e => hk.ne' (L.inj _ _ hkn (by omega) e)
  have e : L.col i ≠ L.col (n-1) := fun e => by
    have := L.inj _ _ (by omega) (by omega) e; omega
  have z : L.col i ≠ L.col t := fun e => a2 (L.inj _ _ (by omega) (by have := h.lt; omega) e)
  simp only [bar,L.proj,h0 i a1 (by omega),h0 (i+1) (by omega) a3,e,z,false_and,or_false,false_or,
    not_false_eq_true,true_and]
  constructor
  · rintro ⟨hx,hh⟩
    have eq := L.inj _ _ a3 (by omega) hx
    have ho := Nat.odd_iff.mp h.odd
    have := h.lt
    have he : Even (rank t i) := by rw [Nat.even_iff,rank]; split <;> omega
    simp [level,he,h.rows] at hh
  · rintro ⟨hx,hh⟩
    have hlt := h.lt
    have eq := L.inj _ _ a3 (by omega) hx
    have et := h.sign.resolve_left (by omega)
    have lt : i<t := by omega
    rw [eq,level,rank,ite_eq_left lt] at hh
    by_cases he : Even i
    · have hn : ¬Even t := by rw [Nat.even_iff] at he ⊢; omega
      rw [ite_eq_left he,et] at hh
      exact hn hh
    · have hn : Even t := by rw [Nat.even_iff] at he ⊢; omega
      rw [ite_eq_right he,show (1:Fin m)=0+1 by simp,←L.up,h.right.strip.flip,et] at hh
      exact hh hn

def toss (L : Board a π B n m) (t : ℕ) :=
  lost a (fun x => π x=L.col (n-1)) (mark L t)
def takeB (L : Board a π B n m) (s : A → Prop) (t : ℕ) :=
  used B (bar π s (L.col (n-1)) (L.col 0)) (mark L t)

lemma marked {i : ℕ} (hi : i<n) {j : Fin m} :
    mark L t (L.pos i j) ↔ active n t i ∧ j=level t i := by
  constructor
  · rintro ⟨k,hk,e⟩
    obtain ⟨rfl,r⟩ := L.exact hi (by unfold active at hk; omega) e
    exact ⟨hk,r⟩
  exact fun ⟨h,e⟩ => ⟨i,h,congrArg (L.pos _) e⟩

lemma Layout.paid (h : Layout L C s r t) : Paid a B (toss L t) (takeB L s t) := by
  apply add_marks h.left.paid L.comm
  · rintro _ ⟨i,hi,rfl⟩
    have z := hi.2.2
    have e : L.col i ≠ L.col (n-1) := fun e => by
      have := L.inj _ _ (by omega) (by omega) e; omega
    rw [L.up,L.proj,L.proj,marked (by omega)]
    exact ⟨e,e,fun q => (three_ne L.width _).1 q.2.symm⟩
  · rintro _ ⟨i,hi,rfl⟩
    obtain ⟨l,k,_⟩ := h.marks hi
    rw [L.along,marked hi.2.2]
    exact ⟨l,k,fun z => rank_alternate L.width hi z.1 z.2⟩

lemma Layout.dis (h : Layout L C s r t) (x) (hx : takeB L s t x) :
    ¬bar π r (L.col 0) (L.col t) x := by
  rcases hx with (⟨hx,hs⟩|⟨hx,hs⟩)|⟨i,hi,rfl⟩|⟨i,hi,e⟩
  · have ht := h.lt
    have ne : L.col (n-1) ≠ L.col t := fun e => by
      have := L.inj _ _ (by omega) (by omega) e; omega
    simp [bar,hx,ne,h.left.diff]
  · simp [bar,hx,h.right.diff,(h.align x hx).mp hs]
  · exact (h.marks hi).2.2.1
  · have e := B.symm_apply_eq.mp e
    rw [e,L.along]
    exact (h.marks hi).2.2.2

lemma toss_at {i : ℕ} (hi : i+1<n) {j : Fin m} :
    toss L t (L.pos i j) ↔ active n t i ∧ (j=level t i ∨ j=level t i+1) := by
  have e : L.col i ≠ L.col (n-1) := fun e => by
    have := L.inj _ _ (by omega) (by omega) e; omega
  rw [toss,lost,L.proj,L.prev,marked (by omega),marked (by omega),sub_eq_iff_eq_add]
  tauto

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

lemma cap_end (hm : 3 ≤ m) {X Y : Vec m} (h : Cap 0 X Y)
    (x : ∀ j : Fin m, Even j.val → X j=X (j+1))
    (y : ∀ j : Fin m, Odd j.val → Y j=Y (j+1))
    (h1 : X 1 = X (1+1)) :
    Uniform X (Y 0) ∧ Uniform Y (Y 0) := by
  have one : (1:Fin m).val=1 := by rw [Fin.val_one',Nat.mod_eq_of_lt (by omega)]
  have e (j : Fin m) (hj : 1<j.val) : X j=Y j := by
    apply h.straight
    · intro e; rw [e,Fin.val_zero] at hj; omega
    · intro e; rw [e,zero_add,one] at hj; omega
  have constant : Uniform Y (Y 0) := by
    apply const_vec
    intro j hj
    rcases Nat.even_or_odd j.val with a|a
    · by_cases z : j=0
      · subst j; exact h.right
      have g : 1 < j.val := by have := Fin.pos_iff_ne_zero.mpr z; rw [Nat.even_iff] at a; omega
      rw [←e _ g,←e (j+1) (by rw [Fin.val_add,one,Nat.mod_eq_of_lt hj]; omega),x j a]
    exact y j a
  refine ⟨?_,constant⟩
  have two : (1+1 : Fin m).val = 2 := by rw [Fin.val_add,one,Nat.mod_eq_of_lt (by omega)]
  have b : X 1=Y 0 := h1.trans ((e _ (by omega)).trans (constant _))
  intro j
  by_cases z : 1 < j.val
  · exact (e j z).trans (constant _)
  rcases (show j=0 ∨ j=1 from by
    rcases (show j.val=0 ∨ j.val=1 from by omega) with k|k
    · exact Or.inl (Fin.ext k)
    exact Or.inr (Fin.ext (k.trans one.symm))) with rfl|rfl
  · simpa using h.left.trans (show X (0+1)=Y 0 by simpa)
  exact b

def skip (t i : ℕ) := if i<t then i else i+1
def band (i : ℕ) : ℤ := if Even i then 0 else 1

lemma Layout.blue (h : Layout L C s r t) : Whole a B (toss L t) (takeB L s t) := by
  intro F stay turn
  have t0 := h.pos
  have tn := h.lt
  have nn := h.five
  have on := Nat.odd_iff.mp h.odd
  let V (i : ℕ) (j : Fin m) := F (L.pos i j)
  let W (i : ℕ) := V (skip t i)
  have w0 : W 0=V 0 := by simp [W,skip,t0]
  have wn : W (n-3+1)=V (n-1) := by
    simp only [W,skip,ite_eq_right (show ¬n-3+1<t by omega),show n-3+1+1=n-1 by omega]
  have straight (i) (hi : i+1<n) (j) (hj : ¬(active n t i ∧
      (j=level t i ∨ j=level t i + (1:Fin m)))) : V i j=V (i+1) j := by
    unfold V
    rw [←L.along]
    apply stay
    rwa [toss_at hi]
  have gap (i) (hi : i=0 ∨ i=t) : V i=V (i+1) := by
    funext j
    apply straight i (by omega)
    unfold active
    omega
  have next (k) (hk : k+1<n) : W (k+1)=V (skip t k+1) := by
    unfold W skip
    split_ifs <;> try first | rfl | omega
    have kt : k+1=t := by omega
    exact (gap _ (.inr kt)).symm
  have w1 : W 1=W 0 := by
    rw [next 0 (by omega),w0,show skip t 0=0 by simp [skip,t0],gap 0 (.inl rfl)]
  have xl (j : Fin m) (hj : Even j.val) : W 0 j=W 0 (j+1) := by
    rw [w0]
    unfold V
    rw [←L.up]
    exact turn _ (.inl (.inr ⟨L.proj _ _,(h.rows _ _).mpr hj⟩))
  have yr (j : Fin m) (hj : Odd j.val) : W (n-3+1) j=W (n-3+1) (j+1) := by
    rw [wn]
    unfold V
    rw [←L.up]
    exact turn _ (.inl (.inl ⟨L.proj _ _,fun k => Nat.not_even_iff_odd.mpr hj ((h.rows _ _).mp k)⟩))
  have caps (k) (hk : k≤n-3) : Cap (band k : Fin m) (W k) (W (k+1)) := by
    by_cases z : k=0
    · subst k
      have e := xl 0 (by simp)
      rw [w1,show (band 0 : Fin m)=0 by simp [band]]
      exact ⟨e,e,fun _ _ _ => rfl⟩
    have act : active n t (skip t k) := by unfold active skip; split <;> omega
    have rk : rank t (skip t k) = k := by unfold rank skip; split_ifs <;> omega
    have lev : (band k : Fin m)=level t (skip t k) := by
      simp [band,level,rk,apply_ite (Int.cast : ℤ → Fin m)]
    have ma : mark L t (L.pos (skip t k) (level t (skip t k))) := ⟨_,act,rfl⟩
    rw [next k (by omega),lev]
    refine ⟨?_,?_,fun j e w => straight _ act.2.2 j (by tauto)⟩
    · unfold W V
      rw [←L.up]
      exact turn _ (.inr (.inl ma))
    · unfold V
      rw [←L.up,←L.along]
      exact turn _ (.inr (.inr (by simpa)))
  have endb : band (n-3)=band 0 := by
    have e : Even (n-3) := Nat.even_iff.mpr (by omega)
    simp [band,e]
  have adjacent (i) (_ : i<n-3) : band (i+1)=band i+1 ∨ band i=band (i+1)+1 := by
    unfold band
    simp only [Nat.even_iff]
    split_ifs <;> omega
  obtain ⟨first,back⟩ := trace_close L.width (n-3) band W endb adjacent caps
  rw [show (band 0 : Fin m)=0 by simp [band]] at first
  have xx := (caps 1 (by omega)).left
  rw [show (band 1 : Fin m)=1 by simp [band],w1] at xx
  obtain ⟨a1,b1⟩ := cap_end L.width first xl yr xx
  have all := back _ a1 b1
  have const (x : A) : F x=W (n-3+1) 0 := by
    obtain ⟨i,hi,j,rfl⟩ := L.onto x
    change V i j=_
    rcases lt_trichotomy i t with u|u|u
    · simpa [W,skip,u] using (show W i j=W (n-3+1) 0 from all i (by omega) j)
    · subst i
      rw [gap t (.inr rfl)]
      have z := all t (by omega) j
      unfold W at z
      rw [show skip t t=t+1 by simp [skip]] at z
      exact z
    · have e : skip t (i-1)=i := by unfold skip; split <;> omega
      rw [←e]
      exact all _ (by omega) j
  intro x y
  rw [const x,const y]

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

lemma Layout.red (h : Layout L C s r t) (fib : Fibers a π m) (c : Cover a π C q)
    (F : A → ℤ)
    (stay : ∀ x, ¬takeB L s t x → ¬bar π r (L.col 0) (L.col t) x → F x=F (x+a))
    (bl : ∀ x, toss L t x → F x=F (B x)) (gr : ∀ x, π x=L.col 0 → F x=F (C x)) :
    ∀ x y, F x=F y := by
  have t0 := h.pos
  have tn := h.lt
  have nn := h.five
  have bv (x : A) (hx : π x=L.col (n-1)) : F x=F (B x) := bl _ (.inl hx)
  have both (x : A) (hx : mark L t x) : F x=F (B x) ∧ F (x+a)=F (B x+a) := by
    refine ⟨bl _ (.inr (.inl hx)),?_⟩
    rw [←L.comm]
    exact bl _ (.inr (.inr (by simpa)))
  have locate (i) (hi : i<n) (x) (e : π x=L.col i) : ∃ j, x=L.pos i j := by
    obtain ⟨k,hk,j,rfl⟩ := L.onto x
    rw [L.proj] at e
    rw [L.inj _ _ hk hi e]
    exact ⟨j,rfl⟩
  have inward (i : ℕ) (hi : i<n) :
      ∀ x, π x=L.col i → ¬bar π s (L.col (n-1)) (L.col 0) x →
        ¬bar π r (L.col 0) (L.col t) x → F x=F (x+a) := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      have step (x : A) (e : π x=L.col i) (u : ¬bar π s (L.col (n-1)) (L.col 0) x)
          (v : ¬bar π r (L.col 0) (L.col t) x) (w : ¬mark L t x) : F x=F (x+a) := by
        by_cases mk : mark L t (B⁻¹ x)
        · obtain ⟨l,k⟩ := both _ mk
          simp at l k
          obtain ⟨j,hj,ej⟩ := mk
          have eq : x=B (L.pos j (level t j)) := B.symm_apply_eq.mp ej
          rw [eq,L.along,L.proj] at e
          have lt : j < i := by have := L.inj _ _ hj.2.2 hi e; omega
          change B.symm x = _ at ej
          rw [←l,←k,ej]
          exact ih _ lt (by omega) _ (L.proj _ _) (h.marks hj).1 (h.marks hj).2.2.1
        exact stay x (by unfold takeB used; tauto) v
      intro x e u v
      by_cases act : active n t i
      · obtain ⟨j,rfl⟩ := locate i hi x e
        obtain ⟨i0,it,i1⟩ := act
        have a0 : L.col i ≠ L.col 0 := fun w => by have := L.inj _ _ hi (by omega) w; omega
        have a1 : L.col i ≠ L.col (n-1) := fun w => by have := L.inj _ _ hi (by omega) w; omega
        have at' : L.col i ≠ L.col t := fun w => it (L.inj _ _ hi (by omega) w)
        rw [L.up]
        apply no_one_jump (fun j => F (L.pos i j)) (level t i) _ j
        intro k hk
        rw [←L.up]
        exact step _ (L.proj _ _) (by simp [bar,L.proj,a0,a1]) (by simp [bar,L.proj,a0,at'])
          (fun hm => hk ((marked hi).mp hm).2)
      apply step x e u v
      obtain ⟨j,rfl⟩ := locate i hi x e
      exact fun hm => act ((marked hi).mp hm).1
  have last (x : A) (e : π x=L.col (n-1)) (sx : s x) : F x=F (x+a) := by
    have ne : L.col (n-1) ≠ L.col t := fun w => by
      have := L.inj _ _ (by omega) (by omega) w; omega
    exact inward _ (by omega) x e (by simp [bar,e,h.left.diff,sx]) (by simp [bar,e,h.left.diff,ne])
  have mid (x : A) (e : π x=L.col t) (rx : ¬r x) : F x=F (x+a) := by
    have ne : L.col t ≠ L.col (n-1) := fun w => by
      have := L.inj _ _ (by omega) (by omega) w; omega
    exact inward _ (by omega) x e (by simp [bar,e,h.right.diff.symm,ne]) (by simp [bar,e,h.right.diff.symm,rx])
  have zero (x : A) (e : π x=L.col 0) : F x=F (x+a) := by
    by_cases sx : s x
    · have be : π (B⁻¹ x)=L.col (n-1) := (h.left.step _).mpr (by simpa)
      have le := last _ be ((h.left.strip.flat _).mp (by simpa))
      have me := bv (B⁻¹ x+a) ((L.col_step _).trans be)
      rw [L.comm] at me
      have qe := bv _ be
      simp at me qe
      exact qe.symm.trans (le.trans me)
    have se : ¬r (C x) := by rw [h.right.strip.flat,←h.align _ e]; exact sx
    rw [gr x e,gr (x+a) ((L.col_step _).trans e),c.step]
    exact mid _ ((h.right.step _).mp e) se
  have flat (x : A) : F x=F (x+a) := by
    by_cases hx : π x=L.col 0
    · exact zero x hx
    by_cases lx : π x=L.col (n-1)
    · have hx' := (h.left.step x).mp lx
      rw [bv x lx,bv _ ((L.col_step x).trans lx),L.comm]
      exact zero _ hx'
    by_cases mx : π x=L.col t
    · have hx' : π (C⁻¹ x)=L.col 0 := (h.right.step _).mpr (by simpa)
      have le := zero _ hx'
      have me := gr (C⁻¹ x+a) ((L.col_step _).trans hx')
      rw [c.step] at me
      have qe := gr _ hx'
      simp at me qe
      exact qe.symm.trans (le.trans me)
    obtain ⟨i,hi,j,rfl⟩ := L.onto x
    exact inward i hi _ (L.proj _ _) (by simp [bar,hx,lx]) (by simp [bar,hx,mx])
  have col (i : ℕ) (j : Fin m) : F (L.pos i j)=F (L.pos i 0) :=
    fib.uniform flat (by rw [L.proj,L.proj])
  have seq (i : ℕ) (hi : 0 < i) (hn : i+1<n) (ne : i≠t) : F (L.pos i 0)=F (L.pos (i+1) 0) := by
    have e := (both _ ⟨i,⟨hi,ne,hn⟩,rfl⟩).1
    rw [L.along,col i,col (i+1)] at e
    exact e
  have path (i : ℕ) (hi : i<n) : F (L.pos i 0)=F (L.pos 0 0) := by
    have hl : i ≤ n := hi.le
    induction hl using Nat.decreasingInduction with
    | self => omega
    | of_succ i hi' ih =>
      by_cases e : i=0
      · rw [e]
      by_cases k : i=t
      · subst i
        rw [gr _ (L.proj _ _)]
        exact fib.uniform flat ((L.proj t 0).trans ((h.right.step _).mp (L.proj _ _)).symm)
      by_cases z : i+1=n
      · have ne : π (L.pos i 0)=L.col (n-1) := by rw [L.proj,show i=n-1 by omega]
        rw [bv _ ne]
        exact fib.uniform flat (((h.left.step _).mp ne).trans (L.proj _ _).symm)
      exact (seq i (by omega) (by omega) k).trans (ih (by omega))
  have all (x) : F x=F (L.pos 0 0) := by
    obtain ⟨i,hi,j,rfl⟩ := L.onto x
    rw [col,path i hi]
  intro x y
  rw [all x,all y]

lemma Stripe.inverse (h : Stripe a B s) : Stripe a B⁻¹ s :=
  ⟨h.zero,h.flip,fun x => by simpa using (h.flat (B⁻¹ x)).symm⟩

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

lemma Layout.solve (h : Layout L C s r t) (fib : Fibers a π m)
    (w : Frame a B C G) (b : Cover a π B p) (c : Cover a π C q)
    (hn : n = Fintype.card Q) : PermDecomp G 3 := by
  have := h.five
  have ht (x : A) : x+a+a ≠ x := by
    obtain ⟨i,hi,j,rfl⟩ := L.onto x
    rw [L.up,L.up]
    exact fun e => (three_ne L.width j).2.2 (L.rows _ e).symm
  exact exchange w b c (by omega) L.col_step ht _ _ _ _ h.paid h.right.paid h.dis h.blue
    (h.right.whole fib c) (h.red fib c)

lemma directed (fib : Fibers a π m) (w : Frame a B C G)
    (b : Cover a π B p) (c : Cover a π C q)
    (sb : Stripe a B s) (sc : Stripe a C r)
    (hn : n = Fintype.card Q) (hn5 : 5 ≤ n) (ho : Odd n)
    (ht : 0 < t) (htn : t+1<n) (et : (p^t) (π 0) = q (π 0))
    (rt : t=1 ∨ (r ((B^t) 0) ↔ Even t)) : PermDecomp G 3 := by
  obtain ⟨u,hu⟩ := b.turn fib hn 0
  obtain ⟨L,_,po,co⟩ := b.build fib hn (by omega) 0 hu
  have o : L.col 0=π 0 := by simp [co]
  have stop : L.col t=q (L.col 0) := by rw [o,co,et]
  have seam : p (L.col (n-1)) = L.col 0 := by
    rw [co,←Perm.mul_apply,←pow_succ',Nat.sub_add_cancel (by omega),←co,L.same]
  have l : Gate a π B s (L.col (n-1)) (L.col 0) := by
    refine ⟨sb,L.col_step,fun x => ?_,fun e => ?_⟩
    · rw [b.proj,←seam,p.injective.eq_iff]
    have := L.inj _ _ (by omega) (by omega) e
    omega
  have rr : Gate a π C r (L.col 0) (L.col t) := by
    refine ⟨sc,L.col_step,fun x => ?_,fun e => ?_⟩
    · rw [c.proj,stop,q.injective.eq_iff]
    have := L.inj _ _ (by omega) (by omega) e
    omega
  have h : Layout L C s r t := ⟨ho,hn5,ht,htn,l,rr,by simp [po],
    fun x he => sb.agree sc fib x (he.trans o),by simpa [po]⟩
  exact h.solve fib w b c hn

theorem striped (fib : Fibers a π m) (w : Frame a B C G)
    (b : Cover a π B p) (c : Cover a π C q)
    (sb : Stripe a B s) (sc : Stripe a C r)
    (hn : n = Fintype.card Q) (hn5 : 5 ≤ n) (ho : Odd n) : PermDecomp G 3 := by
  obtain ⟨i,hi,e⟩ := (circ b.cyc).exists_pow_eq (mem_univ (π 0)) (mem_univ (q (π 0)))
  rw [Finset.card_univ,←hn] at hi
  have hn0 : 0 < i := by
    by_contra! ne
    have hz : i=0 := by omega
    rw [hz,pow_zero,Perm.one_apply,←c.proj] at e
    exact (c.fresh (by omega) 0).1 e.symm
  by_cases d : i+1<n ∧ (i=1 ∨ (r ((B^i) 0) ↔ Even i))
  · exact directed fib w b c sb sc hn hn5 ho hn0 d.1 e d.2
  have lo : 1 < i := by
    by_contra! w
    exact d ⟨by omega,.inl (by omega)⟩
  have rev : (p⁻¹^(n-i)) (π 0) = q (π 0) := by
    apply (p^(n-i)).injective
    rw [inv_pow,←e,←Perm.mul_apply (p^(n-i)) (p^i),←pow_add,Nat.sub_add_cancel hi.le]
    have eq : (p^n) (π 0)=π 0 := by
      rw [hn,←Finset.card_univ,(circ b.cyc).pow_card_apply (mem_univ _)]
    simp [eq]
  apply directed fib w.rev b.inverse c sb.inverse sc hn hn5 ho (by omega) (by omega) rev
  by_cases h : n-i=1
  · exact .inl h
  right
  have re : π ((B⁻¹^(n-i)) 0)=π ((B^i) 0) := by rw [b.inverse.project,b.project,e,rev]
  rw [sb.compare sc fib re ((sb.inverse.move 0 _).mpr sb.zero) ((sb.move 0 _).mpr sb.zero)]
  have odd := Nat.odd_iff.mp ho
  push Not at d
  have ne := d (by omega)
  have par : Even (n-i) ↔ ¬ Even i := by rw [Nat.even_iff,Nat.even_iff]; omega
  rw [par]
  rw [Nat.not_even_iff_odd]
  have := Nat.even_or_odd i
  have : ¬ Even i ↔ Odd i := Nat.not_even_iff_odd
  tauto
omit [NeZero m] [Fintype A] [Fintype Q] in
lemma even_fin_add {u v : Fin m} (h : Even m) : Even (u+v).val ↔ (Even u.val ↔ Even v.val) := by
  rw [Fin.val_add]
  have e := Nat.mod_add_div (u.val+v.val) m
  have he : Even (m*((u.val+v.val)/m)) := h.mul_right _
  rw [Nat.even_iff] at h he ⊢
  rw [Nat.even_iff,Nat.even_iff]
  omega

omit [Fintype A] in
lemma Cover.stripe (fib : Fibers a π m) (b : Cover a π B p)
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
  refine ⟨s,⟨⟨0,by omega,0,by simp [po],by simp⟩,?_,?_⟩⟩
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


omit [Fintype A] in
theorem Cover.dichotomy (b : Cover a π B p) (f : Fibers a π m) (hn : n=Fintype.card Q)
    (hn5 : 5 ≤ n) (hm : Even m) :
    B.IsCycleOn Set.univ ∨ (∃ s, Stripe a B s) ∨
    ∃ u : Fin m, (B^n) 0 = 0 + rung f.size u ∧ Odd (count u) ∧ 3 ≤ count u ∧ count u ∣ m := by
  obtain ⟨u,hu⟩ := b.turn f hn 0
  have orb := b.orbit f hn (by omega) 0 hu
  by_cases hc : count u=1
  · exact .inl (b.unit f hn orb hc)
  obtain ⟨law,hdiv⟩ := count_law f.width u
  right
  rcases Nat.even_or_odd (count u) with e|o
  · left
    apply b.stripe f hn hn5 hm u hu
    exact even_iff_two_dvd.mpr ((even_iff_two_dvd.mp e).trans ((law u).mp (mem_zmultiples _)))
  exact .inr ⟨u,hu,o,by rw [Nat.odd_iff] at o;omega,hdiv⟩

omit [Fintype A] in
lemma Cover.power (b : Cover a π B p) (f : Fibers a π m) (hn : n=Fintype.card Q)
    (hn5 : 5 ≤ n) {k : ℕ} (hm : m=2^k) :
    B.IsCycleOn Set.univ ∨ ∃ s, Stripe a B s := by
  have ev : ∀ l : ℕ, 3 ≤ 2^l → Even (2^l : ℕ) := by
    rintro (_|l) hi
    · simp at hi
    rw [pow_succ]
    exact even_two.mul_left _
  have em : Even m := by rw [hm];exact ev k (hm ▸ f.width)
  rcases b.dichotomy f hn hn5 em with c|s|⟨u,_,o,h,d⟩
  · exact .inl c
  · exact .inr s
  have d := dvd_trans d (dvd_of_eq hm)
  obtain ⟨l,_,e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp d
  rw [e] at o h
  exact (Nat.not_even_iff_odd.mpr o (ev _ h)).elim

theorem power_two (f : Fibers a π m) (w : Frame a B C G)
    (b : Cover a π B p) (c : Cover a π C q)
    (hn : n=Fintype.card Q) (hn5 : 5 ≤ n) (ho : Odd n) {k : ℕ} (hm : m=2^k) :
    PermDecomp G 3 := by
  have ha : 3 ≤ addOrderOf a := f.size ▸ f.width
  rcases b.power f hn hn5 hm with l|⟨s,ls⟩
  · exact w.one c b (by omega) ha f.eq l
  rcases c.power f hn hn5 hm with r|⟨t,rt⟩
  · exact w.swap.one b c (by omega) ha f.eq r
  exact striped f w b c ls rt hn hn5 ho

open AddSubgroup

omit [Fintype A] [Fintype Q] in
lemma outside (H : AddSubgroup A) (h : Even (addOrderOf (QuotientAddGroup.mk' H a)))
    (k : ℕ) (hk : k • a ∈ H) : Even k := by
  have d : addOrderOf (QuotientAddGroup.mk' H a) ∣ k := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero,←map_nsmul,←AddMonoidHom.mem_ker,QuotientAddGroup.ker_mk']
    exact hk
  exact even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp h) d)

omit [Fintype A] in
lemma Cover.parity [DecidableEq A] (b : Cover a π B p)
    (fib : Fibers a π m) (hn : n=Fintype.card Q) (hn5 : 5 ≤ n)
    {S : Finset A} (hs : ∀ x, (addCayley (S : Set A)).Adj x (B x))
    (he : Even (addOrderOf (QuotientAddGroup.mk' (closure (rest S a : Set A)) a))) :
    ∃ s, Stripe a B s := by
  let K := closure (rest S a : Set A)
  have hm : Even m := outside K he m (by rw [fib.size,addOrderOf_nsmul_eq_zero];exact zero_mem _)
  obtain ⟨u,hu⟩ := b.turn fib hn 0
  apply b.stripe fib hn hn5 hm u hu
  have step (x) : B x-x ∈ K := by
    have ne : B x-x ∉ zmultiples a := by
      rw [←fib.eq]
      exact (b.fresh (by omega) x).1.symm
    have mem (t : A) (ht : t ∈ S) (nt : t ∉ zmultiples a) : t ∈ K :=
      AddSubgroup.subset_closure (show t ∈ (rest S a : Set A) from
        mem_rest.mpr ⟨ht,fun e => nt (e.symm ▸ mem_zmultiples a),
          fun e => nt (e.symm ▸ neg_mem (mem_zmultiples a))⟩)
    have ar := hs x
    rw [addCayley_adj] at ar
    have hh := ar.2
    simp only [←sub_eq_neg_add] at hh
    rcases hh with h|h
    · exact mem _ h ne
    · rw [←neg_sub] at h
      exact neg_mem_iff.mp (mem _ h (fun w => ne (neg_mem_iff.mp w)))
  have move (i : ℕ) : (B^i) 0 ∈ K := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',Perm.mul_apply]
      simpa using K.add_mem (step ((B^i) 0)) ih
  apply outside K he
  have h := move n
  rw [hu,zero_add] at h
  exact h

theorem evenFibres [DecidableEq A] (S : Finset A)
    (hv : (0:A) ∉ S ∧ (∀ s ∈ S, -s ∈ S) ∧ S.card = 6 ∧ closure (S : Set A) = ⊤)
    (ht : ∀ s ∈ S, s+s ≠ 0)
    (he : ∃ a ∈ S, Odd (zmultiples a).index ∧ 4 * addOrderOf a ≤ Fintype.card A ∧
      ((∃ k : ℕ, addOrderOf a = 2^k) ∨
        Even (addOrderOf (QuotientAddGroup.mk' (closure (rest S a : Set A)) a))) ∧
      ∀ s ∈ S, s ≠ a → s ≠ -a → s+s ∉ zmultiples a) :
    HasHamiltonDecomp (addCayley (S : Set A)) 3 := by
  obtain ⟨hz,hs,hn,hg⟩ := hv
  obtain ⟨a,ha,ho,hq,he,hi⟩ := he
  obtain ⟨b,c,h,ub,uc,eq⟩ := select ha hz hs hn hg ht hi
  apply (perm_iff _ _ (by have := Finset.card_le_univ S; omega)).mpr
  rw [eq]
  refine reduce h ?_ ub uc
  intro _ π B C p q G eqG sur ker hp hq' dis adj
  rw [←eq] at eqG
  subst G
  have hc : 4 ≤ Fintype.card (A ⧸ zmultiples a) := by
    apply Nat.le_of_mul_le_mul_right _ (addOrderOf_pos a)
    rw [←Nat.card_eq_fintype_card,←AddSubgroup.index_eq_card,←Nat.card_zmultiples,
      (zmultiples a).index_mul_card,Nat.card_eq_fintype_card (α := A),Nat.card_zmultiples]
    exact hq
  rw [AddSubgroup.index_eq_card,Nat.card_eq_fintype_card] at ho
  have h5 : 5 ≤ Fintype.card (A ⧸ zmultiples a) := by have := Nat.odd_iff.mp ho; omega
  let _ : NeZero (addOrderOf a) := ⟨(addOrderOf_pos a).ne'⟩
  have fib : Fibers a π (addOrderOf a) :=
    ⟨HamFour.order_ge_three (mt neg_eq_iff_add_eq_zero.mp (ht a ha)),rfl,sur,ker⟩
  rcases he with ⟨k,ek⟩|he
  · exact power_two fib ⟨dis,adj⟩ hp hq' rfl h5 ho ek
  obtain ⟨s,sb⟩ := hp.parity fib rfl h5 (fun x => (adj x _).mpr (.inr (.inr (.inl rfl)))) he
  obtain ⟨r,sc⟩ := hq'.parity fib rfl h5 (fun x => (adj x _).mpr (.inr (.inr (.inr (.inr (.inl rfl)))))) he
  exact striped fib ⟨dis,adj⟩ hp hq' sb sc rfl h5 ho
end
end LiftSix
end EvenCase
