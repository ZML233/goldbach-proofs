import Mathlib
import Conjectures.AbelianCayleyHamilton.FourRegularComplete
namespace RowCase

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
    (((p=q ∨ p=q⁻¹) ∧ B=Equiv.addRight b ∧ C=Equiv.addRight c ∧ (π b=π c ∨ π b=π (-c))) ∨
      (5 ≤ Fintype.card Q ∧ π b≠π c ∧ π b≠π (-c) ∧ ∀ y, q y≠p y ∧ q y≠p⁻¹ y)) →
    (∀ x, B x ≠ C x ∧ B x ≠ C⁻¹ x) →
    (∀ x y, G.Adj x y ↔ y=x+a ∨ x=y+a ∨ y=B x ∨ x=B y ∨ y=C x ∨ x=C y) →
    HamDecomp.PermDecomp G 3

end LiftSix
namespace LiftSix
open AddSubgroup HamDecomp SimpleGraph Equiv Finset
variable {A Q : Type} [AddCommGroup A] [AddCommGroup Q] {a b c : A}
  {π : A →+ Q}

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
    ⟨right_cycle hc,fun x => map_add π x c,fun x => add_right_comm x a c⟩ ?_ ?_ ?_
  · left
    refine ⟨?_,rfl,rfl,?_⟩
    · by_cases e : π b=π c
      · exact .inl (by rw [e])
      have t : π b= -π c := by_contra fun v => hp ⟨e,v⟩
      exact .inr (by ext; simp [t])
    by_cases e : π b=π c
    · exact .inl e
    have t : π b= -π c := by_contra fun v => hp ⟨e,v⟩
    exact .inr (by rw [map_neg];exact t)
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
    (kernel_eq hk) (cover 0) (cover 1) (.inr ⟨five sb sc hd,hd.1,by rw [map_neg]; exact hd.2,apart 0 1 (by decide)⟩) sep ?_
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
  exact h.large_parallel lift hs hk hb hc d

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
open GridAux Finset
open scoped Fin.CommRing
variable {m : ℕ} [NeZero m]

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


end LiftSix

namespace LiftSix.Row
open scoped Fin.CommRing
open GridAux Finset Equiv AddSubgroup SimpleGraph HamDecomp
variable {m n d h i t : ℕ} [NeZero m] {j u : Fin m}
  {X Y Z U V W : Vec m}

lemma carry (law : LowLaw u d) (hd : d=2 ∨ d=4) (P : Fin m → Prop)
    (step : (∀ j, P j → P (j+u)) ∨ (∀ j, P (j+u) → P j))
    (low : ∀ j, j.val < d → P j) : ∀ j, P j := by
  classical
  let R := fun j => if P j then (1:ℤ) else 0
  have eq : ∑ j, R (j+u)=∑ j, R j := Equiv.sum_comp (Equiv.addRight u) R
  have per : Function.Periodic R u := by
    intro j
    rcases step with s|s
    · have e : ∑ j, (R (j+u)-R j)=0 := by rw [sum_sub_distrib,eq,sub_self]
      exact sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun k _ => by
        have z := s k
        simp only [R]
        split_ifs <;> first | omega | tauto)).mp e j (mem_univ _))
    have e : ∑ j, (R j-R (j+u))=0 := by rw [sum_sub_distrib,eq,sub_self]
    exact (sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun k _ => by
      have z := s k
      simp only [R]
      split_ifs <;> first | omega | tauto)).mp e j (mem_univ _))).symm
  intro j
  let i : Fin m := ⟨Nat.mod j.val d,(Nat.mod_le _ _).trans_lt j.isLt⟩
  have mbr : j-i ∈ zmultiples u := by
    rw [law,Fin.sub_val_of_le (show i ≤ j from Nat.mod_le _ _)]
    exact Nat.dvd_sub_mod _
  have ok : P i := low i (Nat.mod_lt _ (by omega))
  by_contra bad
  have e := transfer per mbr
  simp [R,ok,bad] at e

lemma locks (law : LowLaw u d) (hd : d=2 ∨ d=4) (hm : Even m)
    (hh : h=4 ∨ h=6) (e : ∀ j, Y j=X (j+u))
    (a : ∀ j : Fin m, Even j.val → j.val<h → X j=X (j+1))
    (b : ∀ j : Fin m, ¬Even j.val → j.val+1<h → Y j=Y (j+1))
    (c : ∀ j : Fin m, h ≤ j.val → X j=Y j) :
    Uniform X (Y 0) ∧ Uniform Y (Y 0) := by
  have ev : Even u.val := by
    have z := (law _).mp (mem_zmultiples u)
    exact even_iff_two_dvd.mpr (dvd_trans (by rcases hd with rfl|rfl <;> decide : 2 ∣ d) z)
  have pairs : ∀ j : Fin m, Even j.val → X j=X (j+1) := by
    refine carry law hd (fun j => Even j.val → X j=X (j+1)) (.inr ?_)
      (fun j l ej => a j ej (by omega))
    intro j z ej
    by_cases l : j.val<h
    · exact a j ej l
    have high : h ≤ (j+1).val := by
      rw [Nat.even_iff] at ej hm
      rw [val_next (by omega)]
      omega
    rw [c _ (by omega),c _ high,e,e,add_right_comm j 1 u]
    exact z ((even_fin_add hm).mpr (iff_of_true ej ev))
  have uni (j : Fin m) (l : j.val<h) : Y j=Y 0 := by
    obtain ⟨k,hk⟩ := j
    induction k with
    | zero => rfl
    | succ k ih =>
      let i : Fin m := ⟨k,by omega⟩
      have eq : i+1=⟨k+1,hk⟩ := Fin.ext (val_next hk)
      have step : Y i=Y (i+1) := by
        by_cases k0 : Even i.val
        · rw [e,e,add_right_comm i 1 u]
          exact pairs _ ((even_fin_add hm).mpr (iff_of_true k0 ev))
        exact b i k0 l
      rw [←eq,←step]
      exact ih _ (Nat.lt_of_succ_lt l)
  have all : Uniform Y (Y 0) := by
    refine carry law hd (fun j => Y j=Y 0) (.inl ?_) (fun j z => uni j (by omega))
    intro j z
    by_cases l : (j+u).val<h
    · exact uni _ l
    rw [←c _ (by omega : h ≤ (j+u).val),←e,z]
  refine ⟨fun j => ?_,all⟩
  simpa [e] using (all (j-u))

def slot (m : ℕ) [NeZero m] (r : ℕ) : Fin m := ↑r

lemma value (k : ℕ) (l : k < m) : (slot m k).val=k := by
  simp [slot,Fin.val_natCast,Nat.mod_eq_of_lt l]

lemma seq_cap {k : ℕ} (c : Cap (slot m k) X Y) (hk : k+1 < m) :
    X (slot m k)=X (slot m (k+1)) ∧ Y (slot m k)=Y (slot m (k+1)) ∧
    ∀ j : Fin m, j.val≠k → j.val≠k+1 → X j=Y j := by
  have z : slot m k+1=slot m (k+1) := by simp [slot]
  refine ⟨by rw [←z];exact c.left,by rw [←z];exact c.right,fun j a b =>
    c.straight j (fun e => a (by rw [e,value _ (by omega)])) (fun e => b ?_)⟩
  rw [e,z,value _ hk]

lemma path4 (law : LowLaw u d) (hd : d=2 ∨ d=4) (hm : Even m) (hm4 : 4 ≤ m)
    (e : ∀ j, Y j=X (j+u)) (a : Cap (slot m 0) X U)
    (b : Cap (slot m 2) U V) (c : Cap (slot m 1) V Y) :
    ∃ z, Uniform X z ∧ Uniform U z ∧ Uniform V z ∧ Uniform Y z := by
  obtain ⟨a1,a2,a3⟩ := seq_cap a (by omega)
  obtain ⟨b1,b2,b3⟩ := seq_cap b (by omega)
  obtain ⟨c1,c2,c3⟩ := seq_cap c (by omega)
  have x (j : Fin m) (ej : Even j.val) (hj : j.val<4) : X j=X (j+1) := by
    rw [Nat.even_iff] at ej
    rcases (show j=slot m 0 ∨ j=slot m 2 by
      have := value 0 (show 0 < m by omega);have := value 2 (show 2 < m by omega); omega) with rfl|rfl
    · exact a.left
    rw [a3 _ (by rw [value 2 (by omega)];decide) (by rw [value 2 (by omega)];decide)]
    have z : (slot m 2+1).val=3 := by rw [val_next (by rw [value 2 (by omega)];omega),value 2 (by omega)]
    rw [a3 _ (by omega : (slot m 2+1).val≠0) (by omega),b.left]
  have y (j : Fin m) (ej : ¬Even j.val) (hj : j.val+1<4) : Y j=Y (j+1) := by
    rw [Nat.even_iff] at ej
    have := value 1 (show 1 < m by omega)
    rw [show j=slot m 1 by omega];exact c.right
  have h (j : Fin m) (hj : 4 ≤ j.val) : X j=Y j := by
    rw [a3 j (by omega) (by omega),b3 j (by omega) (by omega),c3 j (by omega) (by omega)]
  obtain ⟨ux,uy⟩ := locks law hd hm (.inl rfl) e x y h
  have r0 := value 0 (show 0 < m by omega)
  have r1 := value 1 (show 1 < m by omega)
  have r2 := value 2 (show 2 < m by omega)
  have r3 := value 3 (show 3 < m by omega)
  have u0 : U (slot m 0)=Y 0 := by rw [b3 _ (by omega) (by omega),c3 _ (by omega) (by omega),uy]
  have uv : Uniform U (Y 0) := by
    intro j
    by_cases h : j.val=0 ∨ j.val=1
    · rcases (show j=slot m 0 ∨ j=slot m 1 by omega) with rfl|rfl <;> grind
    rw [←a3 _ (by omega) (by omega),ux]
  have v3 : V (slot m 3)=Y 0 := by rw [c3 _ (by omega) (by omega),uy]
  refine ⟨_,ux,uv,?_,uy⟩
  intro j
  by_cases h : j.val=2 ∨ j.val=3
  · rcases (show j=slot m 2 ∨ j=slot m 3 by omega) with rfl|rfl <;> grind
  rw [←b3 _ (by omega) (by omega),uv]

lemma path6 (law : LowLaw u d) (hd : d=2 ∨ d=4) (hm : Even m) (hm6 : 6 ≤ m)
    (e : ∀ j, Y j=X (j+u)) (a : Cap (slot m 0) X U) (b : Cap (slot m 2) U V)
    (c : Cap (slot m 4) V W) (d' : Cap (slot m 1) W Z) (f : Cap (slot m 3) Z Y) :
    ∃ z, Uniform X z ∧ Uniform U z ∧ Uniform V z ∧ Uniform W z ∧ Uniform Z z ∧ Uniform Y z := by
  obtain ⟨a1,a2,a3⟩ := seq_cap a (by omega)
  obtain ⟨b1,b2,b3⟩ := seq_cap b (by omega)
  obtain ⟨c1,c2,c3⟩ := seq_cap c (by omega)
  obtain ⟨d1,d2,d3⟩ := seq_cap d' (by omega)
  obtain ⟨f1,f2,f3⟩ := seq_cap f (by omega)
  have r0 := value 0 (show 0 < m by omega)
  have r1 := value 1 (show 1 < m by omega)
  have r2 := value 2 (show 2 < m by omega)
  have r3 := value 3 (show 3 < m by omega)
  have r4 := value 4 (show 4 < m by omega)
  have r5 := value 5 (show 5 < m by omega)
  have x (j : Fin m) (ej : Even j.val) (hj : j.val<6) : X j=X (j+1) := by
    rw [Nat.even_iff] at ej
    have l := val_next (j:=j) (by omega)
    by_cases z : j.val=0
    · rw [show j=slot m 0 by omega];exact a.left
    rw [a3 j (by omega) (by omega),a3 (j+1) (by omega) (by omega)]
    by_cases z2 : j.val=2
    · rw [show j=slot m 2 by omega];exact b.left
    rw [b3 j (by omega) (by omega),b3 (j+1) (by omega) (by omega),show j=slot m 4 by omega]
    exact c.left
  have y (j : Fin m) (ej : ¬Even j.val) (hj : j.val+1<6) : Y j=Y (j+1) := by
    rw [Nat.even_iff] at ej
    have l := val_next (j:=j) (by omega)
    by_cases z : j.val=3
    · rw [show j=slot m 3 by omega];exact f.right
    rw [←f3 j (by omega) (by omega),←f3 (j+1) (by omega) (by omega),show j=slot m 1 by omega]
    exact d'.right
  have h (j : Fin m) (hj : 6 ≤ j.val) : X j=Y j := by
    rw [a3 j (by omega) (by omega),b3 j (by omega) (by omega),c3 j (by omega) (by omega),
      d3 j (by omega) (by omega),f3 j (by omega) (by omega)]
  obtain ⟨ux,uy⟩ := locks law hd hm (.inr rfl) e x y h
  have u0 : U (slot m 0)=Y 0 := by
    rw [b3 _ (by omega) (by omega),c3 _ (by omega) (by omega),
        d3 _ (by omega) (by omega),f3 _ (by omega) (by omega),uy]
  have uu : Uniform U (Y 0) := by
    intro j
    by_cases z : j.val=0 ∨ j.val=1
    · rcases (show j=slot m 0 ∨ j=slot m 1 by omega) with rfl|rfl <;> grind
    rw [←a3 j (by omega) (by omega),ux]
  have v2 : V (slot m 2)=Y 0 := by
    rw [c3 _ (by omega) (by omega),←d1,←c3 _ (by omega) (by omega),←b3 _ (by omega) (by omega),uu]
  have vv : Uniform V (Y 0) := by
    intro j
    by_cases z : j.val=2 ∨ j.val=3
    · rcases (show j=slot m 2 ∨ j=slot m 3 by omega) with rfl|rfl <;> grind
    rw [←b3 j (by omega) (by omega),uu]
  have w5 : W (slot m 5)=Y 0 := by
    rw [d3 _ (by omega) (by omega),f3 _ (by omega) (by omega),uy]
  have ww : Uniform W (Y 0) := by
    intro j
    by_cases z : j.val=4 ∨ j.val=5
    · rcases (show j=slot m 4 ∨ j=slot m 5 by omega) with rfl|rfl <;> grind
    rw [←c3 j (by omega) (by omega),vv]
  refine ⟨_,ux,uu,vv,ww,?_,uy⟩
  intro j
  by_cases z : j.val=1 ∨ j.val=2
  · rw [f3 j (by omega) (by omega),uy]
  rw [←d3 j (by omega) (by omega),ww]

variable {x y : ℕ} {A Q : Type} [AddCommGroup A] {a : A} {π : A → Q}
  {B C : Perm A} {p q : Perm Q} {G : SimpleGraph A} {r : A → Prop}
  {L : Board a π B n m} {H : ℕ → Fin m} {T : A → Prop}

def cuts (L : Board a π B n m) (H : ℕ → Fin m) (w : A) :=
  ∃ i, i+1 < n ∧ w=L.pos i (H i)

def give (L : Board a π B n m) (H : ℕ → Fin m) (w : A) :=
  cuts L H w ∨ cuts L H (B⁻¹ w)

def send (L : Board a π B n m) (H : ℕ → Fin m) (w : A) :=
  cuts L H w ∨ cuts L H (w-a)

lemma at_cut (hi : i < n) : cuts L H (L.pos i j) ↔ i+1 < n ∧ j=H i := by
  constructor
  · rintro ⟨k,h,e⟩
    obtain ⟨rfl,rfl⟩ := L.exact hi (by omega) e
    exact ⟨h,rfl⟩
  rintro ⟨w,rfl⟩
  exact ⟨i,w,rfl⟩

lemma at_give (hi : i < n) : give L H (L.pos i j) ↔
    (i+1 < n ∧ j=H i) ∨ (0 < i ∧ j=H (i-1)) := by
  rw [give,at_cut hi]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨k,h,e⟩
    have z := B.symm_apply_eq.mp e
    rw [L.along] at z
    obtain ⟨rfl,rfl⟩ := L.exact hi h z
    exact ⟨by omega,rfl⟩
  rintro ⟨h,rfl⟩
  refine ⟨i-1,by omega,B.symm_apply_eq.mpr ?_⟩
  rw [L.along,Nat.sub_add_cancel h]

structure Track (L : Board a π B n m) (H : ℕ → Fin m) (C : Perm A) (r : A → Prop)
    (x y : ℕ) : Prop where
  first : x ≤ 1
  len : x+3 ≤ y
  last : y+2 ≤ n
  odd : Odd (y-x)
  diff : ∀ i, i+2 < n → H i≠H (i+1)
  gate : Gate a π C r (L.col x) (L.col y)
  start : r (L.pos x (H x))
  before : 0 < x → r (L.pos x (H (x-1)))

lemma Track.paid (s : Track L H C r x y) : Paid a B (send L H) (give L H) := by
  have pay : Paid a B (fun _ => False) (fun _ => False) := fun _ => rfl
  have v (w) (hw : cuts L H w) : ¬cuts L H (w+a) := by
    obtain ⟨i,hi,rfl⟩ := hw
    rw [L.up,at_cut (by omega)]
    exact fun h => (three_ne L.width _).1 h.2.symm
  have f (w) (hw : cuts L H w) : ¬cuts L H (B w) := by
    obtain ⟨i,hi,rfl⟩ := hw
    rw [L.along,at_cut (by omega)]
    exact fun h => s.diff i h.1 h.2
  simpa only [Paid,lost,used,false_or,send,give] using add_marks (M:=cuts L H) pay L.comm
    (fun w hw => ⟨id,id,v w hw⟩) (fun w hw => ⟨id,id,f w hw⟩)

lemma Track.free (s : Track L H C r x y) (off : ∀ w, π w ≠ L.col y → (T w ↔ give L H w))
    (tip : ∀ j, T (L.pos y j) → ¬r (L.pos y j)) (w : A) (z : T w) :
    ¬bar π r (L.col x) (L.col y) w := by
  have h := s.last
  have l := s.len
  obtain ⟨i,hi,j,rfl⟩ := L.onto w
  rintro (⟨e,f⟩|⟨e,f⟩)
  · have ix := L.inj i x hi (by omega) ((L.proj i j).symm.trans e)
    subst i
    rw [off _ (by rw [e];exact s.gate.diff),at_give hi] at z
    rcases z with ⟨_,rfl⟩|⟨k,rfl⟩
    · exact f s.start
    exact f (s.before k)
  have iy := L.inj i y hi (by omega) ((L.proj i j).symm.trans e)
  subst i
  exact tip j z f

def finish (L : Board a π B n m) (H : ℕ → Fin m) (C : Perm A) (r : A → Prop)
    (x y : ℕ) (T : A → Prop) :=
  ((∀ j, T (L.pos y j) → j=H y ∨ j=H (y-1)) ∧ ¬r (L.pos y (H (y-1)))) ∨
  (x=0 ∧ C (L.pos x (H x))=L.pos y (H y) ∧
    ∀ j, j=H y ∨ j=H y+1 ∨ j=H (y-1) ∨ j=H (y-1)+1)

lemma alone (v : Vec m) (k : Fin m) (h : ∀ j, j≠k → gap v j=0) (j : Fin m) :
    gap v j=0 := by
  exact sub_eq_zero.mpr (no_one_jump v k (fun i e => (sub_eq_zero.mp (h i e)).symm) j).symm

set_option maxHeartbeats 2000000 in
lemma Track.red (s : Track L H C r x y) (c : Cover a π C q)
    (off : ∀ w, π w ≠ L.col y → (T w ↔ give L H w))
    (endp : finish L H C r x y T) (F : A → ℤ)
    (stay : ∀ w, ¬T w → ¬bar π r (L.col x) (L.col y) w → F w=F (w+a))
    (bl : ∀ w, send L H w → F w=F (B w))
    (gr : ∀ w, π w=L.col x → F w=F (C w)) : ∀ w z, F w=F z := by
  let V (i : ℕ) (j : Fin m) := F (L.pos i j)
  let J (i : ℕ) := gap (V i) (H i)
  have l := s.len
  have b := s.last
  have f := s.first
  have o := Nat.odd_iff.mp s.odd
  have join (i) (u : i+1 < n) :
      V i (H i)=V (i+1) (H i) ∧ V i (H i+1)=V (i+1) (H i+1) := by
    have w : cuts L H (L.pos i (H i)) := ⟨i,u,rfl⟩
    have z := bl _ (.inl w)
    have g := bl (L.pos i (H i)+a) (.inr (by simpa))
    rw [L.along] at z
    rw [L.up,L.along] at g
    exact ⟨z,g⟩
  have right (i) (hi : i+1 < n) : gap (V (i+1)) (H i)=J i := by
    unfold J gap
    rw [(join i hi).1,(join i hi).2]
  have incoming (i) (k : 0 < i) (hi : i < n) : gap (V i) (H (i-1))=J (i-1) := by
    simpa only [Nat.sub_add_cancel k] using right (i-1) (by omega)
  have free (i : ℕ) (hi : i < n) (nx : i≠x) (ny : i≠y) (j : Fin m)
      (a0 : i+1 < n → j≠H i) (a1 : 0 < i → j≠H (i-1)) : gap (V i) j=0 := by
    have e : L.col i≠L.col x := fun z => nx (L.inj _ _ hi (by omega) z)
    have d : L.col i≠L.col y := fun z => ny (L.inj _ _ hi (by omega) z)
    unfold gap V
    rw [←L.up,sub_eq_zero]
    exact (stay _ (by rw [off _ (by rw [L.proj];exact d),at_give hi];tauto)
      (by simp [bar,L.proj,e,d])).symm
  have head (i) (h : i < x) : J i=0 := by
    apply alone _ (H i)
    exact fun j z => free i (by omega) (by omega) (by omega) j (fun _ => z) (by omega)
  have tail (i : ℕ) (h : y ≤ i) (hi : i+1 < n) : J i=0 := by
    suffices ∀ k i, y ≤ i → i+1 < n → n ≤ i+1+k → J i=0 from this n i h hi (by omega)
    intro k
    induction k with
    | zero => intros;omega
    | succ k ih =>
      intro i h hi hk
      rw [←right i hi]
      apply alone _ (H i)
      intro j z
      by_cases u : i+1+1 < n ∧ j=H (i+1)
      · rw [u.2];exact ih _ (by omega) u.1 (by omega)
      exact free (i+1) hi (by omega) (by omega) j (by tauto) (fun _ => z)
  have middle (i : ℕ) (h : x ≤ i) (hi : i < y) : J i=if Even (i-x) then J x else -J x := by
    induction i,h using Nat.le_induction with
    | base => simp
    | succ i h ih =>
      have z : gap (V (i+1)) (H i)+J (i+1)=0 :=
        sums (s.diff i (by omega)) (fun j u v =>
          free _ (by omega) (by omega) (by omega) j (fun _ => v) (fun _ => u))
      rw [right _ (by omega),ih (by omega)] at z
      simp only [show i+1-x=i-x+1 by omega,Nat.even_add_one]
      split_ifs at * <;> omega
  have enter : gap (V y) (H (y-1))=J x := by
    rw [incoming y (by omega) (by omega),middle _ (by omega) (by omega),
      ite_eq_left (by rw [Nat.even_iff];omega)]
  have across (j k) (e : C (L.pos x j)=L.pos y k) :
      V x j=V y k ∧ V x (j+1)=V y (k+1) := by
    have a1 := gr _ (L.proj x j)
    have a2 := gr _ ((L.col_step (L.pos x j)).trans (L.proj x j))
    rw [c.step,e,L.up,L.up] at a2
    rw [e] at a1
    exact ⟨a1,a2⟩
  have slide (j k) (e : C (L.pos x j)=L.pos y k) :
      gap (V x) j=gap (V y) k := by
    unfold gap
    rw [(across _ _ e).1,(across _ _ e).2]
  have src (k) : ∃ j, C (L.pos x j)=L.pos y k := by
    obtain ⟨i,hi,j,e⟩ := L.onto (C⁻¹ (L.pos y k))
    have ne : C (L.pos i j)=L.pos y k := by rw [e];simp
    have ii := L.inj i x hi (by omega) ((L.proj i j).symm.trans
      ((s.gate.step _).mpr (by rw [ne,L.proj])))
    exact ⟨j,ii ▸ ne⟩
  have dst (j) : ∃ k, C (L.pos x j)=L.pos y k := by
    obtain ⟨i,hi,k,e⟩ := L.onto (C (L.pos x j))
    have ii := L.inj i y hi (by omega) ((L.proj i k).symm.trans
      ((congrArg π e).trans ((s.gate.step _).mp (L.proj _ _))))
    exact ⟨k,by rw [←ii,e]⟩
  have ends : J x=0 ∧ (∀ j, gap (V y) j=0) ∨
      (J x=0 ∧ x=0 ∧ V x (H x)=V y (H y) ∧
        ∀ j, j=H y ∨ j=H y+1 ∨ j=H (y-1) ∨ j=H (y-1)+1) := by
    rcases endp with ⟨localT,neg⟩|⟨xz,same,total⟩
    · left
      obtain ⟨k,hk⟩ := dst (H x)
      have rk : r (L.pos y k) := by rw [←hk,s.gate.strip.flat];exact s.start
      have ne : H (y-1)≠k := by rintro e;rw [e] at neg;exact neg rk
      have mark : gap (V y) k=J x := (slide _ _ hk).symm
      have hide (j) (u : j≠H (y-1)) (v : j≠k) : gap (V y) j=0 := by
        by_cases z : r (L.pos y j)
        · obtain ⟨w,hw⟩ := src j
          have rw0 : r (L.pos x w) := by rwa [←hw,s.gate.strip.flat] at z
          rw [←slide _ _ hw]
          by_cases p : 0 < x ∧ w=H (x-1)
          · rw [p.2,incoming _ p.1 (by omega),head _ (by omega)]
          unfold gap V
          rw [←L.up,sub_eq_zero]
          symm
          apply stay _ _ (by simp [bar,L.proj,s.gate.diff,rw0])
          rw [off _ (by rw [L.proj];exact s.gate.diff),at_give (by omega)]
          rintro (⟨_,rfl⟩|z)
          · exact v (L.rows _ (hw.symm.trans hk))
          exact p z
        by_cases g : j=H y
        · rw [g];exact tail _ le_rfl (by omega)
        unfold gap V
        rw [←L.up,sub_eq_zero]
        exact (stay _ (fun w => (localT j w).elim g u) (by simp [bar,L.proj,s.gate.diff.symm,z])).symm
      have w := sums ne hide
      rw [mark,enter] at w
      have zero : J x=0 := by omega
      refine ⟨zero,fun j => ?_⟩
      by_cases u : j=H (y-1)
      · rw [u,enter,zero]
      by_cases v : j=k
      · rw [v,mark,zero]
      exact hide _ u v
    right
    exact ⟨(slide _ _ same).trans (tail y le_rfl (by omega)),xz,(across _ _ same).1,total⟩
  have zero : J x=0 := ends.elim And.left And.left
  have clean (i : ℕ) (hi : i+1 < n) : J i=0 := by
    rcases lt_or_ge i x with z|z
    · exact head _ z
    rcases lt_or_ge i y with w|w
    · rw [middle i z w,zero];simp
    exact tail i w hi
  have plain (i) (hi : i < n) (u : i≠x) (v : i≠y) : Uniform (V i) (V i 0) := by
    apply const_vec
    intro j _
    symm
    apply sub_eq_zero.mp
    change gap (V i) j=0
    by_cases a0 : i+1 < n ∧ j=H i
    · rw [a0.2];exact clean i a0.1
    by_cases a1 : 0 < i ∧ j=H (i-1)
    · rw [a1.2,incoming _ a1.1 hi,clean _ (by omega)]
    exact free i hi u v j (by tauto) (by tauto)
  have ygap (j) : gap (V y) j=0 := by
    rcases ends with h|⟨_,xz,z,total⟩
    · exact h.2 j
    have mid (i) (lo : x < i) (up : i < y) (k) : V i k=V x (H x) := by
      induction i,lo using Nat.le_induction generalizing k with
      | base =>
        have w := plain (x+1) (by omega) (by omega) (by omega)
        rw [w k,←w (H x),←(join x (by omega)).1]
      | succ i h ih =>
        have w := plain (i+1) (by omega) (by omega) (by omega)
        rw [w k,←w (H i),←(join i (by omega)).1,ih (by omega)]
    have ww := join (y-1) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at ww
    have all (k) : V y k=V x (H x) := by
      rcases total k with e|e|e|e
      · rw [e,z]
      · have eq := tail y le_rfl (by omega)
        change V y (H y+1)-V y (H y)=0 at eq
        rw [e,sub_eq_zero.mp eq,z]
      · rw [e,←ww.1,mid _ (by omega) (by omega)]
      rw [e,←ww.2,mid _ (by omega) (by omega)]
    unfold gap
    rw [all,all,sub_self]
  have const (i) (hi : i < n) : Uniform (V i) (V i 0) := by
    by_cases u : i=x
    · subst i
      apply const_vec
      intro j _
      obtain ⟨k,hk⟩ := dst j
      exact (sub_eq_zero.mp ((slide j k hk).trans (ygap k))).symm
    by_cases v : i=y
    · subst i;exact const_vec (fun j _ => (sub_eq_zero.mp (ygap j)).symm)
    exact plain i hi u v
  have walk (i) (hi : i < n) : V i 0=V 0 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      exact (const _ hi _).symm.trans ((join i hi).1.symm.trans
        ((const i (by omega) _).trans (ih (by omega))))
  have uni (w : A) : F w=V 0 0 := by
    obtain ⟨i,hi,k,rfl⟩ := L.onto w
    exact (const i hi k).trans (walk _ hi)
  intro w z
  rw [uni w,uni z]

def zig (a b i : ℕ) := if Even i then a else b

def Passage (H : ℕ → Fin m) (v : ℕ → Vec m) (n : ℕ) :=
  ∀ i, i+1 < n → Cap (H i) (v i) (v (i+1))

lemma run {v : ℕ → Vec m} {l k a b : ℕ}
    (w : 3 ≤ m) (length : l < k) (odd : Odd (k-l))
    (near : a+1=b ∨ a=b+1)
    (step : ∀ i, l ≤ i → i < k → Cap (slot m (zig a b (i-l))) (v i) (v (i+1))) :
    Cap (slot m a) (v l) (v k) ∧
    ∀ c, Uniform (v l) c → Uniform (v k) c → ∀ i, l ≤ i → i ≤ k → Uniform (v i) c := by
  let z := fun i : ℕ => if Even i then (a:ℤ) else b
  have eq : z (k-l-1)=z 0 := by
    rw [Nat.odd_iff] at odd
    simp [z,show Even (k-l-1) by rw [Nat.even_iff];omega]
  have ne (i) (_ : i < k-l-1) : z (i+1)=z i+1 ∨ z i=z (i+1)+1 := by
    simp only [z,Nat.even_add_one]
    split_ifs <;> omega
  have cap (i) (hi : i ≤ k-l-1) : Cap (z i:Fin m) (v (l+i)) (v (l+i.succ)) := by
    have h := step (l+i) (by omega) (by omega)
    by_cases e : Even i <;> simpa [z,zig,slot,e,Nat.add_assoc,Int.cast_natCast] using h
  obtain ⟨p,r⟩ := trace_close w (k-l-1) z (fun i => v (l+i)) eq ne cap
  simp only [Nat.add_zero,show l+(k-l-1+1)=k by omega] at p r
  refine ⟨by simpa [z,slot] using p,fun c h g i il ik => ?_⟩
  simpa only [Nat.add_sub_of_le il] using r c h g (i-l) (by omega)

lemma follow {F : A → ℤ} (leg : ∀ w, ¬send L H w → F w=F (B w))
    (i : ℕ) (hi : i < n) (j : Fin m) (k : i+1 < n → j≠H i ∧ j≠H i+1) :
    F (L.pos i j)=F (L.pos (i+1) j) := by
  rw [←L.along]
  apply leg
  rw [send,L.prev,at_cut hi,at_cut hi,sub_eq_iff_eq_add]
  tauto

lemma wrap {F : A → ℤ} (leg : ∀ w, ¬send L H w → F w=F (B w)) (j : Fin m) :
    F (L.pos (n-1) j)=F (L.pos 0 (j+L.twist)) := by
  have b := L.three
  have h := follow leg (n-1) (by omega) j (by omega)
  rwa [Nat.sub_add_cancel (by omega),L.seam] at h

lemma fullCap {F : A → ℤ} (leg : ∀ w, ¬send L H w → F w=F (B w))
    (v : ∀ w, T w → F w=F (w+a)) (hi : i+1 < n)
    (a1 : T (L.pos i (H i))) (a2 : T (L.pos (i+1) (H i))) :
    Cap (H i) (fun j => F (L.pos i j)) (fun j => F (L.pos (i+1) j)) :=
  ⟨by rw [←L.up];exact v _ a1,by rw [←L.up];exact v _ a2,
    fun j e f => follow leg _ (by omega) _ (fun _ => ⟨e,f⟩)⟩

lemma standard {F : A → ℤ} (leg : ∀ w, ¬send L H w → F w=F (B w))
    (v : ∀ w, give L H w → F w=F (w+a)) :
    Passage H (fun i j => F (L.pos i j)) n := by
  intro i hi
  apply fullCap leg v hi
  · exact (at_give (by omega)).mpr (.inl ⟨hi,rfl⟩)
  exact (at_give hi).mpr (.inr ⟨by omega,rfl⟩)

lemma made {F : A → ℤ} {z : ℤ}
    (h : ∀ i, i < n → Uniform (fun j => F (L.pos i j)) z) : ∀ w t, F w=F t := by
  have good (w : A) : F w=z := by
    obtain ⟨i,hi,j,rfl⟩ := L.onto w
    exact h _ hi _
  intro w t
  rw [good w,good t]

variable [Fintype A] [Fintype Q]
theorem Track.realize (s : Track L H C r x y) (fib : Fibers a π m)
    (w : Frame a B C G) (b : Cover a π B p) (c : Cover a π C q) (hn : n=Fintype.card Q)
    (pay : Paid a B (send L H) T)
    (off : ∀ w, π w ≠ L.col y → (T w ↔ give L H w))
    (tip : ∀ j, T (L.pos y j) → ¬r (L.pos y j))
    (endp : finish L H C r x y T) (blue : Whole a B (send L H) T) : PermDecomp G 3 := by
  have ht (v : A) : v+a+a≠v := by
    obtain ⟨i,hi,j,rfl⟩ := L.onto v
    rw [L.up,L.up]
    exact fun e => (three_ne L.width j).2.2 (L.rows _ e).symm
  have := s.len
  have := s.last
  exact exchange w b c (by omega) L.col_step ht _ _ _ _ pay s.gate.paid (s.free off tip)
    blue (s.gate.whole fib c) (s.red c off endp)

theorem Track.ordinary (s : Track L H C r x y) (fib : Fibers a π m)
    (w : Frame a B C G) (b : Cover a π B p) (c : Cover a π C q) (hn : n=Fintype.card Q)
    (l : ¬r (L.pos y (H y))) (k : ¬r (L.pos y (H (y-1))))
    (blue : Whole a B (send L H) (give L H)) : PermDecomp G 3 := by
  have := s.last
  have p (j : Fin m) (h : give L H (L.pos y j)) : j=H y ∨ j=H (y-1) :=
    ((at_give (by omega)).mp h).imp And.right And.right
  exact s.realize fib w b c hn s.paid (fun _ _ => Iff.rfl)
    (fun j h => by rcases p j h with rfl|rfl <;> assumption) (.inl ⟨p,k⟩) blue

def left (s : Bool) : ℕ := if s then 2 else 0
def right (s : Bool) : ℕ := if s then 0 else 2

def shortH (m t : ℕ) [NeZero m] (s : Bool) (i : ℕ) : Fin m :=
  slot m (if i+1 < t then zig 0 1 i else if i < t then left s else
    if i=t then right s else zig 1 0 (i-(t+1)))

lemma short_at (s : Bool) (ht : 3 ≤ t) (i : ℕ) :
    (shortH m t s i).val=(if i+1 < t then zig 0 1 i else if i < t then left s else
    if i=t then right s else zig 1 0 (i-(t+1))) ∨ m ≤ 2 := by
  by_cases h : m ≤ 2
  · exact .inr h
  left
  apply value
  unfold zig left right
  split_ifs <;> omega

lemma short_prev (s : Bool) (ht : 3 ≤ t) : shortH m t s (t-1)=slot m (left s) := by
  simp [shortH,Nat.sub_add_cancel (by omega : 1 ≤ t),show t-1 < t by omega]

lemma short_now (s : Bool) : shortH m t s t=slot m (right s) := by simp [shortH]

lemma short_zero (s : Bool) (ht : 3 ≤ t) : shortH m t s 0=slot m 0 := by
  simp [shortH,show 1 < t by omega,zig]

lemma short_track (s : Bool) (ht : 3 ≤ t) (st : t+3 ≤ n) (od : Odd t)
    (g : Gate a π C r (L.col 0) (L.col t)) (p0 : r (L.pos 0 0)) :
    Track L (shortH m t s) C r 0 t := by
  refine ⟨by omega,by omega,by omega,by simpa using od,?_,g,?_,by omega⟩
  · intro i _ e
    have w := L.width
    have a := (short_at (m:=m) s ht i).resolve_right (by omega)
    have b := (short_at (m:=m) s ht (i+1)).resolve_right (by omega)
    rw [e,b] at a
    rw [Nat.odd_iff] at od
    simp only [zig,left,right,Nat.even_iff] at a
    split_ifs at a <;> omega
  rw [short_zero s ht]
  simpa [slot] using p0

lemma short_tail {v : ℕ → Vec m} {s : Bool} (hm : 3 ≤ m)
    (st : t+3 ≤ n) (od : Odd t) (en : Even n)
    (caps : ∀ i, t+1 ≤ i → i+1 < n → Cap (shortH m t s i) (v i) (v (i+1))) :
    Cap (slot m 1) (v (t+1)) (v (n-1)) ∧
    ∀ c, Uniform (v (t+1)) c → Uniform (v (n-1)) c →
      ∀ i, t+1 ≤ i → i ≤ n-1 → Uniform (v i) c := by
  rw [Nat.odd_iff] at od
  rw [Nat.even_iff] at en
  apply run (b:=0) hm (by omega) (by rw [Nat.odd_iff];omega) (by omega)
  intro i l k
  simpa only [shortH,ite_eq_right (show ¬i+1 < t by omega),ite_eq_right (show ¬i < t by omega),
    ite_eq_right (show i≠t by omega)] using caps i l (by omega)

lemma short_blue (ht : 3 ≤ t) (st : t+3 ≤ n) (od : Odd t) (en : Even n)
    (law : LowLaw L.twist d) (hd : d=2 ∨ d=4) (hm : Even m) :
    Whole a B (send L (shortH m t false)) (give L (shortH m t false)) := by
  intro F leg ve
  let v := fun i j => F (L.pos i j)
  have caps : Passage (shortH m t false) v n := standard leg ve
  obtain ⟨tail,after⟩ := short_tail (v:=v) (s:=false) L.width st od en (fun i _ k => caps i k)
  have ho := Nat.odd_iff.mp od
  have early (i) (_ : 0 ≤ i) (k : i < t) :
      Cap (slot m (zig 0 1 (i-0))) (v i) (v (i+1)) := by
    have eq : shortH m t false i=slot m (zig 0 1 (i-0)) := by
      simp only [shortH,zig,Nat.even_iff,Nat.sub_zero,left]
      congr 1
      split_ifs <;> first | rfl | omega | contradiction
    rw [←eq];exact caps _ (by omega)
  obtain ⟨a,front⟩ := run L.width (by omega) (by simpa using od) (by omega) early
  have b := caps t (by omega)
  rw [short_now] at b
  have hm4 : 4 ≤ m := by have := L.width;rw [Nat.even_iff] at hm;omega
  obtain ⟨z,xx,uu,vv,yy⟩ := path4 law hd hm hm4 (X:=v 0) (Y:=v (n-1)) (wrap leg) a b tail
  apply made (L:=L) (z:=z)
  intro i hi
  by_cases e : i ≤ t
  · exact front z xx uu i (by omega) e
  exact after z vv yy i (by omega) (by omega)

def longH (m t : ℕ) [NeZero m] (i : ℕ) : Fin m :=
  slot m (if i=0 then 0 else if i=1 then 2 else if i < t then zig 4 3 (i-2)
    else if i=t then 1 else zig 3 2 (i-(t+1)))

lemma long_blue (ht : 3 ≤ t) (st : t+3 ≤ n) (od : Odd t) (en : Even n)
    (law : LowLaw L.twist d) (hd : d=2 ∨ d=4) (hm : Even m) (h6 : 6 ≤ m) :
    Whole a B (send L (longH m t)) (give L (longH m t)) := by
  intro F leg ve
  let v := fun i j => F (L.pos i j)
  have caps : Passage (longH m t) v n := standard leg ve
  rw [Nat.odd_iff] at od
  rw [Nat.even_iff] at en
  have a : Cap (slot m 0) (v 0) (v 1) := by simpa [longH] using caps 0 (by omega)
  have b : Cap (slot m 2) (v 1) (v 2) := by simpa [longH] using caps 1 (by omega)
  have first (i) (h : 2 ≤ i) (l : i < t) :
      Cap (slot m (zig 4 3 (i-2))) (v i) (v (i+1)) := by
    simpa [longH,show i≠0 by omega,show i≠1 by omega,l] using caps i (by omega)
  obtain ⟨c,front⟩ := run L.width (by omega) (by rw [Nat.odd_iff];omega) (by omega) first
  have k : Cap (slot m 1) (v t) (v (t+1)) := by
    simpa [longH,show t≠0 by omega,show t≠1 by omega] using caps t (by omega)
  have last (i) (h : t+1 ≤ i) (l : i < n-1) :
      Cap (slot m (zig 3 2 (i-(t+1)))) (v i) (v (i+1)) := by
    simpa [longH,show i≠0 by omega,show i≠1 by omega,show ¬i < t by omega,show i≠t by omega]
      using caps i (by omega)
  obtain ⟨e,after⟩ := run L.width (by omega) (by rw [Nat.odd_iff];omega) (by omega) last
  obtain ⟨z,xx,uu,vv,ww,zz,yy⟩ := path6 law hd hm h6 (X:=v 0) (Y:=v (n-1)) (wrap leg) a b c k e
  apply made (L:=L) (z:=z)
  intro i hi
  rcases (show i=0 ∨ i=1 ∨ (2 ≤ i ∧ i ≤ t) ∨ t+1 ≤ i by omega) with h|h|h|h
  · subst i;exact xx
  · subst i;exact uu
  · exact front z vv ww i h.1 h.2
  exact after z zz yy i h (by omega)

lemma long_val (h6 : 6 ≤ m) (t i : ℕ) :
    (longH m t i).val=(if i=0 then 0 else if i=1 then 2 else if i < t then zig 4 3 (i-2)
    else if i=t then 1 else zig 3 2 (i-(t+1))) := by
  apply value
  unfold zig
  split_ifs <;> omega

theorem longCase (ht : 3 ≤ t) (st : t+3 ≤ n) (od : Odd t) (en : Even n)
    (law : LowLaw L.twist d) (hd : d=2 ∨ d=4) (hm : Even m) (h6 : 6 ≤ m)
    (fib : Fibers a π m) (w : Frame a B C G) (b : Cover a π B p)
    (c : Cover a π C q) (hn : n=Fintype.card Q)
    (g : Gate a π C r (L.col 1) (L.col (t+1))) (beg : r (L.pos 1 0))
    (stop : r (L.pos (t+1) 0)) : PermDecomp G 3 := by
  have o := Nat.odd_iff.mp od
  have s : Track L (longH m t) C r 1 (t+1) := by
    refine ⟨by omega,by omega,by omega,by simpa using od,?_,g,?_,?_⟩
    · intro i _ e
      have z := congrArg Fin.val e
      rw [long_val h6,long_val h6] at z
      simp only [zig,Nat.even_iff] at z
      split_ifs at z <;> omega
    · rw [L.progress,g.strip.mul beg,long_val h6]
      norm_num
    intro _
    rw [L.progress,g.strip.mul beg,long_val h6]
    norm_num
  apply s.ordinary fib w b c hn _ _ (long_blue ht st od en law hd hm h6)
  · rw [L.progress,g.strip.mul stop,long_val h6]
    simp [show t≠0 by omega,zig]
    decide
  rw [Nat.add_sub_cancel,L.progress,g.strip.mul stop,long_val h6]
  simp [show t≠0 by omega,show t≠1 by omega]

theorem shortCase (ht : 3 ≤ t) (st : t+3 ≤ n) (od : Odd t) (en : Even n)
    (law : LowLaw L.twist d) (hd : d=2 ∨ d=4) (hm : Even m)
    (fib : Fibers a π m) (w : Frame a B C G) (b : Cover a π B p)
    (c : Cover a π C q) (hn : n=Fintype.card Q)
    (g : Gate a π C r (L.col 0) (L.col t)) (beg : r (L.pos 0 0))
    (stop : ¬r (L.pos t 0)) : PermDecomp G 3 := by
  have s := short_track false ht st od g beg
  have ns : Stripe a C (fun z => ¬r z) :=
    ⟨fun z => not_congr (g.strip.flip z),fun z => not_congr (g.strip.flat z)⟩
  have hm3 := L.width
  apply s.ordinary fib w b c hn _ _ (short_blue ht st od en law hd hm)
  · rw [short_now,L.progress]
    apply (ns.mul stop _).mpr
    rw [value _ (by simp [right];omega)]
    decide
  rw [short_prev _ ht,L.progress]
  apply (ns.mul stop _).mpr
  rw [value _ (by simp [left];omega)]
  decide

lemma four (P : Fin 4 → Prop) (a : P 0) (b : P 1) (c : P 2) (d : P 3) :
    ∀ j, P j := by
  intro j
  fin_cases j
  · exact a
  · exact b
  · exact c
  exact d

set_option maxHeartbeats 1800000 in
lemma turn4 (s : Bool) (X U V W Z Y : Vec 4) (u : Fin 4) (ev : Even u.val)
    (e : ∀ j, Y j=X (j+u)) (a : Cap (slot 4 0) X U) (b : Cap (slot 4 1) U V)
    (v : V (slot 4 (left s))=V (slot 4 (left s)+1))
    (l : ∀ j : Fin 4, j≠slot 4 (left s) → j≠slot 4 (left s)+1 → V j=W j)
    (w : W 1=W 2) (w' : W 3=W 0)
    (z : Z (slot 4 (right s))=Z (slot 4 (right s)+1))
    (k : ∀ j : Fin 4, j≠slot 4 (right s) → j≠slot 4 (right s)+1 → W j=Z j)
    (c : Cap (slot 4 1) Z Y) :
    ∃ r, Uniform X r ∧ Uniform U r ∧ Uniform V r ∧ Uniform W r ∧ Uniform Z r ∧ Uniform Y r := by
  have xx : X 0=X 1 := a.left
  have xu2 : X 2=U 2 := a.straight _ (by decide) (by decide)
  have xu3 : X 3=U 3 := a.straight _ (by decide) (by decide)
  have uu : U 0=U 1 := a.right
  have u1 : U 1=U 2 := b.left
  have uv0 : U 0=V 0 := b.straight _ (by decide) (by decide)
  have uv3 : U 3=V 3 := b.straight _ (by decide) (by decide)
  have vv : V 1=V 2 := b.right
  have zz : Z 1=Z 2 := c.left
  have zy0 : Z 0=Y 0 := c.straight _ (by decide) (by decide)
  have zy3 : Z 3=Y 3 := c.straight _ (by decide) (by decide)
  have yy : Y 1=Y 2 := c.right
  have seam : Y 0=X 0 ∧ Y 1=X 1 ∧ Y 2=X 2 ∧ Y 3=X 3 ∨
      Y 0=X 2 ∧ Y 1=X 3 ∧ Y 2=X 0 ∧ Y 3=X 1 := by
    rw [Nat.even_iff] at ev
    rcases (show u=0 ∨ u=2 by omega) with rfl|rfl
    · exact .inl ⟨e 0,e 1,e 2,e 3⟩
    exact .inr ⟨e 0,e 1,e 2,e 3⟩
  have sw : V 0=V 1 ∧ V 2=W 2 ∧ V 3=W 3 ∧ Z 2=Z 3 ∧ W 0=Z 0 ∧ W 1=Z 1 ∨
      V 2=V 3 ∧ V 0=W 0 ∧ V 1=W 1 ∧ Z 0=Z 1 ∧ W 2=Z 2 ∧ W 3=Z 3 := by
    cases s
    · exact .inl ⟨v,l 2 (by decide) (by decide),l 3 (by decide) (by decide),z,
        k 0 (by decide) (by decide),k 1 (by decide) (by decide)⟩
    exact .inr ⟨v,l 0 (by decide) (by decide),l 1 (by decide) (by decide),z,
      k 2 (by decide) (by decide),k 3 (by decide) (by decide)⟩
  clear a b c l k e v z
  refine ⟨X 0,?_,?_,?_,?_,?_,?_⟩ <;> unfold Uniform <;> apply four <;> grind

def mirror (L : Board a π B n 4) (t : ℕ) (s : Bool) (r : A → Prop) (w : A) :=
  (π w=L.col t ∧ ¬r w) ∨ (π w≠L.col t ∧ give L (shortH 4 t s) w)

variable {M : Board a π B n 4} {s : Bool}

lemma mir_off (w : A) (h : π w≠M.col t) :
    mirror M t s r w ↔ give M (shortH 4 t s) w := by simp [mirror,h]

lemma mir_at (j) (g : Gate a π C r (M.col 0) (M.col t)) (z : r (M.pos t 0)) :
    mirror M t s r (M.pos t j) ↔ ¬Even j.val := by
  simp [mirror,M.proj]
  rw [M.progress,g.strip.mul z]
  simp

lemma mir_pay (ht : 3 ≤ t) (st : t+3 ≤ n) (h : Track M (shortH 4 t s) C r 0 t)
    (z : r (M.pos t 0)) : Paid a B (send M (shortH 4 t s)) (mirror M t s r) := by
  intro w
  rw [←h.paid w]
  have cp : π (w-a)=π w := by simpa using (M.col_step (w-a)).symm
  by_cases e : π w=M.col t
  · obtain ⟨i,hi,j,rfl⟩ := M.onto w
    rw [M.proj] at e
    have := M.inj i t hi (by omega) e
    subst i
    rw [M.prev]
    have eq (k : Fin 4) : give M (shortH 4 t s) (M.pos t k) ↔ Even k.val := by
      rw [at_give hi,short_now,short_prev _ ht,and_iff_right (by omega : t+1 < n),
        and_iff_right (by omega : 0 < t)]
      fin_cases k <;> cases s <;> decide
    simp only [mir_at _ h.gate z,eq]
    have parity : Even (j-1).val ↔ ¬Even j.val := by fin_cases j <;> decide
    simp only [parity,ind]
    split_ifs <;> first | rfl | tauto
  rw [mir_off _ e,mir_off _ (by rw [cp];exact e)]

lemma mir_blue (ht : 3 ≤ t) (st : t+3 ≤ n) (od : Odd t) (en : Even n)
    (g : Gate a π C r (M.col 0) (M.col t)) (z : r (M.pos t 0)) (ev : Even M.twist.val) :
    Whole a B (send M (shortH 4 t s)) (mirror M t s r) := by
  intro F leg ve
  let v := fun i j => F (M.pos i j)
  let H := shortH 4 t s
  have ok (i : ℕ) (hi : i < n) (e : i≠t) (j) :
      mirror M t s r (M.pos i j) ↔ (i+1 < n ∧ j=H i) ∨ (0 < i ∧ j=H (i-1)) := by
    rw [mir_off _ (by rw [M.proj]; exact fun k => e (M.inj i t hi (by omega) k))]
    exact at_give hi
  have plain (i : ℕ) (u : i+1 < n) (l : i≠t) (k : i+1≠t) :
      Cap (H i) (v i) (v (i+1)) := by
    apply fullCap leg ve u
    · exact (ok i (by omega) l _).mpr (.inl ⟨u,rfl⟩)
    exact (ok _ u k _).mpr (.inr ⟨by omega,rfl⟩)
  obtain ⟨tail,after⟩ := short_tail (v:=v) (s:=s) M.width st od en
    (fun i h k => plain i k (by omega) (by omega))
  have o := Nat.odd_iff.mp od
  have first (i) (_ : 0 ≤ i) (ki : i < t-2) :
      Cap (slot 4 (zig 0 1 (i-0))) (v i) (v (i+1)) := by
    simpa [H,shortH,show i+1 < t by omega] using plain i (by omega) (by omega) (by omega)
  obtain ⟨a,front⟩ := run M.width (by omega) (by rw [Nat.odd_iff];omega) (by omega) first
  have b := plain (t-2) (by omega) (by omega) (by omega)
  have h1 : H (t-2)=slot 4 1 := by
    simp [H,shortH,show t-2+1 < t by omega,zig,show ¬Even (t-2) by rw [Nat.even_iff];omega]
  rw [h1,show t-2+1=t-1 by omega] at b
  have leftv : v (t-1) (slot 4 (left s))=v (t-1) (slot 4 (left s)+1) := by
    unfold v
    rw [←M.up]
    apply ve
    exact (ok _ (by omega) (by omega) _).mpr (.inl ⟨by omega,(short_prev _ ht).symm⟩)
  have l (j : Fin 4) (u : j≠slot 4 (left s)) (k : j≠slot 4 (left s)+1) :
      v (t-1) j=v t j := by
    have w := follow leg (t-1) (by omega) j (fun _ => by rw [short_prev _ ht];exact ⟨u,k⟩)
    rw [Nat.sub_add_cancel (by omega)] at w
    exact w
  have rightv : v (t+1) (slot 4 (right s))=v (t+1) (slot 4 (right s)+1) := by
    unfold v
    rw [←M.up]
    apply ve
    exact (ok _ (by omega) (by omega) _).mpr (.inr ⟨by omega,(short_now _).symm⟩)
  have k (j : Fin 4) (u : j≠slot 4 (right s)) (l : j≠slot 4 (right s)+1) :
      v t j=v (t+1) j :=
    follow leg t (by omega) j (fun _ => by rw [short_now];exact ⟨u,l⟩)
  have mid (j : Fin 4) (h : ¬Even j.val) : v t j=v t (j+1) := by
    unfold v
    rw [←M.up]
    exact ve _ ((mir_at _ g z).mpr h)
  obtain ⟨r0,xx,uu,vv,ww,zz,yy⟩ := turn4 s (v 0) (v (t-2)) (v (t-1)) (v t) (v (t+1))
    (v (n-1)) _ ev (wrap leg) a b leftv l (mid 1 (by decide)) (mid 3 (by decide)) rightv k tail
  apply made (L:=M) (z:=r0)
  intro i hi
  rcases (show i ≤ t-2 ∨ i=t-1 ∨ i=t ∨ t+1 ≤ i by omega) with h|h|h|h
  · exact front _ xx uu i (by omega) h
  · subst i;exact vv
  · subst i;exact ww
  exact after _ zz yy i h (by omega)

theorem fourCase (ht : 3 ≤ t) (st : t+3 ≤ n) (od : Odd t) (en : Even n)
    (ev : Even M.twist.val)
    (fib : Fibers a π 4) (w : Frame a B C G) (b : Cover a π B p)
    (c : Cover a π C q) (hn : n=Fintype.card Q)
    (g : Gate a π C r (M.col 0) (M.col t)) (beg : r (M.pos 0 0))
    (stop : r (M.pos t 0)) : PermDecomp G 3 := by
  obtain ⟨i,hi,j,e⟩ := M.onto (C (M.pos 0 0))
  have ii := M.inj i t hi (by omega) ((M.proj i j).symm.trans
    ((congrArg π e).trans ((g.step _).mp (M.proj _ _))))
  subst i
  have evj : Even j.val := by
    have h : r (M.pos t j) := by rw [e,g.strip.flat];exact beg
    rwa [M.progress,g.strip.mul stop] at h
  obtain ⟨s,eq⟩ : ∃ s, j=slot 4 (right s) := by
    rw [Nat.even_iff] at evj
    rcases (show j=0 ∨ j=2 by omega) with rfl|rfl
    · exact ⟨true,by decide⟩
    exact ⟨false,by decide⟩
  have tr := short_track s ht st od g beg
  refine tr.realize fib w b c hn (mir_pay ht st tr stop) (fun w => mir_off w)
    (fun k k0 => ?_) (.inr ⟨rfl,?_,?_⟩) (mir_blue ht st od en g stop ev)
  · simp [mirror,M.proj] at k0
    exact k0
  · rw [short_now,short_zero _ ht,←eq,e,show slot 4 0=0 by decide]
  intro k
  rw [short_now,short_prev _ ht]
  fin_cases k <;> cases s <;> decide
lemma odd_step (p q : Perm Q) (hp : p.IsCycleOn Set.univ) (hq : q.IsCycleOn Set.univ)
    (x : Q) (hn : n=Fintype.card Q) (h6 : 6 ≤ n) (he : Even n)
    (sep : ∀ y, q y≠p y ∧ q y≠p⁻¹ y) :
    ∃ y t, 3 ≤ t ∧ t+3 ≤ n ∧ Odd t ∧ (p^t) y=q y := by
  have ret (z : Q) : (p^n) z=z := by
    rw [hn,←Finset.card_univ,(circ hp).pow_card_apply (mem_univ _)]
  have nc : n=(univ : Finset Q).card := hn.trans card_univ.symm
  by_contra! bad
  have step (y : Q) : ∃ t < n, Even t ∧ q y=(p^t) y := by
    obtain ⟨t,ht,r⟩ := (circ hp).exists_pow_eq (mem_univ y) (mem_univ (q y))
    rw [←nc] at ht
    refine ⟨t,ht,?_,r.symm⟩
    rcases Nat.even_or_odd t with a|a
    · exact a
    have o := Nat.odd_iff.mp a
    have b := Nat.even_iff.mp he
    have ne : t≠1 := by
      rintro rfl
      exact (sep y).1 (by simpa using r.symm)
    have endt : t+1≠n := by
      intro u
      apply (sep y).2
      apply p.injective
      rw [←r,←Perm.mul_apply,←pow_succ',u,ret]
      simp
    exact (bad y t (by omega) (by omega) a r).elim
  have all (k : ℕ) : ∃ i < n, Even i ∧ (q^k) x=(p^i) x := by
    induction k with
    | zero => exact ⟨0,by omega,by simp,by simp⟩
    | succ k ih =>
      obtain ⟨i,hi,ei,v⟩ := ih
      obtain ⟨j,hj,ej,g⟩ := step ((q^k) x)
      rw [pow_succ',Perm.mul_apply,g,v,←Perm.mul_apply,←pow_add]
      by_cases l : j+i < n
      · exact ⟨_,l,ej.add ei,rfl⟩
      refine ⟨j+i-n,by omega,?_,?_⟩
      · rw [Nat.even_iff] at ei ej he ⊢;omega
      conv => lhs;rw [show j+i=j+i-n+n by omega,pow_add,Perm.mul_apply,ret]
  obtain ⟨k,_,e⟩ := (circ hq).exists_pow_eq (mem_univ x) (mem_univ (p x))
  obtain ⟨i,hi,r,w⟩ := all k
  have eq : i=1 := by
    apply (circ hp).injOn_pow_apply (mem_univ x)
    · change i < (univ : Finset Q).card;omega
    · change 1 < (univ : Finset Q).card;omega
    change (p^i) x=(p^1) x
    rw [←w,e,pow_one]
  rw [Nat.even_iff] at r
  omega

theorem close (fib : Fibers a π m) (w : Frame a B C G)
    (b : Cover a π B p) (c : Cover a π C q) (sep : ∀ y, q y≠p y ∧ q y≠p⁻¹ y)
    (hn : n=Fintype.card Q) (h6 : 6 ≤ n) (he : Even n) (em : Even m)
    (hu : (B^n) 0=0+rung fib.size u) (hd : count u=2 ∨ count u=4)
    (h : Stripe a C r) : PermDecomp G 3 := by
  obtain ⟨y,t,ht,stop,odd,ey⟩ := odd_step p q b.cyc c.cyc (π 0) hn h6 he sep
  obtain ⟨o,rfl⟩ := fib.onto y
  obtain ⟨L,tw,po,co⟩ := b.build fib hn (by omega) o (b.orbit fib hn (by omega) 0 hu o)
  have pr : q (L.col 0)=L.col t := by simp [co,ey]
  obtain ⟨R,st,init⟩ := h.adjust (L.pos 0 0)
  have gate : Gate a π C R (L.col 0) (L.col t) := by
    refine ⟨st,L.col_step,fun x => ?_,fun l => ?_⟩
    · rw [c.proj,←pr,q.injective.eq_iff]
    have := L.inj _ _ (by omega) (by omega) l
    omega
  have law := (count_law fib.width u).1
  have small : LowLaw L.twist (count u) := by rw [tw];exact law
  by_cases z : R (L.pos t 0)
  · by_cases k : m=4
    · subst m
      have et : Even L.twist.val := by
        rw [tw]
        apply even_iff_two_dvd.mpr
        exact dvd_trans (by rcases hd with h|h <;> rw [h] <;> decide : 2 ∣ count u)
          ((law u).mp (mem_zmultiples u))
      exact fourCase ht stop odd he et fib w b c hn gate init z
    have six : 6 ≤ m := by have := fib.width;rw [Nat.even_iff] at em;omega
    obtain ⟨M,mt,mp,mc⟩ := b.build fib hn (by omega) (B⁻¹ o)
      (b.orbit fib hn (by omega) 0 hu _)
    have shift (i j) : M.pos (i+1) j=L.pos i j := by
      rw [mp,po,pow_succ,Perm.mul_apply];simp
    have proj (i) : M.col (i+1)=L.col i := by rw [←M.proj _ 0,shift,L.proj]
    have alt : Gate a π C R (M.col 1) (M.col (t+1)) := by
      rw [proj 0,proj t];exact gate
    exact longCase ht stop odd he (d:=count u) (by rw [mt];exact law) hd em six fib w b c hn
      alt (by rw [shift 0];exact init) (by rw [shift];exact z)
  exact shortCase ht stop odd he small hd em fib w b c hn gate init z
end LiftSix.Row
end RowCase
