import Mathlib
import Conjectures.AbelianCayleyHamilton.FourRegularComplete
namespace WideCase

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

namespace LiftSix
namespace Wide
open scoped Fin.CommRing
open GridAux Finset Equiv HamDecomp SimpleGraph AddSubgroup
variable {m n d i t : ℕ} [NeZero m] {e : Bool} {j : Fin m} {u : Fin m}

def line (d : ℕ) (e : Bool) (j : Fin m) :=
  3 ≤ j.val ∧ j.val+1 < d ∧ (Even j.val ↔ e=true)

omit [NeZero m] in
lemma exclusive (h : line d e j) : ¬line d (!e) j := by
  intro w
  have a := h.2.2
  have b := w.2.2
  cases e <;> simp_all

omit [NeZero m] in
lemma side (lo : 3 ≤ j.val) (hi : j.val+1<d) : line d e j ∨ line d (!e) j := by
  by_cases a : Even j.val ↔ e=true
  · exact .inl ⟨lo,hi,a⟩
  exact .inr ⟨lo,hi,by cases e <;> simp_all⟩

structure Span (d : ℕ) (e : Bool) (X Y : Vec m) : Prop where
  cross : ∀ i, ¬line d e i → ¬line d e (i-1) → X i = Y i
  both : ∀ i, line d e i → X i = X (i+1) ∧ Y i = Y (i+1)

def box (e : Bool) : Fin m := if e then 1 else 1+1

lemma val_box (hm : 6 ≤ m) (e : Bool) : (box e:Fin m).val=if e then 1 else 2 := by
  cases e
  · exact val_two (by omega)
  exact val_one (by omega)

lemma box_pair (hm : 6 ≤ m) (e : Bool) : (box e : Fin m)≠box (!e) := by
  intro k;have h := congrArg Fin.val k
  rw [val_box hm,val_box hm] at h
  cases e <;> simp at h

lemma box_small (hm : 6 ≤ m) (e : Bool) :
    1 ≤ (box e:Fin m).val ∧ (box e:Fin m).val ≤ 2 := by
  rw [val_box hm];split <;> omega

lemma alternate (h : 6 ≤ m) (i : Fin m) (hc : 1 ≤ i.val) (ht : i.val ≤ 2) (e : Bool) :
    i=box e ∨ i=box (!e) := by
  simp only [Fin.ext_iff,val_box h]
  cases e <;> simp <;> omega

variable {X A B C D : Vec m}

set_option maxHeartbeats 2000000 in
lemma five (lo : 6 ≤ d) (hi : d ≤ m) (law : LowLaw u d)
    (a : Cap 0 X A) (b : Cap (box e) A B) (c : Cap (box (!e)) B C)
    (p : Span d e C D) (q : Span d (!e) D (fun j => X (j+u))) :
    Uniform X (X 0) ∧ Uniform A (X 0) ∧ Uniform B (X 0) ∧
      Uniform C (X 0) ∧ Uniform D (X 0) := by
  have hm : 6 ≤ m := by omega
  have k := box_small hm e
  have k' := box_small hm (!e)
  have h0 : (0:Fin m).val=0 := rfl
  have h1 := val_next (j:=(0:Fin m)) (by omega)
  have h2 := val_next (j:=box e) (m:=m) (by omega)
  have h3 := val_next (j:=box (!e)) (m:=m) (by omega)
  have per : Function.Periodic X u := by
    apply invariant law
    intro j lt
    have v := Fin.val_sub_one_of_ne_zero (show j≠0 by omega)
    have out (z : Bool) : ¬line d z j ∧ ¬line d z (j-1) := by unfold line;omega
    exact (a.straight j (by omega) (by omega)).trans
      ((b.straight j (by omega) (by omega)).trans ((c.straight j (by omega) (by omega)).trans
        ((p.cross j (out e).1 (out e).2).trans (q.cross j (out _).1 (out _).2))))
  let flat (j : Fin m) := X j=A j ∧ A j=B j ∧ B j=C j ∧ C j=D j ∧ D j=X j
  have step (j : Fin m) (prev : j=0 ∨ flat (j-1)) : flat j := by
    have cap (i : Fin m) {V W : Vec m} (s : Cap i V W)
        (sz : i.val+1 < m) (last : flat i → V i=W i) (ne : j≠i) : V j=W j := by
      by_cases t : j=i+1
      · have f : flat i := by
          rcases prev with z|z
          · have v := val_next (j:=i) sz
            rw [←t,z,Fin.val_zero] at v;omega
          rwa [t,add_sub_cancel_right] at z
        rw [t,←s.left,←s.right,last f]
      exact s.straight j ne t
    have span (z : Bool) {V W : Vec m} (s : Span d z V W)
        (old : flat (j-1) → V (j-1)=W (j-1)) (ne : ¬line d z j) : V j=W j := by
      by_cases l : line d z (j-1)
      · have f : flat (j-1) := by
          rcases prev with k|k
          · have a := l.2.1
            rw [k,Fin.val_sub,val_one (by omega),Fin.val_zero,add_zero,
              Nat.mod_eq_of_lt (by omega)] at a;omega
          exact k
        have x := (s.both _ l).1
        have y := (s.both _ l).2
        rw [sub_add_cancel] at x y
        rw [←x,←y,old f]
      exact s.cross j ne l
    have a₁ := cap _ a (by omega) (fun h => h.1)
    have b₁ := cap _ b (by omega) (fun h => h.2.1)
    have c₁ := cap _ c (by omega) (fun h => h.2.2.1)
    have p₁ := span _ p (fun h => h.2.2.2.1)
    have q₁ : ¬line d (!e) j → D j=X j := by
      intro v
      exact (span _ q (fun h => h.2.2.2.2.trans (per _).symm) v).trans (per _)
    have r : j=0 → j≠box e ∧ j≠box (!e) := by omega
    have t : j=box e → j≠box (!e) := fun h g => box_pair hm _ (h.symm.trans g)
    unfold flat
    by_cases h : line d e j
    · have := h.1
      have l := exclusive h
      grind
    by_cases h' : line d (!e) j
    · have := h'.1
      grind
    grind
  have all (j : Fin m) : flat j := by
    obtain ⟨i,hi⟩ := j
    induction i with
    | zero => exact step _ (.inl rfl)
    | succ i ih =>
      apply step
      right
      have t : (⟨i+1,hi⟩:Fin m)-1=⟨i,by omega⟩ := by
        ext
        rw [Fin.val_sub_one_of_ne_zero (by intro w;have := congrArg Fin.val w;simp at this)]
        simp
      rw [t];exact ih _
  have x : Uniform X (X 0) := by
    apply spread (by omega) law per
    intro j hj
    have f := all j
    have g := all (j+1)
    unfold flat at f g
    by_cases z : j=0
    · rw [z];exact a.left
    by_cases y : j.val ≤ 2
    · have nz : j.val≠0 := fun h => z (Fin.ext h)
      rcases alternate hm j (by omega) y e with k|k
      · have := b.left;grind
      have := c.left;grind
    rcases side (e:=e) (by omega) hj with k|k
    · have := (p.both _ k).1;grind
    have := (q.both _ k).1;grind
  refine ⟨x,?_,?_,?_,?_⟩ <;> intro i <;> have f := all i <;> have := x i <;> unfold flat at f <;> grind

def pre (i : ℕ) : ℤ := if Even i then 0 else 1

def front (t : ℕ) (e : Bool) (i : ℕ) : Fin m :=
  if i+1=t then box (!e) else if i+2=t then box e else (pre i : Fin m)

def root (e : Bool) : ℤ := if e then 4 else 3

def post (e : Bool) (i : ℕ) : ℤ := if Even i then root (!e) else root e

def atRow (n t d : ℕ) (e : Bool) (i : ℕ) (j : Fin m) :=
  i+1 < n ∧ ((i < t ∧ j=front t e i) ∨ (i=t ∧ line d e j) ∨
    (i=t+1 ∧ line d (!e) j) ∨ (t+1 < i ∧ j=(post e i:Fin m)))

structure Bounds (n t d m : ℕ) : Prop where
  low : 6 ≤ d
  high : d ≤ m
  ev : Even d
  beg : 3 ≤ t
  stop : t+3 ≤ n
  odd : Odd t
  even : Even n

lemma root_val (hm : 6 ≤ m) (e : Bool) : (root e:Fin m).val = if e then 4 else 3 := by
  cases e <;> norm_num [root,Fin.val_natCast,Nat.mod_eq_of_lt (show 4 < m by omega),
    Nat.mod_eq_of_lt (show 3 < m by omega)]

lemma root_diff (hm : 6 ≤ m) (e : Bool) : (root e:Fin m) ≠ (root (!e):Fin m) := by
  intro h;have := congrArg Fin.val h
  rw [root_val hm,root_val hm] at this;cases e <;> simp at this

lemma base_line (hm : 6 ≤ m) (hd : 6 ≤ d) (e : Bool) : line d e (root e:Fin m) := by
  rw [line,root_val hm,Nat.even_iff]
  cases e <;> norm_num <;> omega

lemma Bounds.early (h : Bounds n t d m) (k : i < t) :
    atRow n t d e i j ↔ j=front t e i := by
  have := h.stop
  unfold atRow
  simp [k,show i+1 < n by omega,show i≠t by omega,show i≠t+1 by omega,show ¬t+1 < i by omega]

lemma Bounds.one (h : Bounds n t d m) : atRow n t d e t j ↔ line d e j := by
  have := h.stop
  simp [atRow,show t+1 < n by omega]

lemma Bounds.two (h : Bounds n t d m) : atRow n t d e (t+1) j ↔ line d (!e) j := by
  have := h.stop
  simp [atRow,show t+1+1 < n by omega]

lemma Bounds.late (h : Bounds n t d m) (k : t+1 < i) (l : i+1 < n) :
    atRow n t d e i j ↔ j=(post e i:Fin m) := by
  have := h.stop
  simp [atRow,k,l,show ¬i < t by omega,show i≠t by omega,show i≠t+1 by omega]

lemma Bounds.succ (h : Bounds n t d m) (z : atRow n t d e i j) : ¬atRow n t d e i (j+1) := by
  have hm := h.low.trans h.high
  have ne := (three_ne (by omega : 3 ≤ m) j).1
  have hi := z.1
  have l (p : Bool) (b : line d p j) : ¬line d p (j+1) := by
    intro f
    have := h.high
    have := b.2.1
    have r := b.2.2.trans f.2.2.symm
    rw [val_next (by omega),Nat.even_add_one] at r;tauto
  rcases (show i < t ∨ i=t ∨ i=t+1 ∨ t+1 < i by omega) with k|rfl|rfl|k
  · rw [h.early k] at z ⊢;exact fun w => ne (z.trans w.symm)
  · rw [h.one] at z ⊢;exact l _ z
  · rw [h.two] at z ⊢;exact l _ z
  rw [h.late k hi] at z ⊢;exact fun w => ne (z.trans w.symm)

lemma Bounds.diff (h : Bounds n t d m) (e : Bool) (k : i+1 < t) :
    (front t e i : Fin m) ≠ front t e (i+1) := by
  have hm := h.low.trans h.high
  have odd := Nat.odd_iff.mp h.odd
  by_cases z : i+2=t
  · rw [front,ite_eq_right (by omega),ite_eq_left z,front,ite_eq_left z]
    exact box_pair hm _
  by_cases a : i+3=t
  · rw [front,ite_eq_right (by omega),ite_eq_right z,front,ite_eq_right z,ite_eq_left a]
    have b := box_small hm e
    simp only [pre,ite_eq_left (show Even i from Nat.even_iff.mpr (by omega)),Int.cast_zero]
    intro e;rw [←e,Fin.val_zero] at b;omega
  have v : (0:Fin m) ≠ 1 := by
    intro u;have := congrArg Fin.val u
    rw [Fin.val_zero,val_one (by omega)] at this;omega
  by_cases b : Even i <;>
    simp [front,show i+1≠t by omega,z,a,pre,Nat.even_add_one,b,v,v.symm]

lemma Bounds.next (h : Bounds n t d m) (z : atRow n t d e i j) :
    ¬atRow n t d e (i+1) j := by
  have hm := h.low.trans h.high
  intro y
  rcases (show i+1 < t ∨ i+1=t ∨ i=t ∨ i=t+1 ∨ t+1 < i by omega) with k|k|k|k|k
  · exact h.diff e k (((h.early (by omega)).mp z).symm.trans ((h.early k).mp y))
  · rw [h.early (by omega),front,ite_eq_left k] at z
    rw [k,h.one,z] at y
    have := y.1;have := box_small hm (!e);omega
  · rw [k,h.one] at z
    rw [k,h.two] at y
    exact exclusive z y
  · subst i
    rw [h.two] at z
    have u := (h.late (by omega) y.1).mp y
    have o := Nat.odd_iff.mp h.odd
    rw [post,ite_eq_right (show ¬Even (t+1+1) by rw [Nat.even_iff];omega)] at u
    rw [u] at z
    exact exclusive (base_line hm h.low e) z
  have a := (h.late k z.1).mp z
  have b := (h.late (by omega) y.1).mp y
  have t' := a.symm.trans b
  by_cases v : Even i <;> simp [post,v,Nat.even_add_one,root_diff hm e,(root_diff hm e).symm] at t'

end Wide
end LiftSix
namespace LiftSix
namespace Wide
open Equiv GridAux Finset HamDecomp SimpleGraph AddSubgroup
open scoped Fin.CommRing
variable {m n d i t : ℕ} [NeZero m] {e : Bool} {j : Fin m}
variable {A Q : Type} [AddCommGroup A] {a : A} {π : A → Q}
  {B C : Perm A} {p q : Perm Q} {G : SimpleGraph A} {r : A → Prop}
  {L : Board a π B n m}

def cuts (L : Board a π B n m) (t d : ℕ) (e : Bool) (x : A) :=
  ∃ i j, atRow n t d e i j ∧ x=L.pos i j

def give (L : Board a π B n m) (t d : ℕ) (e : Bool) (x : A) :=
  cuts L t d e x ∨ cuts L t d e (B⁻¹ x)

def send (L : Board a π B n m) (t d : ℕ) (e : Bool) (x : A) :=
  cuts L t d e x ∨ cuts L t d e (x-a)

lemma cut_at (hi : i < n) : cuts L t d e (L.pos i j) ↔ atRow n t d e i j := by
  constructor
  · rintro ⟨t,w,g,eq⟩
    have := g.1
    obtain ⟨rfl,rfl⟩ := L.exact hi (by omega) eq
    exact g
  exact fun g => ⟨i,j,g,rfl⟩

lemma given_at (hi : i < n-1) :
    give L t d e (L.pos (i+1) j) ↔ atRow n t d e (i+1) j ∨ atRow n t d e i j := by
  rw [give,cut_at (by omega),←L.along]
  simp only [Perm.inv_def,symm_apply_apply,cut_at (show i < n by omega)]

lemma give_zero (w : Bounds n t d m) (h : give L t d e (L.pos 0 j)) : j=0 := by
  rcases h with u|⟨i,k,g,eq⟩
  · have := w.stop;have := w.beg
    simpa [front,show 0+1≠t by omega,show 0+2≠t by omega,pre] using (w.early (show 0 < t by omega)).mp ((cut_at (by omega)).mp u)
  have := g.1
  have a := B.symm_apply_eq.mp eq
  rw [L.along] at a
  have := (L.exact (by omega) (by omega) a).1
  omega

structure Plan (L : Board a π B n m) (C : Perm A) (r : A → Prop) (t d : ℕ) (e : Bool) : Prop where
  b : Bounds n t d m
  law : LowLaw L.twist d
  gate : Gate a π C r (L.col 0) (L.col t)
  beg : r (L.pos 0 0)
  last : ∀ j, (Even j.val ↔ e=true) → ¬r (L.pos t j)

lemma box_end (hm : 6 ≤ m) : (Even (box (!e) : Fin m).val ↔ e=true) := by
  rw [val_box hm];cases e <;> decide

lemma ending (h : Bounds n t d m) (e : Bool) : (front t e (t-1) : Fin m)=box (!e) := by
  have := h.beg
  simp [front,show t-1+1=t by omega]

lemma initial (h : Bounds n t d m) (e : Bool) : (front t e 0 : Fin m)=0 := by
  have := h.beg
  simp [front,pre,show 1≠t by omega,show 2≠t by omega]

lemma Plan.paid (h : Plan L C r t d e) : Paid a B (send L t d e) (give L t d e) := by
  have pay : Paid a B (fun _ => False) (fun _ => False) := fun _ => rfl
  have v (x) (hx : cuts L t d e x) : ¬cuts L t d e (x+a) := by
    obtain ⟨i,j,hj,rfl⟩ := hx
    have := hj.1
    rw [L.up,cut_at (by omega)]
    exact h.b.succ hj
  have w (x) (hx : cuts L t d e x) : ¬cuts L t d e (B x) := by
    obtain ⟨i,j,hj,rfl⟩ := hx
    have := hj.1
    rw [L.along,cut_at (by omega)]
    exact h.b.next hj
  simpa only [Paid,lost,used,false_or,send,give] using add_marks (M:=cuts L t d e) pay L.comm
    (fun x hx => ⟨id,id,v x hx⟩) (fun x hx => ⟨id,id,w x hx⟩)

lemma Plan.free (h : Plan L C r t d e) (x : A) (u : give L t d e x) :
    ¬bar π r (L.col 0) (L.col t) x := by
  have stop := h.b.stop
  have beg := h.b.beg
  obtain ⟨i,hi,j,rfl⟩ := L.onto x
  rintro (⟨k,v⟩|⟨k,v⟩)
  · rw [L.proj] at k
    have := L.inj _ _ hi (by omega) k
    subst i
    rw [give_zero h.b u] at v
    exact v h.beg
  rw [L.proj] at k
  have := L.inj _ _ hi (by omega) k
  subst i
  apply h.last j _ v
  have a := given_at (L:=L) (d:=d) (t:=t) (e:=e) (j:=j) (i:=t-1) (by omega)
  rw [show t-1+1=t by omega,h.b.one,h.b.early (by omega),ending h.b] at a
  rcases a.mp u with z|z
  · exact z.2.2
  rw [z]
  exact box_end (h.b.low.trans h.b.high)
def trail (e : Bool) (k : ℕ) := if Even k then root (!e) else root e

lemma trail0 (e : Bool) : trail e 0=root (!e) := by simp [trail]
lemma trail1 (e : Bool) : trail e 1=root e := by simp [trail]

lemma pull {Z : Vec m} {l : ℕ} (W : ℕ → Vec m) (hm : 6 ≤ m) (hd : 6 ≤ d) (dm : d ≤ m)
    (hl : Even l) (first : Span d (!e) Z (W 1))
    (steps : ∀ i, 1 ≤ i → i ≤ l → Cap (trail e i : Fin m) (W i) (W (i+1))) :
    Span d (!e) Z (W (l+1)) ∧
      (∀ s, Uniform (W (l+1)) s → ∀ i, 1 ≤ i → i ≤ l+1 → Uniform (W i) s) := by
  let U (i : ℕ) := if i=0 then W 1 else W i
  have rule (i) (h : 1 ≤ i) : U i=W i := ite_eq_right (by omega)
  have r0 : U 0=W 1 := by simp [U]
  have adj (i) (_ : i<l) : trail e (i+1)=trail e i+1 ∨ trail e i=trail e (i+1)+1 := by
    cases e <;> by_cases w : Even i <;> norm_num [trail,Nat.even_add_one,root,w]
  have caps (i : ℕ) (hi : i ≤ l) : Cap (trail e i : Fin m) (U i) (U (i+1)) := by
    rw [rule (i+1) (by omega)]
    by_cases k : i=0
    · subst i
      rw [r0,trail0]
      have t := (first.both _ (base_line hm hd (!e))).2
      exact ⟨t,t,fun _ _ _ => rfl⟩
    rw [rule _ (by omega)]
    exact steps _ (by omega) hi
  obtain ⟨q,ex⟩ := trace_close (by omega : 3 ≤ m) l (trail e) U
    (by simp [trail,hl]) adj caps
  rw [r0,rule _ (by omega),trail0] at q
  let j : Fin m := root (!e)
  have li : line d (!e) j := base_line hm hd _
  have lift (x : Fin m) (z : ¬line d (!e) x) (w : ¬line d (!e) (x-1)) :
      Z x=W (l+1) x := by
    refine (first.cross x z w).trans (q.straight _ (fun k => z (k ▸ li)) ?_)
    intro eq
    apply w
    rw [eq,add_sub_cancel_right];exact li
  constructor
  · refine ⟨lift,fun x v => ⟨(first.both _ v).1,?_⟩⟩
    by_cases eq : x=j
    · rw [eq];exact q.right
    have sep (p k : Fin m) (a : line d (!e) p) (b : line d (!e) k) : p≠k+1 := by
      intro t
      have w := a.2.2.trans b.2.2.symm
      rw [t,show Even (k+1).val ↔ ¬Even k.val by
        rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < m by omega)]
        by_cases c : k.val+1 < m
        · rw [Nat.mod_eq_of_lt c,Nat.even_add_one]
        have := b.2.1;omega] at w
      tauto
    have f := q.straight x eq (sep x j v li)
    have g := q.straight (x+1) (sep j x li v).symm (by simpa using eq)
    rw [←f,←g];exact (first.both _ v).2
  intro s last i lo hi
  have sta : Uniform (W 1) s := by
    by_cases z : l=0
    · subst l;exact last
    have b := (steps 1 le_rfl (by omega)).left
    rw [trail1] at b
    have e0 := root_val hm e
    have e1 := root_val hm (!e)
    have v : W 1 j=s := by
      by_cases h : e=true
      · have v : (root e:Fin m)=j+1 := by
          apply Fin.ext;unfold j;rw [e0,val_next (by rw [e1];simp [h];omega),e1];simp [h]
        rw [v] at b
        rw [show W 1 j=W 1 (j+1) from q.left,b]
        exact (q.straight _ (three_ne (by omega : 3 ≤ m) j).2.2.symm
          (three_ne (by omega : 3 ≤ m) j).2.1.symm).trans (last _)
      have v : j=(root e:Fin m)+1 := by
        apply Fin.ext;unfold j;rw [e1,val_next (by rw [e0];split <;>omega),e0]
        cases e <;> simp_all
      rw [v,←b]
      apply Eq.trans _ (last (root e:Fin m))
      apply q.straight
      · exact root_diff hm e
      change (root e:Fin m)≠j+1
      rw [v]
      exact (three_ne (by omega : 3 ≤ m) _).2.2
    intro k
    by_cases r : k=j
    · rwa [r]
    by_cases y : k=j+1
    · rw [y,←show W 1 j=W 1 (j+1) from q.left];exact v
    exact (q.straight k r y).trans (last _)
  rw [←rule i lo]
  apply ex s _ _ i hi
  · rw [r0];exact sta
  rw [rule _ (by omega)];exact last

lemma Plan.blue (h : Plan L C r t d e) : Whole a B (send L t d e) (give L t d e) := by
  intro F leg vert
  let V (i : ℕ) (j : Fin m) := F (L.pos i j)
  have both (i j) (a : atRow n t d e i j) :
      V i j=V i (j+1) ∧ V (i+1) j=V (i+1) (j+1) := by
    have b : cuts L t d e (L.pos i j) := ⟨i,j,a,rfl⟩
    unfold V
    rw [←L.up,←L.up,←L.along]
    exact ⟨vert _ (.inl b),vert _ (.inr (by simpa))⟩
  have straight (i) (hi : i < n) (j) (z : ¬atRow n t d e i j) (b : ¬atRow n t d e i (j-1)) :
      V i j=V (i+1) j := by
    unfold V
    rw [←L.along]
    apply leg
    rw [send,L.prev,cut_at hi,cut_at hi,not_or];exact ⟨z,b⟩
  have lo := h.b.low
  have hi := h.b.high
  have beg := h.b.beg
  have stop := h.b.stop
  have odd := Nat.odd_iff.mp h.b.odd
  have ev := Nat.even_iff.mp h.b.even
  have early (i) (k : i < t) : Cap (front t e i:Fin m) (V i) (V (i+1)) := by
    have c := both i _ ((h.b.early k).mpr rfl)
    refine ⟨c.1,c.2,fun j ne nt => straight _ (by omega) j ?_ ?_⟩
    · rwa [h.b.early k]
    rwa [h.b.early k,sub_eq_iff_eq_add]
  have head (i) (k : i ≤ t-3) : Cap (pre i:Fin m) (V i) (V (i+1)) := by
    simpa only [front,ite_eq_right (show i+1≠t by omega),ite_eq_right (show i+2≠t by omega)]
      using early i (by omega)
  have adj (i) (_ : i < t-3) : pre (i+1)=pre i+1 ∨ pre i=pre (i+1)+1 := by
    by_cases z : Even i <;> norm_num [pre,Nat.even_add_one,z]
  obtain ⟨a,ea⟩ := trace_close L.width (t-3) pre V
    (by simp [pre,show Even (t-3) by rw [Nat.even_iff];omega]) adj head
  rw [show (pre 0:Fin m)=0 by simp [pre]] at a
  rw [show t-3+1=t-2 by omega] at a ea
  have b := early (t-2) (by omega)
  have c := early (t-1) (by omega)
  rw [front,ite_eq_right (by omega),ite_eq_left (by omega),show t-2+1=t-1 by omega] at b
  rw [ending h.b,show t-1+1=t by omega] at c
  have p : Span d e (V t) (V (t+1)) :=
    ⟨fun j z b => straight _ (by omega) _ (mt h.b.one.mp z) (mt h.b.one.mp b),
      fun j a => both _ j (h.b.one.mpr a)⟩
  have q : Span d (!e) (V (t+1)) (V (t+2)) :=
    ⟨fun j z b => straight _ (by omega) _ (mt h.b.two.mp z) (mt h.b.two.mp b),
      fun j a => both _ j (h.b.two.mpr a)⟩
  let W (i : ℕ) := V (t+1+i)
  have tail (i) (k : 1 ≤ i) (l : i ≤ n-t-3) :
      Cap (trail e i:Fin m) (W i) (W (i+1)) := by
    have r : t+1 < t+1+i := by omega
    have s : t+1+i+1 < n := by omega
    have u : trail e i=post e (t+1+i) := by
      have w : Even (t+1+i) ↔ Even i := by rw [Nat.even_iff,Nat.even_iff];omega
      simp only [trail,post,w]
    have cc := both (t+1+i) _ ((h.b.late r s).mpr rfl)
    rw [u]
    refine ⟨cc.1,cc.2,fun j ne nt => straight _ (by omega) j ?_ ?_⟩
    · rwa [h.b.late r s]
    rwa [h.b.late r s,sub_eq_iff_eq_add]
  obtain ⟨last,ez⟩ := pull W (by omega : 6 ≤ m) lo hi
    (show Even (n-t-3) by rw [Nat.even_iff];omega) q tail
  have eq : W (n-t-3+1)=fun j => V 0 (j+L.twist) := by
    funext j
    have z (j : Fin m) : ¬atRow n t d e (n-1) j := fun u => by have := u.1;omega
    change V (t+1+(n-t-3+1)) j=_
    rw [show t+1+(n-t-3+1)=n-1 by omega,straight _ (by omega) _ (z _) (z _),
      Nat.sub_add_cancel (by omega)]
    exact congrArg F (L.seam j)
  rw [eq] at last
  obtain ⟨x,y,z,u,v⟩ := five lo hi h.law a b c p last
  have stop' : Uniform (W (n-t-3+1)) (V 0 0) := by rw [eq];exact fun j => x _
  have all (o : A) : F o=V 0 0 := by
    obtain ⟨i,l,j,rfl⟩ := L.onto o
    change V i j=_
    rcases (show i ≤ t-2 ∨ i=t-1 ∨ i=t ∨ i=t+1 ∨ t+2 ≤ i by omega) with k|k|k|k|k
    · exact ea _ x y _ k _
    · rw [k];exact z _
    · rw [k];exact u _
    · rw [k];exact v _
    have e := ez _ stop' (i-(t+1)) (by omega) (by omega) j
    unfold W at e
    rwa [show t+1+(i-(t+1))=i by omega] at e
  exact fun x y => (all x).trans (all y).symm

lemma zero_gap (v : Vec m) : ∑ j, gap v j=0 := by
  unfold gap
  rw [sum_sub_distrib,sub_eq_zero]
  exact Equiv.sum_comp (Equiv.addRight 1) v

lemma wipe (hd : 6 ≤ d) (hm : d ≤ m) (ho : Even d) (X : Vec m) (b : Bool)
    (out : ∀ j, ¬line d b j → gap X j=0)
    (mid : ∀ j : Fin m, 3 < j.val → j.val+2 < d → gap X j=0) (k : Fin m) : gap X k=0 := by
  let z : Fin m := if b then ⟨d-2,by omega⟩ else ⟨3,by omega⟩
  apply sub_eq_zero.mpr
  symm
  apply no_one_jump X z
  intro j ne
  have h : gap X j=0 := by
    by_cases l : line d b j
    · obtain ⟨lj,hj,p⟩ := l
      rw [Nat.even_iff] at p
      rw [Nat.even_iff] at ho
      by_cases zero : j.val=3
      · have eq : b≠true := fun a => by have := p.mpr a;omega
        exact (ne (Fin.ext (by rw [show z=⟨3,by omega⟩ by simp [z,eq]];exact zero))).elim
      by_cases last : j.val=d-2
      · have eq : b=true := p.mp (by omega)
        exact (ne (Fin.ext (by rw [show z=⟨d-2,by omega⟩ by simp [z,eq]];exact last))).elim
      exact mid j (by omega) (by omega)
    exact out j l
  exact (sub_eq_zero.mp h).symm

set_option maxHeartbeats 1000000 in
lemma lock (hd : 6 ≤ d) (hm : d ≤ m) (ho : Even d) (U V W : Vec m) (e : Bool)
    (s t : Fin m) (J : ℤ) (u : gap U s=J) (w : gap U t=J)
    (st : s≠t) (ns : ¬line d e s) (nt : ¬line d e t)
    (left : ∀ j, line d e j → gap U j=gap V j)
    (right : ∀ j, line d (!e) j → gap W j=gap V j)
    (outU : ∀ j, j≠s → j≠t → ¬line d e j → gap U j=0)
    (outW : ∀ j, ¬line d (!e) j → gap W j=0)
    (outV : ∀ j, ¬line d e j → ¬line d (!e) j → gap V j=0)
    (mid : ∀ j : Fin m, 3 < j.val → j.val+2<d → gap U j=gap W j) :
    J=0 ∧ (∀ j, gap U j=0) ∧ (∀ j, gap V j=0) ∧ (∀ j, gap W j=0) := by
  have sub (j : Fin m) : gap U j + gap W j - gap V j =
      (if j=s then J else 0)+(if j=t then J else 0) := by
    have a : j=s → gap U j=J := fun z => z.symm ▸ u
    have b : j=t → gap U j=J := fun z => z.symm ▸ w
    have c : j=s → ¬line d e j := fun z => z.symm ▸ ns
    have g : j=t → ¬line d e j := fun z => z.symm ▸ nt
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
    by_cases h : j=s
    · rw [h,u,z]
    by_cases h' : j=t
    · rw [h',w,z]
    exact outU _ h h' l
  have b := outW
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

lemma Plan.red (h : Plan L C r t d e) (c : Cover a π C q)
    (F : A → ℤ)
    (stay : ∀ x, ¬give L t d e x → ¬bar π r (L.col 0) (L.col t) x → F x=F (x+a))
    (bl : ∀ x, send L t d e x → F x=F (B x))
    (gr : ∀ x, π x=L.col 0 → F x=F (C x)) : ∀ x y, F x=F y := by
  let V (i : ℕ) (j : Fin m) := F (L.pos i j)
  have hd := h.b.low
  have dm := h.b.high
  have o := Nat.odd_iff.mp h.b.odd
  have st := h.b.beg
  have en := h.b.stop
  let H (i : ℕ) := (front t e i:Fin m)
  let J (i : ℕ) := gap (V i) (H i)
  have ht0 : H 0=0 := initial h.b e
  have join (i j) (u : atRow n t d e i j) :
      V i j=V (i+1) j ∧ V i (j+1)=V (i+1) (j+1) := by
    have m : cuts L t d e (L.pos i j) := ⟨i,j,u,rfl⟩
    have b := bl _ (.inl m)
    have a := bl (L.pos i j+a) (.inr (by simpa))
    rw [L.along] at b
    rw [L.up,L.along] at a
    exact ⟨b,a⟩
  have jump (i j) (u : atRow n t d e i j) : gap (V i) j=gap (V (i+1)) j := by
    unfold gap
    rw [(join _ _ u).1,(join _ _ u).2]
  have right (i) (hi : i < t) : gap (V (i+1)) (H i)=J i :=
    (jump i _ ((h.b.early hi).mpr rfl)).symm
  have middle (i : ℕ) (hi : i+1 < n) (nt : i+1≠t) (j : Fin m)
      (w : ¬atRow n t d e i j) (z : ¬atRow n t d e (i+1) j) : gap (V (i+1)) j=0 := by
    have x : L.col (i+1)≠L.col 0 := fun z => by
      have := L.inj _ _ (by omega) (by omega) z;omega
    have y : L.col (i+1)≠L.col t := fun z => by
      have := L.inj _ _ (by omega) (by omega) z;omega
    unfold gap V
    rw [←L.up,sub_eq_zero]
    exact (stay _ (by rw [given_at (by omega)];tauto) (by simp [bar,L.proj,x,y])).symm
  have interior (i) (hi : i+1 < t) (j : Fin m) (z : j≠H i) (w : j≠H (i+1)) :
      gap (V (i+1)) j=0 :=
    middle i (by omega) (by omega) j (mt (h.b.early (by omega)).mp z) (mt (h.b.early hi).mp w)
  have val (i : ℕ) (hi : i < t) : J i=if Even i then J 0 else -J 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have ne : H i ≠ H (i+1) := h.b.diff e hi
      have v := sums ne (interior i hi)
      change gap (V (i+1)) (H i)+J (i+1)=0 at v
      rw [right i (by omega),ih (by omega)] at v
      simp only [Nat.even_add_one]
      split_ifs at * <;> omega
  have send (j : Fin m) (k : Fin m) (e : C (L.pos 0 j)=L.pos t k) :
      gap (V 0) j=gap (V t) k := by
    have y := gr _ (L.proj 0 j)
    have z := gr _ ((L.col_step (L.pos 0 j)).trans (L.proj 0 j))
    rw [c.step,e,L.up,L.up] at z
    rw [e] at y
    unfold gap V
    rw [z,y]
  have src (k) : ∃ j, C (L.pos 0 j)=L.pos t k := by
    obtain ⟨i,hi,j,e⟩ := L.onto (C⁻¹ (L.pos t k))
    have ne : C (L.pos i j)=L.pos t k := by rw [e];simp
    have ii := L.inj i 0 hi (by omega) ((L.proj i j).symm.trans
      ((h.gate.step _).mpr (by rw [ne,L.proj])))
    exact ⟨j,ii ▸ ne⟩
  have dst (j) : ∃ k, C (L.pos 0 j)=L.pos t k := by
    obtain ⟨i,hi,k,e⟩ := L.onto (C (L.pos 0 j))
    have ii := L.inj i t hi (by omega) ((L.proj i k).symm.trans
      ((congrArg π e).trans ((h.gate.step _).mp (L.proj _ _))))
    exact ⟨k,by rw [←ii,e]⟩
  obtain ⟨k,ek⟩ := dst 0
  have rk : r (L.pos t k) := by rw [←ek,h.gate.strip.flat];exact h.beg
  have nk : ¬line d e k := fun l => h.last k l.2.2 rk
  have nk' : (box (!e) : Fin m)≠k :=
    fun g => h.last k (g ▸ box_end (h.b.low.trans h.b.high)) rk
  have uw : gap (V t) (box (!e))=J 0 := by
    have a := right (t-1) (by omega)
    rw [show t-1+1=t by omega,val _ (by omega),ite_eq_left (by rw [Nat.even_iff];omega),
      show H (t-1)=box (!e) from ending h.b e] at a
    exact a
  have ww : gap (V t) k=J 0 := by rw [←send _ _ ek];unfold J;rw [ht0]
  have outU (j) (ne : j≠box (!e)) (v : j≠k) (a : ¬line d e j) : gap (V t) j=0 := by
    by_cases b : r (L.pos t j)
    · obtain ⟨l,hl⟩ := src j
      have rl : r (L.pos 0 l) := by rwa [←hl,h.gate.strip.flat] at b
      rw [←send _ _ hl]
      unfold gap V
      rw [←L.up,sub_eq_zero]
      symm
      apply stay _ _ (by simp [bar,L.proj,h.gate.diff,rl])
      intro g
      exact v (L.rows _ (by rw [←hl,←ek,give_zero h.b g]))
    unfold gap V
    rw [←L.up,sub_eq_zero]
    symm
    apply stay _ _ (by simp [bar,L.proj,h.gate.diff.symm,b])
    have eq := given_at (L:=L) (i:=t-1) (d:=d) (e:=e) (t:=t) (j:=j) (by omega)
    rw [show t-1+1=t by omega,h.b.one,h.b.early (by omega),ending h.b] at eq
    rw [eq];tauto
  have outV (j) (a : ¬line d e j) (b : ¬line d (!e) j) : gap (V (t+1)) j=0 :=
    middle t (by omega) (by omega) j (mt h.b.one.mp a) (mt h.b.two.mp b)
  have tailfree (i : ℕ) (lo : t+1 < i) (hi : i+1 < n) (j : Fin m) :
      gap (V (i+1)) j=0 := by
    suffices a : ∀ z i : ℕ, n-i=z → t+1 < i → i+1 < n → ∀ j, gap (V (i+1)) j=0 from
      a (n-i) i rfl lo hi j
    intro z
    induction z using Nat.strong_induction_on with
    | ind z ih =>
      intro i eq lo hi j
      unfold gap
      rw [sub_eq_zero]
      symm
      apply no_one_jump _ (post e i : Fin m)
      intro k nk
      have hk : ¬atRow n t d e i k := mt (h.b.late lo (by omega)).mp nk
      by_cases u : atRow n t d e (i+1) k
      · have a := u.1
        have z := jump _ _ u
        rw [ih (n-(i+1)) (by omega) (i+1) rfl (by omega) a] at z
        exact (sub_eq_zero.mp z).symm
      exact (sub_eq_zero.mp (middle i (by omega) (by omega) k hk u)).symm
  have outW (j) (a : ¬line d (!e) j) : gap (V (t+2)) j=0 := by
    by_cases w : atRow n t d e (t+2) j
    · have u := w.1
      rw [jump _ _ w]
      exact tailfree _ (by omega) u j
    exact middle (t+1) (by omega) (by omega) j (mt h.b.two.mp a) w
  have across (j : Fin m) (lo : 3 < j.val) (hi : j.val+1 < d) :
      V t j=V (t+2) j := by
    have nz : j≠0 := by intro k;rw [k,Fin.val_zero] at lo;omega
    have l := Fin.val_sub_one_of_ne_zero nz
    have u : line d e (j-1) ↔ ¬(Even j.val ↔ e=true) := by
      rw [line,l,Nat.even_iff,Nat.even_iff];cases e <;> simp <;> omega
    have v : line d (!e) (j-1) ↔ (Even j.val ↔ e=true) := by
      rw [line,l,Nat.even_iff,Nat.even_iff];cases e <;> simp <;> omega
    by_cases s : Even j.val ↔ e=true
    · have x := (join _ _ (h.b.one.mpr ⟨by omega,hi,s⟩)).1
      have y := (join _ _ (h.b.two.mpr (v.mpr s))).2
      rw [sub_add_cancel] at y
      exact x.trans y
    have x := (join _ _ (h.b.one.mpr (u.mpr s))).2
    rw [sub_add_cancel] at x
    have g : line d (!e) j :=
      (side (e:=e) (by omega) hi).resolve_left (fun k => s k.2.2)
    exact x.trans (join _ _ (h.b.two.mpr g)).1
  have bridge (j : Fin m) (lo : 3 < j.val) (hi : j.val+2 < d) :
      gap (V t) j=gap (V (t+2)) j := by
    have hj := val_next (j:=j) (by omega)
    unfold gap
    rw [across j lo (by omega),across (j+1) (by omega) (by omega)]
  have nb : ¬line d e (box (!e) : Fin m) := by
    intro a;have := a.1;have := box_small (h.b.low.trans dm) (!e);omega
  obtain ⟨zero,one,two,three⟩ := lock hd dm h.b.ev (V t) (V (t+1)) (V (t+2)) e _ k
    (J 0) uw ww nk' nb nk
    (fun j a => jump _ j (h.b.one.mpr a)) (fun j a => (jump _ j (h.b.two.mpr a)).symm)
    outU outW outV bridge
  have pad (i) (hi : i < t) : J i=0 := by rw [val _ hi,zero];simp
  have flat (i : ℕ) (hi : i < n) (j) : gap (V i) j=0 := by
    rcases (show i < t ∨ i=t ∨ i=t+1 ∨ i=t+2 ∨ t+2 < i by omega) with w|w|w|w|w
    · cases i with
      | zero =>
        obtain ⟨l,hl⟩ := dst j
        rw [send j l hl,one]
      | succ i =>
        by_cases a : j=H i
        · rw [a,right i (by omega),pad i (by omega)]
        by_cases z : j=H (i+1)
        · subst j;exact pad _ w
        exact interior _ w j a z
    · rw [w];exact one _
    · rw [w];exact two _
    · rw [w];exact three _
    have v := tailfree (i-1) (by omega) (by omega) j
    rwa [Nat.sub_add_cancel (by omega)] at v
  have const (i) (hi : i < n) : Uniform (V i) (V i 0) :=
    const_vec (fun j _ => (sub_eq_zero.mp (flat i hi j)).symm)
  have steps (i) (hi : i+1 < n) : ∃ j : Fin m, atRow n t d e i j := by
    rcases (show i < t ∨ i=t ∨ i=t+1 ∨ t+1 < i by omega) with u|u|u|u
    · exact ⟨_,(h.b.early u).mpr rfl⟩
    · subst i;exact ⟨_,h.b.one.mpr (base_line (hd.trans dm) hd _)⟩
    · subst i;exact ⟨_,h.b.two.mpr (base_line (hd.trans dm) hd _)⟩
    exact ⟨_,(h.b.late u hi).mpr rfl⟩
  have walk (i) (hi : i < n) : V i 0=V 0 0 := by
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

variable [Fintype Q]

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

variable [Fintype A]

theorem joinBand (fib : Fibers a π m) (w : Frame a B C G)
    (b : Cover a π B p) (c : Cover a π C q) (sep : ∀ y, q y≠p y ∧ q y≠p⁻¹ y)
    (hn : n=Fintype.card Q) (h6 : 6 ≤ n) (he : Even n)
    {u : Fin m} (hu : (B^n) 0=0+rung fib.size u) (lo : 6 ≤ count u) (ev : Even (count u))
    (h : Stripe a C r) : PermDecomp G 3 := by
  obtain ⟨y,t,ht,stop,odd,ey⟩ := odd_step p q b.cyc c.cyc (π 0) hn h6 he sep
  obtain ⟨o,rfl⟩ := fib.onto y
  obtain ⟨L,tw,_,co⟩ := b.build fib hn (by omega) o (b.orbit fib hn (by omega) 0 hu o)
  have pr : q (L.col 0)=L.col t := by simp [co,ey]
  obtain ⟨R,st,init⟩ := h.adjust (L.pos 0 0)
  have gate : Gate a π C R (L.col 0) (L.col t) := by
    refine ⟨st,L.col_step,fun x => ?_,fun l => ?_⟩
    · rw [c.proj,←pr,q.injective.eq_iff]
    have := L.inj _ _ (by omega) (by omega) l
    omega
  obtain ⟨law,div⟩ := count_law fib.width u
  have choose : ∃ e : Bool, ∀ j : Fin m, (Even j.val ↔ e=true) → ¬R (L.pos t j) := by
    by_cases z : R (L.pos t 0)
    · refine ⟨false,fun j hj => ?_⟩
      rw [L.progress,st.mul z]
      exact fun x => Bool.false_ne_true (hj.mp x)
    have ns : Stripe a C (fun x => ¬R x) :=
      ⟨fun x => not_congr (st.flip x),fun x => not_congr (st.flat x)⟩
    refine ⟨true,fun j hj => ?_⟩
    rw [L.progress]
    exact (ns.mul z _).mpr (hj.mpr rfl)
  obtain ⟨e,last⟩ := choose
  have plan : Plan L C R t (count u) e :=
    ⟨⟨lo,Nat.le_of_dvd (NeZero.pos m) div,ev,ht,stop,odd,he⟩,tw.symm ▸ law,gate,init,last⟩
  have ht' (x : A) : x+a+a≠x := by
    obtain ⟨i,hi,j,rfl⟩ := L.onto x
    rw [L.up,L.up]
    exact fun e => (three_ne L.width j).2.2 (L.rows _ e).symm
  exact exchange w b c (by omega) L.col_step ht' _ _ _ _ plan.paid
    gate.paid plan.free plan.blue (gate.whole fib c) (plan.red c)
end Wide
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

theorem long (fib : Fibers a π m) (w : Frame a B C G)
    (b : Cover a π B p) (c : Cover a π C q) (qp : p=q ∨ p=q⁻¹)
    (hn : n=Fintype.card Q) (h4 : 4 ≤ n) (he : Even n)
    {u : Fin m} (hu : (B^n) 0=0+rung fib.size u)
    (lo : 6 ≤ count u) (ev : Even (count u)) (h : Stripe a C r) : PermDecomp G 3 := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+4 := ⟨n-4,by omega⟩
  rw [Nat.even_iff] at he ev
  rcases qp with f|f
  · exact build fib w.swap.rev.swap b c.inverse (by rw [f]) hn (Nat.even_iff.mpr (by omega)) hu
      (show count u=count u-1+1 by omega) (by omega) (Nat.odd_iff.mpr (by omega)) h.inverse
  exact build fib w b c (by simp [f]) hn (Nat.even_iff.mpr (by omega)) hu
    (show count u=count u-1+1 by omega) (by omega) (Nat.odd_iff.mpr (by omega)) h

end Band
end LiftSix

namespace LiftSix
open Equiv HamDecomp SimpleGraph AddSubgroup
open scoped Fin.CommRing
variable {A Q : Type} [AddCommGroup A] [Fintype A] [Fintype Q]
  {m n : ℕ} [NeZero m] {a : A} {π : A → Q} {B : Perm A} {p : Perm Q}

omit [Fintype A] [Fintype Q] in
lemma outside (H : AddSubgroup A) (h : Even (addOrderOf (QuotientAddGroup.mk' H a)))
    (k : ℕ) (hk : k • a ∈ H) : Even k := by
  have d : addOrderOf (QuotientAddGroup.mk' H a) ∣ k := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero,←map_nsmul,←AddMonoidHom.mem_ker,QuotientAddGroup.ker_mk']
    exact hk
  exact even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp h) d)

omit [Fintype A] in
lemma Cover.outsideCount [DecidableEq A] (b : Cover a π B p)
    (fib : Fibers a π m) (hn : n=Fintype.card Q) (hn5 : 4 ≤ n)
    {S : Finset A} (hs : ∀ x, (addCayley (S : Set A)).Adj x (B x))
    (he : Even (addOrderOf (QuotientAddGroup.mk' (closure (rest S a : Set A)) a))) :
    ∃ u : Fin m, (B^n) 0=0+rung fib.size u ∧
      addOrderOf (QuotientAddGroup.mk' (closure (rest S a : Set A)) a) ∣ count u ∧
      Even (count u) ∧ ∃ s, Stripe a B s := by
  let K := closure (rest S a : Set A)
  have hm : Even m := outside K he m (by rw [fib.size,addOrderOf_nsmul_eq_zero];exact zero_mem _)
  obtain ⟨u,hu⟩ := b.turn fib hn 0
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
  have h := move n
  rw [hu,zero_add] at h
  have z : count u • (1:Fin m) ∈ zmultiples u := by
    let ψ := QuotientAddGroup.mk' (zmultiples u)
    have hz : ψ (count u • (1:Fin m))=0 := by
      rw [map_nsmul];exact addOrderOf_nsmul_eq_zero (ψ 1)
    rw [←show ψ.ker=zmultiples u from QuotientAddGroup.ker_mk' _]
    exact hz
  have div : addOrderOf (QuotientAddGroup.mk' K a) ∣ count u := by
    obtain ⟨k,hk⟩ := mem_zmultiples_iff.mp z
    rw [addOrderOf_dvd_iff_nsmul_eq_zero,←map_nsmul,←AddMonoidHom.mem_ker,QuotientAddGroup.ker_mk']
    rw [←rung_one fib.size fib.width,←map_nsmul,←hk,map_zsmul]
    exact K.zsmul_mem h k
  exact ⟨u,hu,div,even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp he) div),
    b.evenStripe fib hn hn5 hm u hu (outside K he _ h)⟩

theorem wideEven [DecidableEq A] (S : Finset A)
    (hv : (0:A) ∉ S ∧ (∀ s ∈ S, -s ∈ S) ∧ S.card = 6 ∧ closure (S : Set A) = ⊤)
    (ht : ∀ s ∈ S, s+s ≠ 0)
    (he : ∃ a ∈ S, Even (zmultiples a).index ∧ 4 * addOrderOf a ≤ Fintype.card A ∧
      6 ≤ addOrderOf (QuotientAddGroup.mk' (closure (rest S a : Set A)) a) ∧
        Even (addOrderOf (QuotientAddGroup.mk' (closure (rest S a : Set A)) a)) ∧
      ∀ s ∈ S, s ≠ a → s ≠ -a → s+s ∉ zmultiples a) :
    HasHamiltonDecomp (addCayley (S : Set A)) 3 := by
  obtain ⟨hz,hs,hn,hg⟩ := hv
  obtain ⟨a,ha,ho,hq,low,he,hi⟩ := he
  obtain ⟨b,c,h,ub,uc,eq⟩ := select ha hz hs hn hg ht hi
  apply (perm_iff _ _ (by have := Finset.card_le_univ S; omega)).mpr
  rw [eq]
  refine reduce h ?_ ub uc
  intro _ π B C p q G eqG sur ker hp hq' pos dis adj
  rw [←eq] at eqG
  subst G
  have hc : 4 ≤ Fintype.card (A ⧸ zmultiples a) := by
    apply Nat.le_of_mul_le_mul_right _ (addOrderOf_pos a)
    rw [←Nat.card_eq_fintype_card,←AddSubgroup.index_eq_card,←Nat.card_zmultiples,
      (zmultiples a).index_mul_card,Nat.card_eq_fintype_card (α := A),Nat.card_zmultiples]
    exact hq
  rw [AddSubgroup.index_eq_card,Nat.card_eq_fintype_card] at ho
  let _ : NeZero (addOrderOf a) := ⟨(addOrderOf_pos a).ne'⟩
  have fib : Fibers a π (addOrderOf a) :=
    ⟨HamFour.order_ge_three (mt neg_eq_iff_add_eq_zero.mp (ht a ha)),rfl,sur,ker⟩
  obtain ⟨u,hu,d,eu,_⟩ := hp.outsideCount fib rfl hc (fun x => (adj x _).mpr (.inr (.inr (.inl rfl)))) he
  obtain ⟨_,_,_,_,r,sc⟩ := hq'.outsideCount fib rfl hc
    (fun x => (adj x _).mpr (.inr (.inr (.inr (.inr (.inl rfl)))))) he
  have lo : 6 ≤ count u := low.trans (Nat.le_of_dvd
    (Nat.pos_of_dvd_of_pos (count_law fib.width u).2 (addOrderOf_pos a)) d)
  rcases pos with pos|⟨h5,_,_,sep⟩
  · exact Band.long fib ⟨dis,adj⟩ hp hq' pos.1 rfl hc ho hu lo eu sc
  have h6 : 6 ≤ Fintype.card (A ⧸ zmultiples a) := by have := Nat.even_iff.mp ho;omega
  exact Wide.joinBand fib ⟨dis,adj⟩ hp hq' sep rfl h6 ho hu lo eu sc
end LiftSix
end WideCase
