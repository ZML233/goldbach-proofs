import Conjectures.AbelianCayleyHamilton.SixRegularOddOrder.Layers
import Conjectures.AbelianCayleyHamilton.FourRegularComplete

section

namespace HamSix
open AddSubgroup HamOdd HamDecomp SimpleGraph Finset

variable {A : Type} [AddCommGroup A] [Fintype A] {a b c : A}

def Separated (x y : A) : Prop := x ≠ y ∧ x ≠ -y

omit [Fintype A] in
lemma Separated.flip (h : Separated a b) : Separated b a :=
  ⟨h.1.symm,fun e => h.2 (neg_eq_iff_eq_neg.mp e.symm)⟩

structure Gen (a b c : A) : Prop where
  odd : Odd (Fintype.card A)
  a0 : a ≠ 0
  b0 : b ≠ 0
  c0 : c ≠ 0
  ab : Separated a b
  ac : Separated a c
  bc : Separated b c
  top : zmultiples a ⊔ (zmultiples b ⊔ zmultiples c) = ⊤

lemma Gen.swap (h : Gen a b c) : Gen a c b where
  odd := h.odd
  a0 := h.a0
  b0 := h.c0
  c0 := h.b0
  ab := h.ac
  ac := h.ab
  bc := h.bc.flip
  top := by rw [sup_comm (zmultiples c),h.top]

lemma Gen.rotate (h : Gen a b c) : Gen c a b where
  odd := h.odd
  a0 := h.c0
  b0 := h.a0
  c0 := h.b0
  ab := h.ac.flip
  ac := h.bc.flip
  bc := h.ab
  top := by rw [sup_comm (zmultiples c),sup_assoc,h.top]

abbrev SixResult (a b c : A) : Prop :=
  PermDecomp (addCayley ({a,-a,b,-b,c,-c} : Set A)) 3

omit [Fintype A] in
lemma swap_result (h : SixResult a c b) : SixResult a b c := by
  have e : ({a,-a,b,-b,c,-c} : Set A) = {a,-a,c,-c,b,-b} := by
    ext x
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    tauto
  unfold SixResult
  rwa [e]

omit [Fintype A] in
lemma rotate_result (h : SixResult c a b) : SixResult a b c := by
  have e : ({a,-a,b,-b,c,-c} : Set A) = {c,-c,a,-a,b,-b} := by
    ext x
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    tauto
  unfold SixResult
  rwa [e]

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

lemma gen_eq_of_mem (hab : addOrderOf a ≤ addOrderOf b) (hm : b ∈ zmultiples a) :
    zmultiples a = zmultiples b := by
  symm
  apply AddSubgroup.eq_of_le_of_card_ge (zmultiples_le.mpr hm)
  simpa only [Nat.card_zmultiples] using hab

lemma remove_pair [DecidableEq A] {S : Finset A} (ho : Odd (Fintype.card A))
    (hz : (0:A) ∉ S) (hs : ∀ x ∈ S, -x ∈ S) (ha : a ∈ S) :
    (rest S a).card = S.card - 2 ∧ (0:A) ∉ rest S a ∧
    (∀ x ∈ rest S a, -x ∈ rest S a) ∧
    (S : Set A) = insert a (insert (-a) (rest S a : Set A)) := by
  have hn : a ≠ 0 := fun e => hz (e ▸ ha)
  have sub : ({a,-a} : Finset A) ⊆ S := by
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact ha
    · rw [mem_singleton.mp hx]
      exact hs _ ha
  refine ⟨?_,fun h => hz (mem_rest.mp h).1,?_,?_⟩
  · rw [rest,card_sdiff_of_subset sub,card_pair (not_self ho hn)]
  · intro x hx
    obtain ⟨m,p,q⟩ := mem_rest.mp hx
    exact mem_rest.mpr ⟨hs _ m,fun e => q (neg_eq_iff_eq_neg.mp e),fun e => p (neg_inj.mp e)⟩
  · ext x
    simp only [mem_coe,Set.mem_insert_iff,mem_rest]
    have hn' := hs _ ha
    grind

lemma select_generators [DecidableEq A] (S : Finset A) (ho : Odd (Fintype.card A))
    (hz : (0:A) ∉ S) (hs : ∀ x ∈ S, -x ∈ S) (hc : S.card = 6)
    (ht : AddSubgroup.closure (S : Set A) = ⊤) :
    ∃ a b c : A, Gen a b c ∧ addOrderOf a ≤ addOrderOf b ∧
      addOrderOf a ≤ addOrderOf c ∧ (S : Set A) = {a,-a,b,-b,c,-c} := by
  obtain ⟨a,ha,hmin⟩ := exists_min_image S addOrderOf (card_pos.mp (by omega))
  obtain ⟨hca,hza,hsa,ea⟩ := remove_pair ho hz hs ha
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (rest S a).card by omega)
  obtain ⟨hcb,hzb,hsb,eb⟩ := remove_pair ho hza hsa hb
  obtain ⟨c,hc'⟩ := card_pos.mp (show 0 < (rest (rest S a) b).card by omega)
  obtain ⟨hcc,_,_,ec⟩ := remove_pair ho hzb hsb hc'
  have he : rest (rest (rest S a) b) c = ∅ := card_eq_zero.mp (by omega)
  have eq : (S : Set A) = {a,-a,b,-b,c,-c} := by
    rw [ea,eb,ec,he,coe_empty]
    ext x
    simp
  obtain ⟨bm,ba⟩ := mem_rest.mp hb
  obtain ⟨cm',cb⟩ := mem_rest.mp hc'
  obtain ⟨cm,ca⟩ := mem_rest.mp cm'
  have nz (x) (m : x ∈ S) : x ≠ 0 := fun e => hz (e ▸ m)
  refine ⟨a,b,c,⟨ho,nz a ha,nz b bm,nz c cm,Separated.flip ba,Separated.flip ca,
    Separated.flip cb,?_⟩,hmin b bm,hmin c cm,eq⟩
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

end HamSix

end

section

namespace HamSix
open AddSubgroup HamOdd HamDecomp SimpleGraph Equiv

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

lemma avoid_back (hs : Separated a b) (x : A) : x+b+a ≠ x := by
  rw [add_right_comm]
  exact (avoid_shift hs x).2.symm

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

variable [Fintype A]

lemma Gen.single (h : Gen a b c) (ha : zmultiples a = ⊤)
    (hp : zmultiples b ⊔ zmultiples c = ⊤) : SixResult a b c := by
  classical
  obtain ⟨P,hcy,had,hd,hcov⟩ :=
    HamTorus.solveFour (gen_span hp) (big_order h.odd h.b0) (big_order h.odd h.c0) h.bc.1 h.bc.2
  have noEdge (x : A) : ¬ (addCayley ({b,-b,c,-c} : Set A)).Adj x (x+a) := by
    rw [pair_adj h.b0 h.c0]
    have eb := avoid_shift h.ab x
    have ec := avoid_shift h.ac x
    tauto
  have nf (i) (x) : P i x ≠ x+a := fun e => noEdge x (e ▸ had i x)
  have nb (i) (x) : x ≠ P i x+a := by
    intro e
    apply noEdge (P i x)
    rw [← e]
    exact (had i x).symm
  let T : Fin 3 → Perm A := Fin.cases (Equiv.addRight a) P
  refine ⟨T,?_,?_,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact right_cycle ha
    | succ j => exact hcy j
  · intro i x
    rw [insert_adj h.a0]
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
      rw [mem_edgeSet,insert_adj h.a0,adjacent_cover P had hcov]
      rintro (rfl|rfl|⟨i,rfl|rfl⟩)
      · exact ⟨0,x,rfl⟩
      · exact ⟨0,y,Sym2.eq_swap⟩
      · exact ⟨i.succ,x,rfl⟩
      · exact ⟨i.succ,y,Sym2.eq_swap⟩

end HamSix

end

section

namespace HamSix
open Equiv
structure Cover {A Q : Type} [AddCommGroup A] (a : A) (π : A → Q)
    (P : Perm A) (p : Perm Q) : Prop where
  cyc : p.IsCycleOn Set.univ
  proj : ∀ x, π (P x) = p (π x)
  step : ∀ x, P (x + a) = P x + a

def LargeGoal : Prop :=
  ∀ {A Q : Type} [AddCommGroup A] [Fintype A] [Fintype Q]
    (a : A) (π : A → Q) (B C : Perm A) (p q : Perm Q) (G : SimpleGraph A),
    Odd (Fintype.card A) → a ≠ 0 → 9 ≤ Fintype.card Q → Odd (Fintype.card Q) →
    Function.Surjective π → (∀ x y, π x = π y ↔ y-x ∈ AddSubgroup.zmultiples a) →
    Cover a π B p → Cover a π C q →
    (∀ x, B x ≠ C x ∧ B x ≠ C⁻¹ x) →
    (∀ x y, G.Adj x y ↔ y=x+a ∨ x=y+a ∨ y=B x ∨ x=B y ∨ y=C x ∨ x=C y) →
    HamDecomp.PermDecomp G 3

def SmallGoal : Prop :=
  ∀ {A : Type} [AddCommGroup A] [Fintype A] (a b c : A) (n : ℕ),
    Odd (Fintype.card A) → a ≠ 0 → b ≠ c → b ≠ -c →
    AddSubgroup.closure ({a,b} : Set A) = ⊤ →
    AddSubgroup.closure ({a,c} : Set A) = ⊤ →
    Fintype.card A = n * addOrderOf a →
    (n=3 ∨ n=5 ∨ n=7) →
    AddSubgroup.zmultiples b ≠ ⊤ → AddSubgroup.zmultiples c ≠ ⊤ →
    (addOrderOf a ≤ addOrderOf b ∧ addOrderOf a ≤ addOrderOf c ∨
       AddSubgroup.zmultiples b = AddSubgroup.zmultiples c) →
    (n=3 → AddSubgroup.zmultiples b ≠ AddSubgroup.zmultiples c) →
    (n=5 → addOrderOf b = 5 → AddSubgroup.zmultiples b ≠ AddSubgroup.zmultiples c) →
    HamDecomp.PermDecomp (SimpleGraph.addCayley ({a,-a,b,-b,c,-c} : Set A)) 3

end HamSix

end

section

namespace HamSix
open AddSubgroup HamOdd HamDecomp SimpleGraph Equiv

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

lemma proj_direct (hk : π.ker = zmultiples a) (hb : zmultiples (π b) = ⊤) :
    zmultiples a ⊔ zmultiples b = ⊤ := by
  apply eq_top_iff.mpr
  intro x _
  have hx : π x ∈ zmultiples (π b) := by rw [hb]; trivial
  obtain ⟨k,hk'⟩ := mem_zmultiples_iff.mp hx
  have h' : π (k • b) = π x := by rw [map_zsmul,hk']
  exact AddSubgroup.mem_sup.mpr ⟨x-k • b,(kernel_eq hk _ _).mp h',k • b,
    mem_zmultiples_iff.mpr ⟨k,rfl⟩,sub_add_cancel _ _⟩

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

lemma Gen.large_parallel (h : Gen a b c) (large : LargeGoal)
    (hs : Function.Surjective π) (hk : π.ker = zmultiples a)
    (ho : Odd (Fintype.card Q)) (hq : 9 ≤ Fintype.card Q)
    (hb : zmultiples (π b) = ⊤) (hc : zmultiples (π c) = ⊤) : SixResult a b c := by
  refine large a π (Equiv.addRight b) (Equiv.addRight c)
    (Equiv.addRight (π b)) (Equiv.addRight (π c)) _ h.odd h.a0 hq ho hs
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

lemma Gen.large_four (h : Gen a b c) (large : LargeGoal)
    (hs : Function.Surjective π) (hk : π.ker = zmultiples a)
    (ho : Odd (Fintype.card Q)) (hq : 9 ≤ Fintype.card Q)
    (hb : π b ≠ 0) (hc : π c ≠ 0) (hd : Separated (π b) (π c)) :
    SixResult a b c := by
  classical
  have span := gen_span (proj_gen hs hk h.top)
  obtain ⟨p,cy,adj,apart,cov⟩ := HamTorus.solveFour span
    (big_order ho hb) (big_order ho hc) hd.1 hd.2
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
    have sb := not_self ho hb
    have sc := not_self ho hc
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
  refine large a π (B 0) (B 1) (p 0) (p 1) _ h.odd h.a0 hq ho hs
    (kernel_eq hk) (cover 0) (cover 1) sep ?_
  intro x y
  rw [insert_adj h.a0,adjacent_cover B badj edge]
  simp only [Fin.exists_fin_two]
  tauto

end HamSix

end

section

namespace HamSix
open AddSubgroup HamOdd HamDecomp SimpleGraph Equiv

variable {A Q : Type} [AddCommGroup A] [AddCommGroup Q] {a b c : A}
  {π : A →+ Q}

lemma close_two (a b : A) :
    AddSubgroup.closure ({a,b} : Set A) = zmultiples a ⊔ zmultiples b := by
  rw [show ({a,b} : Set A) = {a} ∪ {b} by ext x; simp [or_comm],AddSubgroup.closure_union,
    zmultiples_eq_closure,zmultiples_eq_closure]

lemma proj_nonzero (hk : π.ker = zmultiples a) (hb : b ∉ zmultiples a) :
    π b ≠ 0 := by
  intro e
  apply hb
  rw [← hk,AddMonoidHom.mem_ker]
  exact e

lemma prime_inter [Fintype A] (hb : b ∉ zmultiples a) (hm : (addOrderOf b).Prime) :
    zmultiples a ⊓ zmultiples b = ⊥ := by
  let K := zmultiples a ⊓ zmultiples b
  have hle : K ≤ zmultiples b := inf_le_right
  have hd := AddSubgroup.card_dvd_of_le hle
  rw [Nat.card_zmultiples] at hd
  rcases hm.eq_one_or_self_of_dvd _ hd with h|h
  · exact AddSubgroup.card_eq_one.mp h
  · have hEq : K = zmultiples b := AddSubgroup.eq_of_le_of_card_ge hle
      (by rw [Nat.card_zmultiples,h])
    have hK : b ∈ K := by rw [hEq]; exact mem_zmultiples _
    exact (hb hK.1).elim

lemma prime_top [Fintype Q] {x : Q} (hp : (Fintype.card Q).Prime) (hx : x ≠ 0) :
    zmultiples x = ⊤ := by
  have : Fact (Nat.card Q).Prime := ⟨by rwa [Nat.card_eq_fintype_card]⟩
  exact (zmultiples x).eq_bot_or_eq_top_of_prime_card.resolve_left (zmultiples_ne_bot.mpr hx)

variable [Fintype A]

lemma Gen.small (h : Gen a b c) (small : SmallGoal) (five : FiveGoal) (three : ThreeGoal)
    (hb : b ∉ zmultiples a) (hab : zmultiples a ⊔ zmultiples b = ⊤)
    (hac : zmultiples a ⊔ zmultiples c = ⊤)
    (hord : addOrderOf a ≤ addOrderOf b ∧ addOrderOf a ≤ addOrderOf c ∨
       zmultiples b = zmultiples c)
    {n : ℕ} (hn : n = (zmultiples a).index) (hs : n=3 ∨ n=5 ∨ n=7) :
    SixResult a b c := by
  by_cases ht : zmultiples b = ⊤
  · exact rotate_result (rotate_result (h.rotate.rotate.single ht (by rw [sup_comm,hac])))
  by_cases ht' : zmultiples c = ⊤
  · exact rotate_result (h.rotate.single ht' hab)
  by_cases h3 : n=3 ∧ zmultiples b = zmultiples c
  · exact three a b c h.odd hab (hn.symm.trans h3.1) h3.2 ht h.bc.1 h.bc.2 h.b0
  by_cases h5 : n=5 ∧ addOrderOf b=5 ∧ zmultiples b = zmultiples c
  · exact five a b c h.odd hab (prime_inter hb (by rw [h5.2.1]; decide)) h5.2.1 h5.2.2
      ht h.bc.1 h.bc.2 h.b0
  refine small a b c n h.odd h.a0 h.bc.1 h.bc.2 (by rw [close_two,hab])
    (by rw [close_two,hac]) ?_ hs ht ht' hord (fun e m => h3 ⟨e,m⟩)
    (fun e f m => h5 ⟨e,f,m⟩)
  rw [hn,← Nat.card_zmultiples,(zmultiples a).index_mul_card,Nat.card_eq_fintype_card]

lemma Gen.quotient (h : Gen a b c) (large : LargeGoal) (small : SmallGoal)
    (five : FiveGoal) (three : ThreeGoal)
    (hb : b ∉ zmultiples a) (hc : c ∉ zmultiples a)
    (hord : addOrderOf a ≤ addOrderOf b ∧ addOrderOf a ≤ addOrderOf c ∨
       zmultiples b = zmultiples c) : SixResult a b c := by
  classical
  let Q := A ⧸ zmultiples a
  let π : A →+ Q := QuotientAddGroup.mk' (zmultiples a)
  have hk : π.ker = zmultiples a := QuotientAddGroup.ker_mk' _
  have hsur : Function.Surjective π := QuotientAddGroup.mk'_surjective _
  have hnz := proj_nonzero hk hb
  have hnz' := proj_nonzero hk hc
  have ho : Odd (Fintype.card Q) := odd_quotient h.odd (zmultiples a)
  by_cases hq : 9 ≤ Fintype.card Q
  · by_cases hd : Separated (π b) (π c)
    · exact h.large_four large hsur hk ho hq hnz hnz' hd
    obtain ⟨h1,h2⟩ := proj_parallel (proj_gen hsur hk h.top) hd
    exact h.large_parallel large hsur hk ho hq h1 h2
  have hg := (big_order ho hnz).trans (Nat.le_of_dvd (Fintype.card_pos (α:=Q))
    (addOrderOf_dvd_card (x:=π b)))
  have cases : Fintype.card Q=3 ∨ Fintype.card Q=5 ∨ Fintype.card Q=7 := by
    obtain ⟨d,hd⟩ := ho
    omega
  have hp : (Fintype.card Q).Prime := by rcases cases with h|h|h <;> rw [h] <;> decide
  exact h.small small five three hb (proj_direct hk (prime_top hp hnz))
    (proj_direct hk (prime_top hp hnz')) hord
    (by rw [AddSubgroup.index_eq_card,Nat.card_eq_fintype_card]) cases

lemma Gen.same (h : Gen a b c) (large : LargeGoal) (small : SmallGoal)
    (unit : UnitGoal) (five : FiveGoal) (three : ThreeGoal)
    (he : zmultiples b = zmultiples c) : SixResult a b c := by
  have hab : zmultiples a ⊔ zmultiples b = ⊤ := by
    simpa only [← he,sup_idem] using h.top
  by_cases hb : zmultiples b = ⊤
  · exact rotate_result (rotate_result (h.rotate.rotate.single hb
      (by rw [sup_comm,← he,hab])))
  by_cases ha : zmultiples a = ⊤
  · exact unit a b c h.odd ha he hb h.bc.1 h.bc.2 h.b0
  have notle : ¬ zmultiples b ≤ zmultiples a := by
    intro e
    rw [sup_eq_left.mpr e] at hab
    exact ha hab
  exact h.quotient large small five three (fun e => notle (zmultiples_le.mpr e))
    (fun e => notle (he ▸ zmultiples_le.mpr e)) (Or.inr he)

lemma Gen.solve (h : Gen a b c) (large : LargeGoal) (small : SmallGoal)
    (unit : UnitGoal) (five : FiveGoal) (three : ThreeGoal)
    (hb : addOrderOf a ≤ addOrderOf b) (hc : addOrderOf a ≤ addOrderOf c) :
    SixResult a b c := by
  by_cases bm : b ∈ zmultiples a
  · exact rotate_result (h.rotate.same large small unit five three (gen_eq_of_mem hb bm))
  by_cases cm : c ∈ zmultiples a
  · exact swap_result (rotate_result (h.swap.rotate.same large small unit five three
      (gen_eq_of_mem hc cm)))
  exact h.quotient large small five three bm cm (Or.inl ⟨hb,hc⟩)

theorem assemble (large : LargeGoal) (small : SmallGoal)
    (unit : UnitGoal) (five : FiveGoal) (three : ThreeGoal)
    (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A)
    (ho : Odd (Fintype.card A))
    (valid : 1 ≤ (3:ℕ) ∧ (0:A) ∉ S ∧ (∀ s ∈ S, -s ∈ S) ∧ S.card = 2*3 ∧
      AddSubgroup.closure (S : Set A) = ⊤) :
    HamDecomp.HasHamiltonDecomp (SimpleGraph.addCayley (S : Set A)) 3 := by
  obtain ⟨_,hz,hs,hc,ht⟩ := valid
  obtain ⟨a,b,c,h,hb,hc',eq⟩ := select_generators S ho hz hs hc ht
  rw [perm_iff _ _ (show 3 ≤ Fintype.card A by have := S.card_le_univ; omega),eq]
  exact h.solve large small unit five three hb hc'

end HamSix

end

section

namespace HamSix.Tri
open AddSubgroup

abbrev Grid := ZMod 3 × ZMod 3

variable {A : Type} [AddCommGroup A] {a b c : A}

lemma quot_map (ha : (zmultiples a).index = 3) (hc : c ∉ zmultiples a) :
    ∃ π : A →+ ZMod 3, π c = 1 ∧ π.ker = zmultiples a := by
  classical
  let Q := A ⧸ zmultiples a
  let π : A →+ Q := QuotientAddGroup.mk' (zmultiples a)
  have hk : π.ker = zmultiples a := QuotientAddGroup.ker_mk' _
  have hcQ : Nat.card Q = 3 := (AddSubgroup.index_eq_card _).symm.trans ha
  have hpos : Nat.card Q ≠ 0 := by omega
  have := Nat.finite_of_card_ne_zero hpos
  let := Fintype.ofFinite Q
  have ht : zmultiples (π c) = ⊤ := prime_top
    (by rw [← Nat.card_eq_fintype_card,hcQ]; decide) (proj_nonzero hk hc)
  have horder : addOrderOf (π c) = 3 := by
    rw [← hcQ,← Nat.card_zmultiples]
    exact (AddSubgroup.card_eq_iff_eq_top _).mpr ht
  have rep (x) : ∃ t : ℤ, t • π c = π x := mem_zmultiples_iff.mp (by rw [ht]; trivial)
  choose t ht' using rep
  have spec (x) (k : ℤ) : (t x : ZMod 3) = k ↔ k • π c = π x := by
    rw [ZMod.intCast_eq_intCast_iff,← horder,← zsmul_eq_zsmul_iff_modEq,ht',eq_comm]
  let η : A →+ ZMod 3 :=
    { toFun := fun x => (t x : ZMod 3)
      map_zero' := by simpa using (spec 0 0).mpr (by simp)
      map_add' := fun x y => by
        simpa using (spec (x+y) (t x+t y)).mpr (by rw [add_smul,ht',ht',map_add]) }
  refine ⟨η,?_,?_⟩
  · change (t c : ZMod 3) = 1
    simpa using (spec c 1).mpr (by simp)
  · ext x
    rw [← hk,AddMonoidHom.mem_ker,AddMonoidHom.mem_ker]
    change (t x : ZMod 3) = 0 ↔ π x = 0
    simpa [eq_comm] using spec x 0

lemma sign_one (η : A →+ ZMod 3) (ha : η a ≠ 0) :
    ∃ a' : A, (a' = a ∨ a' = -a) ∧ η a' = 1 := by
  have aux : ∀ x : ZMod 3, x ≠ 0 → x=1 ∨ -x=1 := by decide
  rcases aux _ ha with h|h
  · exact ⟨a,Or.inl rfl,h⟩
  · exact ⟨-a,Or.inr rfl,by rw [map_neg,h]⟩

lemma kernel_three (π : A →+ Grid) (h : π a = (1,0)) (hle : π.ker ≤ zmultiples a) :
    π.ker = zmultiples (3 • a) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨t,rfl⟩ := mem_zmultiples_iff.mp (hle hx)
    have he : π (t • a) = 0 := AddMonoidHom.mem_ker.mp hx
    rw [map_zsmul,h] at he
    have d : ((3:ℕ):ℤ) ∣ t := by
      rw [← ZMod.addOrderOf_one 3,addOrderOf_dvd_iff_zsmul_eq_zero]
      exact congrArg Prod.fst he
    obtain ⟨u,rfl⟩ := d
    refine mem_zmultiples_iff.mpr ⟨u,?_⟩
    rw [mul_comm,mul_zsmul,Nat.cast_smul_eq_nsmul]
  · rw [zmultiples_le,AddMonoidHom.mem_ker,map_nsmul,h]
    decide

variable [Fintype A]

lemma kernel_more (π : A →+ Grid) (h : π.ker = zmultiples (3 • a))
    (e : addOrderOf b = addOrderOf a) : π.ker = zmultiples (3 • b) := by
  symm
  apply AddSubgroup.eq_of_le_of_card_ge
  · rw [zmultiples_le,AddMonoidHom.mem_ker,map_nsmul]
    exact (by decide : ∀ x : Grid, 3 • x = 0) _
  · rw [h,Nat.card_zmultiples,Nat.card_zmultiples,addOrderOf_nsmul,addOrderOf_nsmul,e]

lemma group_index (ho : Odd (Fintype.card A)) (hn : Fintype.card A = 3 * addOrderOf a)
    (ht : zmultiples b ≠ ⊤) (hm : addOrderOf a ≤ addOrderOf b) :
    (zmultiples b).index = 3 ∧ addOrderOf b = addOrderOf a := by
  have hi := (zmultiples b).index_mul_card
  rw [Nat.card_zmultiples,Nat.card_eq_fintype_card] at hi
  have odd := ho.of_dvd_nat (show (zmultiples b).index ∣ Fintype.card A from ⟨_,hi.symm⟩)
  have ne := mt AddSubgroup.index_eq_one.mp ht
  have hp : 0 < addOrderOf b := addOrderOf_pos b
  have le := Nat.le_of_mul_le_mul_right (hi.le.trans
    (hn.le.trans (Nat.mul_le_mul_left 3 hm))) hp
  obtain ⟨k,hk⟩ := odd
  have eq : (zmultiples b).index = 3 := by omega
  rw [eq,hn] at hi
  exact ⟨eq,Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hi⟩

end HamSix.Tri

end

section

namespace HamSix.Tri

def unitVec : Fin 6 → Grid := ![(1,0),(-1,0),(0,1),(0,-1),(1,1),(-1,-1)]

def reverseDir : Fin 6 → Fin 6 := ![1,0,3,2,5,4]

def go (i : Fin 3) (q : Grid) : Fin 6 :=
  (![![![0,3,3],![0,2,0],![2,1,0]],
    ![![3,4,5],![2,5,2],![4,2,2]],
    ![![1,0,4],![4,4,1],![5,0,4]]] : Fin 3 → Fin 3 → Fin 3 → Fin 6) i q.1 q.2

def back (i : Fin 3) (q : Grid) : Fin 6 :=
  (![![![2,2,1],![1,0,3],![1,3,1]],
    ![![4,5,2],![3,3,5],![3,4,3]],
    ![![5,1,0],![5,1,4],![0,5,5]]] : Fin 3 → Fin 3 → Fin 3 → Fin 6) i q.1 q.2

def advance (i : Fin 3) (q : Grid) : Grid := q+unitVec (go i q)

lemma reverse_go : ∀ i q, back i (advance i q) = reverseDir (go i q) := by decide

lemma reverse_back : ∀ i q, go i (q+unitVec (back i q)) = reverseDir (back i q) := by decide

lemma cover_dirs : ∀ q d, ∃ i, d=go i q ∨ d=back i q := by decide

lemma disjoint_dirs : ∀ i j : Fin 3, i ≠ j → ∀ q,
    unitVec (go j q) ≠ unitVec (go i q) ∧ unitVec (go j q) ≠ unitVec (back i q) := by decide

lemma reachable : ∀ i q, ∃ k : Fin 9, (advance i)^[k.val] 0 = q := by decide

end HamSix.Tri

end

section

namespace HamSix.Tri
open AddSubgroup Equiv HamDecomp SimpleGraph

variable {A : Type} [AddCommGroup A] {a b c : A} {π : A →+ Grid}

def step (a b c : A) : Fin 6 → A := ![a,-a,b,-b,c,-c]

def voltage (a b c : A) : Fin 3 → A := ![3 • a,3 • b,3 • c]

def path (a b c : A) (i : Fin 3) : ℕ → A
  | 0 => 0
  | k+1 => path a b c i k + step a b c (go i ((advance i)^[k] 0))

lemma step_neg (a b c : A) (d : Fin 6) :
    step a b c (reverseDir d) = -step a b c d := by
  fin_cases d <;> simp [step,reverseDir]

lemma path_total (a b c : A) (i : Fin 3) : path a b c i 9 = voltage a b c i := by
  fin_cases i
  · change 0+a+a+b+(-a)+b+a+a+(-b)+(-b) = 3 • a
    abel
  · change 0+(-b)+(-c)+b+b+c+c+b+b+(-c) = 3 • b
    abel
  · change 0+(-a)+(-c)+(-a)+c+c+a+a+c+c = 3 • c
    abel

structure Axes (π : A →+ Grid) (a b c : A) : Prop where
  ha : π a = (1,0)
  hb : π b = (0,1)
  hc : π c = (1,1)
  ker : ∀ i, π.ker = zmultiples (voltage a b c i)

namespace Axes

variable (h : Axes π a b c)
include h

lemma proj (d : Fin 6) : π (step a b c d) = unitVec d := by
  fin_cases d <;> simp [step,unitVec,h.ha,h.hb,h.hc]

lemma inj (d e : Fin 6) (hd : unitVec d ≠ unitVec e) : step a b c d ≠ step a b c e := by
  intro eq
  exact hd (by rw [← h.proj,← h.proj,eq])

def lift (i : Fin 3) : Perm A where
  toFun := fun x => x+step a b c (go i (π x))
  invFun := fun x => x+step a b c (back i (π x))
  left_inv := by
    intro x
    simp only [map_add,h.proj,show π x+unitVec (go i (π x)) = advance i (π x) from rfl,reverse_go,step_neg,add_neg_cancel_right]
  right_inv := by
    intro x
    simp only [map_add,h.proj,reverse_back,step_neg,add_neg_cancel_right]

lemma add_path (i : Fin 3) {x : A} (hx : π x = 0) (n : ℕ) :
    (h.lift i ^ n) x = x+path a b c i n ∧ π ((h.lift i ^ n) x) = (advance i)^[n] 0 := by
  induction n with
  | zero => simp [hx,path]
  | succ n ih =>
    rw [pow_succ',Perm.mul_apply,Function.iterate_succ_apply']
    change ((h.lift i ^ n) x + step a b c (go i (π ((h.lift i ^ n) x))) = _) ∧
      π ((h.lift i ^ n) x + step a b c (go i (π ((h.lift i ^ n) x)))) = _
    rw [ih.2,map_add,h.proj,ih.2,ih.1,path,add_assoc]
    exact ⟨rfl,rfl⟩

lemma root_reach (i : Fin 3) {x : A} (hx : π x = 0) :
    (h.lift i).SameCycle 0 x := by
  let d := voltage a b c i
  have step' (y : A) (hy : y ∈ π.ker) : (h.lift i).SameCycle y (y+d) := by
    have e := (h.add_path i (AddMonoidHom.mem_ker.mp hy) 9).1
    rw [path_total] at e
    rw [show y+d = _ from e.symm]
    exact (Perm.SameCycle.refl _ _).pow_right
  have hm : x ∈ zmultiples d := by rw [← h.ker]; exact AddMonoidHom.mem_ker.mpr hx
  obtain ⟨k,rfl⟩ := mem_zmultiples_iff.mp hm
  have mem (k : ℤ) : k • d ∈ π.ker := by
    rw [h.ker i]
    exact mem_zmultiples_iff.mpr ⟨k,rfl⟩
  clear hx hm
  induction k using Int.inductionOn' (b:=0) with
  | zero => rw [zero_smul]
  | succ k _ ih =>
    rw [add_zsmul,one_zsmul]
    exact ih.trans (step' _ (mem k))
  | pred k _ ih =>
    have t := step' _ (mem (k-1))
    rw [sub_zsmul,one_zsmul,neg_add_cancel_right] at t
    rw [sub_zsmul,one_zsmul]
    exact ih.trans t.symm

lemma cycle (i : Fin 3) : (h.lift i).IsCycleOn Set.univ := by
  apply all_cycle _ 0
  intro x
  obtain ⟨k,hk⟩ := reachable i (π x)
  have e := (h.add_path i (map_zero π) k.val)
  rw [e.1,zero_add,hk] at e
  have hz : π (x-path a b c i k.val) = 0 := by rw [map_sub,e.2,sub_self]
  have t := (h.root_reach i hz).pow_right (n:=k.val)
  rw [(h.add_path i hz k.val).1,sub_add_cancel] at t
  exact t

end Axes
end HamSix.Tri

end

section

namespace HamSix

def SmallThreeGoal : Prop :=
  ∀ {A : Type} [AddCommGroup A] [Fintype A] (a b c : A) (n : ℕ),
    Odd (Fintype.card A) → a ≠ 0 → b ≠ c → b ≠ -c →
    AddSubgroup.closure ({a,b} : Set A) = ⊤ →
    AddSubgroup.closure ({a,c} : Set A) = ⊤ →
    Fintype.card A = n * addOrderOf a →
    (n=3 ∨ n=5 ∨ n=7) →
    AddSubgroup.zmultiples b ≠ ⊤ → AddSubgroup.zmultiples c ≠ ⊤ →
    (addOrderOf a ≤ addOrderOf b ∧ addOrderOf a ≤ addOrderOf c ∨
       AddSubgroup.zmultiples b = AddSubgroup.zmultiples c) →
    (n=3 → AddSubgroup.zmultiples b ≠ AddSubgroup.zmultiples c) →
    (n=5 → addOrderOf b = 5 → AddSubgroup.zmultiples b ≠ AddSubgroup.zmultiples c) →
    n = 3 →
    HamDecomp.PermDecomp (SimpleGraph.addCayley ({a,-a,b,-b,c,-c} : Set A)) 3

def SmallFiveSevenGoal : Prop :=
  ∀ {A : Type} [AddCommGroup A] [Fintype A] (a b c : A) (n : ℕ),
    Odd (Fintype.card A) → a ≠ 0 → b ≠ c → b ≠ -c →
    AddSubgroup.closure ({a,b} : Set A) = ⊤ →
    AddSubgroup.closure ({a,c} : Set A) = ⊤ →
    Fintype.card A = n * addOrderOf a →
    (n=3 ∨ n=5 ∨ n=7) →
    AddSubgroup.zmultiples b ≠ ⊤ → AddSubgroup.zmultiples c ≠ ⊤ →
    (addOrderOf a ≤ addOrderOf b ∧ addOrderOf a ≤ addOrderOf c ∨
       AddSubgroup.zmultiples b = AddSubgroup.zmultiples c) →
    (n=3 → AddSubgroup.zmultiples b ≠ AddSubgroup.zmultiples c) →
    (n=5 → addOrderOf b = 5 → AddSubgroup.zmultiples b ≠ AddSubgroup.zmultiples c) →
    (n = 5 ∨ n = 7) →
    HamDecomp.PermDecomp (SimpleGraph.addCayley ({a,-a,b,-b,c,-c} : Set A)) 3

lemma small_merge (h3 : SmallThreeGoal) (h57 : SmallFiveSevenGoal) : SmallGoal := by
  intro A _ _ a b c n ho ha hb hn hab hac hc hs htb htc hord n3 n5
  rcases hs with h|h
  · exact h3 a b c n ho ha hb hn hab hac hc (Or.inl h) htb htc hord n3 n5 h
  · exact h57 a b c n ho ha hb hn hab hac hc (Or.inr h) htb htc hord n3 n5 h

end HamSix

end

section

namespace HamSix.Tri
open AddSubgroup HamDecomp SimpleGraph Equiv
variable {A : Type} [AddCommGroup A] {a b c : A} {π : A →+ Grid}

lemma step_mem (a b c : A) (d : Fin 6) :
    step a b c d ∈ ({a,-a,b,-b,c,-c} : Set A) := by
  fin_cases d <;> simp [step]

lemma step_exists (x : A) (m : x ∈ ({a,-a,b,-b,c,-c} : Set A)) :
    ∃ d, step a b c d = x := by
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨4,rfl⟩
  · exact ⟨5,rfl⟩

lemma Axes.solve (h : Axes π a b c) : SixResult a b c := by
  have cover (x y : A) (e : -x+y ∈ ({a,-a,b,-b,c,-c} : Set A)) :
      ∃ i z, s(x,y) = s(z,h.lift i z) := by
    obtain ⟨d,hd⟩ := step_exists _ e
    have ey := (shift_eq x y _).mp hd.symm
    obtain ⟨i,ig|ib⟩ := cover_dirs (π x) d
    · exact ⟨i,x,by rw [ey,ig]; rfl⟩
    · have h' : y = (h.lift i)⁻¹ x := by rw [ey,ib]; rfl
      exact ⟨i,y,by rw [h']; simp [Sym2.eq_swap]⟩
  refine ⟨h.lift,h.cycle,?_,?_,?_⟩
  · intro i x
    rw [addCayley_adj]
    change x ≠ x+step a b c (go i (π x)) ∧ _
    constructor
    · intro e
      have z : step a b c (go i (π x)) = 0 := by simpa using e.symm
      have u := h.proj (go i (π x))
      rw [z,map_zero] at u
      exact (by decide : ∀ d, unitVec d ≠ 0) _ u.symm
    · left
      change -x+(x+step a b c (go i (π x))) ∈ _
      rw [neg_add_cancel_left]
      exact step_mem _ _ _ _
  · intro i j hij x
    have sep := disjoint_dirs i j hij (π x)
    exact ⟨fun e => h.inj _ _ sep.1 (add_left_cancel e),
      fun e => h.inj _ _ sep.2 (add_left_cancel e)⟩
  · intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [mem_edgeSet,addCayley_adj]
      rintro ⟨_,e|e⟩
      · exact cover x y e
      · rw [Sym2.eq_swap]
        exact cover y x e

lemma signed_set {a' b' : A} (ha : a'=a ∨ a' = -a) (hb : b'=b ∨ b' = -b) (c : A) :
    ({a,-a,b,-b,c,-c} : Set A) = {a',-a',b',-b',c,-c} := by
  ext x
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,neg_neg] <;> tauto

lemma signed_order {a' : A} (ha : a'=a ∨ a' = -a) : addOrderOf a' = addOrderOf a := by
  rcases ha with rfl|rfl <;> simp

lemma signed_zmul {a' : A} (ha : a'=a ∨ a' = -a) : zmultiples a' = zmultiples a := by
  rcases ha with rfl|rfl <;> simp

variable [Fintype A]

lemma build (ia : (zmultiples a).index = 3) (ib : (zmultiples b).index = 3)
    (ea : addOrderOf b = addOrderOf a) (ec : addOrderOf c = addOrderOf a)
    (hab : a ∉ zmultiples b) (hba : b ∉ zmultiples a)
    (hca : c ∉ zmultiples a) (hcb : c ∉ zmultiples b) : SixResult a b c := by
  obtain ⟨π,pc,pk⟩ := quot_map ib hcb
  obtain ⟨ρ,rc,rk⟩ := quot_map ia hca
  obtain ⟨a',sa,pa⟩ := sign_one π (proj_nonzero pk hab)
  obtain ⟨b',sb,rb⟩ := sign_one ρ (proj_nonzero rk hba)
  have ra : ρ a' = 0 := AddMonoidHom.mem_ker.mp
    (by rw [rk,← signed_zmul sa]; exact mem_zmultiples _)
  have pb : π b' = 0 := AddMonoidHom.mem_ker.mp
    (by rw [pk,← signed_zmul sb]; exact mem_zmultiples _)
  let φ := π.prod ρ
  have ha : φ a' = (1,0) := Prod.ext pa ra
  have hb : φ b' = (0,1) := Prod.ext pb rb
  have hc : φ c = (1,1) := Prod.ext pc rc
  have ka := kernel_three φ ha (by
    intro x hx
    rw [signed_zmul sa,← rk,AddMonoidHom.mem_ker]
    exact congrArg Prod.snd (AddMonoidHom.mem_ker.mp hx))
  have kb : φ.ker = zmultiples (3 • b') :=
    kernel_more φ ka (by rw [signed_order sa,signed_order sb,ea])
  have kc : φ.ker = zmultiples (3 • c) :=
    kernel_more φ ka (by rw [signed_order sa,ec])
  have H : Axes φ a' b' c := by
    refine ⟨ha,hb,hc,?_⟩
    intro i
    fin_cases i
    · exact ka
    · exact kb
    · exact kc
  unfold SixResult
  rw [signed_set sa sb]
  exact H.solve

omit [Fintype A] in
lemma absent (ht : zmultiples a ⊔ zmultiples b = ⊤) (h : zmultiples b ≠ ⊤) :
    a ∉ zmultiples b := by
  intro e
  exact h ((sup_eq_right.mpr (zmultiples_le.mpr e)).symm.trans ht)

end HamSix.Tri

namespace HamSix
open AddSubgroup Tri

theorem small_three : SmallThreeGoal := by
  intro A _ _ a b c n ho ha _ _ hab hac hn _ htb htc hmin h3 _ hn3
  subst n
  rw [close_two] at hab hac
  have ia : (zmultiples a).index = 3 := by
    have hi := (zmultiples a).index_mul_card
    rw [Nat.card_zmultiples,Nat.card_eq_fintype_card,hn] at hi
    exact Nat.mul_right_cancel (addOrderOf_pos a) hi
  have hta : zmultiples a ≠ ⊤ := fun e => by
    have h' := AddSubgroup.index_eq_one.mpr e
    omega
  have ne := h3 rfl
  obtain ⟨mb,mc⟩ := hmin.resolve_right ne
  obtain ⟨ib,eb⟩ := group_index ho hn htb mb
  obtain ⟨_,ec⟩ := group_index ho hn htc mc
  have hcb : c ∉ zmultiples b := fun m =>
    ne (gen_eq_of_mem (show addOrderOf b ≤ addOrderOf c by rw [eb,ec]) m)
  exact build ia ib eb ec (absent hab htb) (absent ((sup_comm _ _).trans hab) hta)
    (absent ((sup_comm _ _).trans hac) hta) hcb

end HamSix

end

section

namespace HamSix

def SmallFiveGoal : Prop :=
  ∀ {A : Type} [AddCommGroup A] [Fintype A] (a b c : A) (n : ℕ),
    Odd (Fintype.card A) → a ≠ 0 → b ≠ c → b ≠ -c →
    AddSubgroup.closure ({a,b} : Set A) = ⊤ →
    AddSubgroup.closure ({a,c} : Set A) = ⊤ →
    Fintype.card A = n * addOrderOf a →
    (n=3 ∨ n=5 ∨ n=7) →
    AddSubgroup.zmultiples b ≠ ⊤ → AddSubgroup.zmultiples c ≠ ⊤ →
    (addOrderOf a ≤ addOrderOf b ∧ addOrderOf a ≤ addOrderOf c ∨
       AddSubgroup.zmultiples b = AddSubgroup.zmultiples c) →
    (n=3 → AddSubgroup.zmultiples b ≠ AddSubgroup.zmultiples c) →
    (n=5 → addOrderOf b = 5 → AddSubgroup.zmultiples b ≠ AddSubgroup.zmultiples c) →
    n = 5 →
    HamDecomp.PermDecomp (SimpleGraph.addCayley ({a,-a,b,-b,c,-c} : Set A)) 3

def SmallSevenGoal : Prop :=
  ∀ {A : Type} [AddCommGroup A] [Fintype A] (a b c : A) (n : ℕ),
    Odd (Fintype.card A) → a ≠ 0 → b ≠ c → b ≠ -c →
    AddSubgroup.closure ({a,b} : Set A) = ⊤ →
    AddSubgroup.closure ({a,c} : Set A) = ⊤ →
    Fintype.card A = n * addOrderOf a →
    (n=3 ∨ n=5 ∨ n=7) →
    AddSubgroup.zmultiples b ≠ ⊤ → AddSubgroup.zmultiples c ≠ ⊤ →
    (addOrderOf a ≤ addOrderOf b ∧ addOrderOf a ≤ addOrderOf c ∨
       AddSubgroup.zmultiples b = AddSubgroup.zmultiples c) →
    (n=3 → AddSubgroup.zmultiples b ≠ AddSubgroup.zmultiples c) →
    (n=5 → addOrderOf b = 5 → AddSubgroup.zmultiples b ≠ AddSubgroup.zmultiples c) →
    n = 7 →
    HamDecomp.PermDecomp (SimpleGraph.addCayley ({a,-a,b,-b,c,-c} : Set A)) 3

lemma small_merge57 (h5 : SmallFiveGoal) (h7 : SmallSevenGoal) : SmallFiveSevenGoal := by
  intro A _ _ a b c n ho ha hb hn hab hac hc hs htb htc hord n3 n5 q
  rcases q with h|h
  · exact h5 a b c n ho ha hb hn hab hac hc hs htb htc hord n3 n5 h
  · exact h7 a b c n ho ha hb hn hab hac hc hs htb htc hord n3 n5 h

end HamSix

end

section

namespace HamSix
open AddSubgroup

variable {A Q : Type} [AddCommGroup A] [AddCommGroup Q] {a b : A} {π : A →+ Q}

lemma proj_top_two (hk : π.ker = zmultiples a) (hs : Function.Surjective π)
    (ht : zmultiples a ⊔ zmultiples b = ⊤) : zmultiples (π b) = ⊤ := by
  have ha : π a = 0 := AddMonoidHom.mem_ker.mp (by rw [hk]; exact mem_zmultiples _)
  have e := congrArg (AddSubgroup.map π) ht
  rw [AddSubgroup.map_sup,π.map_zmultiples,π.map_zmultiples,zmultiples_eq_bot.mpr ha,
    bot_sup_eq,AddSubgroup.map_top,AddMonoidHom.range_eq_top.mpr hs] at e
  exact e

variable [Fintype A] {n : ℕ}

lemma index_card (a : A) : (zmultiples a).index * addOrderOf a = Fintype.card A := by
  rw [← Nat.card_zmultiples,(zmultiples a).index_mul_card,Nat.card_eq_fintype_card]

lemma index_eq {a : A} (hn : Fintype.card A = n * addOrderOf a) : (zmultiples a).index = n :=
  Nat.mul_right_cancel (addOrderOf_pos _) ((index_card a).trans hn)

lemma quotient_size [Fintype (A ⧸ zmultiples a)]
    (hn : Fintype.card A = n * addOrderOf a) :
    Fintype.card (A ⧸ zmultiples a) = n := by
  rw [← Nat.card_eq_fintype_card,← AddSubgroup.index_eq_card,index_eq hn]

lemma proj_ne (hk : π.ker = zmultiples a) (hn : Fintype.card A = n * addOrderOf a)
    (hn3 : 3 ≤ n) (hab : AddSubgroup.closure ({a,b} : Set A) = ⊤) : π b ≠ 0 := by
  apply proj_nonzero hk
  intro e
  rw [close_two,sup_eq_left.mpr (zmultiples_le.mpr e)] at hab
  have t := AddSubgroup.index_eq_one.mpr hab
  rw [index_eq hn] at t
  omega

lemma order_constraints (ho : Odd (Fintype.card A)) (hn : Fintype.card A = n * addOrderOf a)
    (hab : AddSubgroup.closure ({a,b} : Set A) = ⊤) (htb : zmultiples b ≠ ⊤) :
    let d := Fintype.card A / addOrderOf b
    d ∣ addOrderOf a ∧ 3 ≤ d ∧ d ≤ addOrderOf a ∧ Odd d ∧
      (addOrderOf a ≤ addOrderOf b → d ≤ n) := by
  classical
  let π := QuotientAddGroup.mk' (zmultiples b)
  have hk : π.ker = zmultiples b := QuotientAddGroup.ker_mk' _
  rw [close_two,sup_comm] at hab
  have top := proj_top_two hk (QuotientAddGroup.mk'_surjective _) hab
  have eq : addOrderOf (π a) = (zmultiples b).index := by
    rw [AddSubgroup.index_eq_card,← Nat.card_zmultiples]
    exact (AddSubgroup.card_eq_iff_eq_top _).mpr top
  have d := addOrderOf_map_dvd π a
  rw [eq] at d
  have odd := ho.of_dvd_nat (show (zmultiples b).index ∣ Fintype.card A from
    ⟨_,(index_card b).symm⟩)
  have ne := mt AddSubgroup.index_eq_one.mp htb
  have low : 3 ≤ (zmultiples b).index := by obtain ⟨k,hk'⟩ := odd; omega
  have id : Fintype.card A / addOrderOf b = (zmultiples b).index := by
    rw [← index_card b,Nat.mul_div_cancel _ (addOrderOf_pos _)]
  dsimp only
  rw [id]
  refine ⟨d,low,Nat.le_of_dvd (addOrderOf_pos _) d,odd,?_⟩
  intro e
  exact Nat.le_of_mul_le_mul_right ((index_card b).le.trans
    (hn.le.trans (Nat.mul_le_mul_left n e))) (addOrderOf_pos _)

end HamSix

end
