import Conjectures.AbelianCayleyHamilton.OddOrderMinimalGen

/- Reduction by a cyclic subgroup. Adapted from the verified
   OddOrderMinimalGen.Layers module. The doubled-generator condition
   replaces both uses of oddness in the descent. -/

namespace EvenLift
open AddSubgroup Finset
open HamOdd (rest mem_rest)
def Merge : Prop :=
  ∀ (A Q : Type) [AddCommGroup A] [Fintype A] [AddCommGroup Q] [Fintype Q]
    (G : SimpleGraph A) (a : A) (φ : A →+ Q) (k : ℕ)
    (p : Fin k → Equiv.Perm Q) (q : Fin k → Equiv.Perm A),
    2 ≤ k → 3^k ≤ Fintype.card Q →
    Even (addOrderOf a) → 3 ≤ addOrderOf a →
    Function.Surjective φ → φ.ker = AddSubgroup.zmultiples a →
    (∃ (ℓ : ℕ) (η : A →+ ZMod ℓ), 3 ≤ ℓ ∧ η a = 1 ∧ ∀ i x, η (q i x) = η x) →
    (∀ i, (p i).IsCycleOn Set.univ) →
    (∀ i x, φ (q i x) = p i (φ x)) →
    (∀ i x, q i (x+a) = q i x+a) →
    (∀ i j, i≠j → ∀ x, p j x ≠ p i x ∧ p j x ≠ (p i)⁻¹ x) →
    (∀ i j, i≠j → ∀ x,
      (p j (p j x) ≠ p i x ∧ p j (p j x) ≠ (p i)⁻¹ x) ∨
      (p j (p j (p j x)) ≠ p i (p j x) ∧ p j (p j (p j x)) ≠ (p i)⁻¹ (p j x))) →
    (∀ x y, G.Adj x y ↔ (y=x+a ∨ x=y+a) ∨ ∃ i, q i x=y ∨ q i y=x) →
    HamDecomp.PermDecomp G (k+1)


variable {A Q : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
  [AddCommGroup Q] [Fintype Q] [DecidableEq Q]
  {S : Finset A} {a x : A} {k : ℕ}

structure Good (S : Finset A) (k : ℕ) : Prop where
  nz : (0:A) ∉ S
  symm : ∀ a ∈ S, -a ∈ S
  card : S.card = 2*k
  top : AddSubgroup.closure (S : Set A) = ⊤
  strong : ∀ a ∈ S, a + a ∉ AddSubgroup.closure (rest S a : Set A)

lemma big_order (hn : x + x ≠ 0) : 3 ≤ addOrderOf x := by
  have pos := addOrderOf_pos x
  have u := addOrderOf_nsmul_eq_zero x
  by_contra! lt
  rcases (show addOrderOf x = 1 ∨ addOrderOf x = 2 by omega) with h|h
  · rw [h,one_nsmul] at u
    exact hn (by simp [u])
  · exact hn (by rwa [h,two_nsmul] at u)

namespace Good
variable (h : Good S k)
include h

lemma min (x) (hx : x ∈ S) : x ∉ AddSubgroup.closure (rest S x : Set A) := by
  intro m
  exact h.strong x hx (add_mem m m)

lemma dbl (hx : x ∈ S) : x+x ≠ 0 := by
  intro e
  apply h.strong x hx
  rw [e]
  exact zero_mem _

lemma distinct (hx : x ∈ S) : x ≠ -x :=
  fun e => h.dbl hx (add_eq_zero_iff_eq_neg.mpr e)

lemma order (hx : x ∈ S) : 3 ≤ addOrderOf x := big_order (h.dbl hx)

lemma nonzero (hx : x ∈ S) : x ≠ 0 := fun e => h.nz (e ▸ hx)

lemma exists_mem (hk : 1 ≤ k) : ∃ a, a ∈ S := card_pos.mp (by rw [h.card]; omega)

lemma symm_rest (a : A) (x) (hx : x ∈ rest S a) : -x ∈ rest S a := by
  obtain ⟨m,p,q⟩ := mem_rest.mp hx
  exact mem_rest.mpr ⟨h.symm _ m, fun e => q (neg_eq_iff_eq_neg.mp e), fun e => p (neg_inj.mp e)⟩

lemma rest_card (ha : a ∈ S) : (rest S a).card = 2*k-2 := by
  have hh : ({a,-a} : Finset A) ⊆ S := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact ha
    · exact h.symm _ ha
  rw [rest, card_sdiff_of_subset hh, card_pair (h.distinct ha),h.card]

lemma remove_mem (ha : a ∈ S) (hx : x ∈ rest S a) : a ∈ rest S x := by
  obtain ⟨_,p,q⟩ := mem_rest.mp hx
  exact mem_rest.mpr ⟨ha,p.symm,fun e => q (neg_eq_iff_eq_neg.mp e.symm)⟩

lemma proj_min (ha : a ∈ S) (φ : A →+ Q) (hφ : φ.ker = zmultiples a)
    (x) (hx : x ∈ rest S a) : φ x ∉ (AddSubgroup.closure (rest S x : Set A)).map φ := by
  let K := AddSubgroup.closure (rest S x : Set A)
  have lk : φ.ker ≤ K := by
    rw [hφ,zmultiples_le]
    exact subset_closure (h.remove_mem ha hx)
  intro hy
  have m : x ∈ (K.map φ).comap φ := mem_comap.mpr hy
  rw [comap_map_eq,sup_eq_left.mpr lk] at m
  exact h.min x (mem_rest.mp hx).1 m

lemma proj_nz (ha : a ∈ S) (φ : A →+ Q) (hφ : φ.ker = zmultiples a)
    (x) (hx : x ∈ rest S a) : φ x ≠ 0 := by
  intro e
  apply h.proj_min ha φ hφ x hx
  rw [e]
  exact zero_mem _


lemma proj_dbl (ha : a ∈ S) (φ : A →+ Q) (hφ : φ.ker = zmultiples a)
    (x) (hx : x ∈ rest S a) : φ x + φ x ∉ (AddSubgroup.closure (rest S x : Set A)).map φ := by
  let K := AddSubgroup.closure (rest S x : Set A)
  have lk : φ.ker ≤ K := by
    rw [hφ,zmultiples_le]
    exact subset_closure (h.remove_mem ha hx)
  intro hy
  rw [← map_add] at hy
  have m : x+x ∈ (K.map φ).comap φ := mem_comap.mpr hy
  rw [comap_map_eq,sup_eq_left.mpr lk] at m
  exact h.strong x (mem_rest.mp hx).1 m

lemma proj_inj (ha : a ∈ S) (φ : A →+ Q) (hφ : φ.ker = zmultiples a)
    : Set.InjOn φ (rest S a : Set A) := by
  intro x hx y hy e
  by_contra ne
  have hny : y ≠ -x := by
    intro he
    rw [he,map_neg] at e
    apply h.proj_dbl ha φ hφ _ hx
    rw [add_eq_zero_iff_eq_neg.mpr e]
    exact zero_mem _
  apply h.proj_min ha φ hφ _ hx
  have m : y ∈ rest S x := mem_rest.mpr ⟨(mem_rest.mp hy).1,Ne.symm ne,hny⟩
  exact mem_map.mpr ⟨y,subset_closure m,e.symm⟩

lemma proj_top (_ha : a ∈ S) (φ : A →+ Q) (hφ : φ.ker = zmultiples a)
    (hs : Function.Surjective φ) :
    AddSubgroup.closure (↑((rest S a).image φ) : Set Q) = ⊤ := by
  let L := AddSubgroup.closure (↑((rest S a).image φ) : Set Q)
  have e : φ a = 0 := AddMonoidHom.mem_ker.mp (by rw [hφ]; exact mem_zmultiples _)
  have H : AddSubgroup.closure (S : Set A) ≤ L.comap φ := by
    apply (AddSubgroup.closure_le _).mpr
    intro x hx
    apply mem_comap.mpr
    by_cases p : x = a
    · rw [p,e]; exact zero_mem _
    by_cases q : x = -a
    · rw [q,map_neg,e,neg_zero]; exact zero_mem _
    have m : x ∈ rest S a := mem_rest.mpr ⟨hx,p,q⟩
    exact subset_closure (mem_image.mpr ⟨x,m,rfl⟩)
  rw [h.top] at H
  rw [eq_top_iff']
  intro y
  obtain ⟨x,rfl⟩ := hs y
  exact mem_comap.mp (H (show x ∈ (⊤ : AddSubgroup A) from trivial))

lemma proj_good (ha : a ∈ S) (φ : A →+ Q) (hφ : φ.ker = zmultiples a)
    (hs : Function.Surjective φ) :
    Good ((rest S a).image φ) (k-1) := by
  refine ⟨?_,?_,?_,h.proj_top ha φ hφ hs,?_⟩
  · intro e
    obtain ⟨x,hx,ex⟩ := mem_image.mp e
    exact h.proj_nz ha φ hφ _ hx ex
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨-x,h.symm_rest a x hx,map_neg _ _⟩
  · rw [card_image_of_injOn (h.proj_inj ha φ hφ),h.rest_card ha]
    omega
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    intro m
    apply h.proj_dbl ha φ hφ _ hx
    suffices L : AddSubgroup.closure (rest ((rest S a).image φ) (φ x) : Set Q) ≤
        (AddSubgroup.closure (rest S x : Set A)).map φ from L m
    apply (AddSubgroup.closure_le _).mpr
    intro z hz
    obtain ⟨m',p,q⟩ := mem_rest.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp m'
    have ym : y ∈ rest S x := mem_rest.mpr ⟨(mem_rest.mp hy).1,fun e => p (congrArg _ e),
      fun e => q (by rw [e,map_neg])⟩
    exact mem_map.mpr ⟨y,subset_closure ym,rfl⟩

lemma even_gen (he : Even (Fintype.card A)) : ∃ a ∈ S, Even (addOrderOf a) := by
  classical
  by_contra! hn
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨b,hb⟩ := exists_prime_addOrderOf_dvd_card (G:=A) 2 (even_iff_two_dvd.mp he)
  have gen : b ∈ AddSubgroup.closure (S : Set A) := by rw [h.top]; trivial
  have ho (x) (hx : x ∈ S) : Odd (addOrderOf x) := by
    exact hn x hx
  have all (x : A) (hx : x ∈ AddSubgroup.closure (S : Set A)) :
      ∃ n : ℕ, Odd n ∧ n • x = 0 := by
    induction hx using AddSubgroup.closure_induction with
    | mem y hy => exact ⟨_,ho y hy,addOrderOf_nsmul_eq_zero y⟩
    | zero => exact ⟨1,by decide, by simp⟩
    | add y z _ _ a b =>
      obtain ⟨m,hm,e⟩ := a
      obtain ⟨n,hn,f⟩ := b
      exact ⟨m*n,hm.mul hn,by
        rw [smul_add,mul_smul _ _ z,f,smul_zero,mul_comm,mul_smul,e,smul_zero,add_zero]⟩
    | neg y _ a =>
      obtain ⟨m,hm,e⟩ := a
      exact ⟨m,hm,by rw [smul_neg,e,neg_zero]⟩
  obtain ⟨m,hm,e⟩ := all b gen
  have h2 := hm.of_dvd_nat (addOrderOf_dvd_of_nsmul_eq_zero e)
  rw [hb] at h2
  exact (by decide : ¬Odd 2) h2

end Good

lemma size_min (k : ℕ) : ∀ {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    {S : Finset A}, Good S k → 3^k ≤ Fintype.card A := by
  classical
  induction k with
  | zero =>
    intro A _ _ _ S _
    rw [pow_zero]
    exact Fintype.card_pos
  | succ k ih =>
    intro A _ _ _ S h
    obtain ⟨a,ha⟩ := h.exists_mem (Nat.succ_pos k)
    let K := zmultiples a
    let _ := Fintype.ofFinite (A ⧸ K)
    have g := h.proj_good ha (QuotientAddGroup.mk' K) (QuotientAddGroup.ker_mk' K)
      (QuotientAddGroup.mk'_surjective K)
    have b := ih g
    have e := card_eq_card_quotient_mul_card_addSubgroup K
    rw [Nat.card_eq_fintype_card (α:=A),Nat.card_eq_fintype_card (α:=A ⧸ K)] at e
    rw [pow_succ,e]
    exact Nat.mul_le_mul b ((h.order ha).trans_eq (Nat.card_zmultiples a).symm)

lemma Good.layers (h : Good S k) (ha : a ∈ S) :
    ∃ (ℓ : ℕ) (η : A →+ ZMod ℓ), 3 ≤ ℓ ∧ η a = 1 ∧
      ∀ s ∈ rest S a, η s = 0 := by
  classical
  let H := AddSubgroup.closure (rest S a : Set A)
  let _ := Fintype.ofFinite (A ⧸ H)
  let π := QuotientAddGroup.mk' H

  have nz : π a + π a ≠ 0 := by
    rw [← map_add]
    exact fun e => h.strong a ha ((QuotientAddGroup.eq_zero_iff _).mp e)
  have kill (s) (hs : s ∈ rest S a) : π s = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr (subset_closure hs)
  have L : AddSubgroup.closure (S : Set A) ≤ (zmultiples (π a)).comap π := by
    apply (AddSubgroup.closure_le _).mpr
    intro x hx
    apply mem_comap.mpr
    by_cases p : x = a
    · rw [p]; exact mem_zmultiples _
    by_cases q : x = -a
    · rw [q,map_neg]; exact neg_mem (mem_zmultiples _)
    rw [kill _ (mem_rest.mpr ⟨hx,p,q⟩)]
    exact zero_mem _
  rw [h.top] at L
  have repr (x : A) : ∃ z : ℤ, z • π a = π x :=
    mem_zmultiples_iff.mp (mem_comap.mp (L (show x ∈ (⊤ : AddSubgroup A) from trivial)))
  choose t ht using repr
  let ℓ := addOrderOf (π a)
  have spec (x) (z : ℤ) (hz : z • π a = π x) : (t x : ZMod ℓ) = (z : ZMod ℓ) :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mpr (zsmul_eq_zsmul_iff_modEq.mp ((ht x).trans hz.symm))
  let η : A →+ ZMod ℓ :=
    { toFun := fun x => (t x : ZMod ℓ)
      map_zero' := by simpa using spec 0 0 (by simp)
      map_add' := fun x y => by
        simpa using spec (x+y) (t x+t y) (by rw [add_smul,ht,ht,map_add]) }
  refine ⟨ℓ,η,big_order nz,?_,?_⟩
  · change (t a:ZMod ℓ) = 1
    simpa using spec a 1 (by simp)
  · intro s hs
    change (t s:ZMod ℓ) = 0
    simpa using spec s 0 (by rw [zero_smul,kill s hs])

end EvenLift


namespace EvenLift
open HamOdd (rest mem_rest)
open HamDecomp SimpleGraph AddSubgroup Finset

variable {A Q : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
  [AddCommGroup Q] [Fintype Q] [DecidableEq Q]
  {S : Finset A} {a x y : A} {k : ℕ}

namespace Good
variable (h : Good S k)
include h

lemma adj : (addCayley (S : Set A)).Adj x y ↔ y-x ∈ S := by
  rw [addCayley_adj]
  constructor
  · rintro ⟨_,e|e⟩
    · rwa [sub_eq_neg_add]
    · rw [show y-x = -(-y+x) by abel]
      exact h.symm _ e
  · intro e
    refine ⟨fun z => h.nonzero e (sub_eq_zero.mpr z.symm), Or.inl ?_⟩
    rwa [← sub_eq_neg_add]

lemma repeated {u v z : A} (hu : u ∈ S) (hv : v ∈ S) (hz : z ∈ S)
    (e : u+v+z=0) : u=v ∨ u=z := by
  by_contra! ne
  have nv : v ≠ -u := by
    intro t
    rw [t,add_neg_cancel,zero_add] at e
    exact h.nonzero hz e
  have nz : z ≠ -u := by
    intro t
    exact h.nonzero hv (by rw [t,add_comm u,add_assoc,add_neg_cancel,add_zero] at e; exact e)
  apply h.min u hu
  have a : v ∈ rest S u := mem_rest.mpr ⟨hv,ne.1.symm,nv⟩
  have b : z ∈ rest S u := mem_rest.mpr ⟨hz,ne.2.symm,nz⟩
  rw [add_assoc] at e
  nth_rw 2 [eq_neg_of_add_eq_zero_left e]
  exact neg_mem (add_mem (subset_closure a) (subset_closure b))

lemma triangle {u v z : A} (hu : u ∈ S) (hv : v ∈ S) (hz : z ∈ S)
    (e : u+v+z=0) : u=v ∧ v=z := by
  have a := h.repeated hu hv hz e
  have b := h.repeated hv hz hu (by rw [add_comm _ u,←add_assoc,e])
  have c := h.repeated hz hu hv (by rw [add_assoc,add_comm z,e])
  grind only

lemma corners (P J : Equiv.Perm A) (hp : ∀ x, (addCayley (S : Set A)).Adj x (P x))
    (hj : ∀ x, (addCayley (S : Set A)).Adj x (J x))
    (x) (ne : J (J (J x)) ≠ x) :
    (J (J x) ≠ P x ∧ J (J x) ≠ P⁻¹ x) ∨
      (J (J (J x)) ≠ P (J x) ∧ J (J (J x)) ≠ P⁻¹ (J x)) := by
  have one (y) (hy : ¬ (J (J y) ≠ P y ∧ J (J y) ≠ P⁻¹ y)) :
      J y-y = J (J y)-J y ∧ J (J y)-J y = y-J (J y) := by
    have e : (addCayley (S : Set A)).Adj (J (J y)) y := by
      by_cases r : J (J y) = P y
      · rw [r]; exact (hp y).symm
      have t : J (J y) = P.symm y := by by_contra g; exact hy ⟨r,g⟩
      simpa only [t,P.apply_symm_apply] using hp (J (J y))
    exact h.triangle (h.adj.mp (hj y)) (h.adj.mp (hj (J y))) (h.adj.mp e) (by abel)
  by_contra bad
  obtain ⟨a,b⟩ := not_or.mp bad
  have t := (one _ a).2.symm.trans (one _ b).1
  exact ne (sub_left_inj.mp t.symm)

lemma cover (ha : a ∈ S) {m : ℕ} (q : Fin m → Equiv.Perm A)
    (step : ∀ i x, q i x - x ∈ rest S a)
    (hc : ∀ e ∈ (addCayley (rest S a : Set A)).edgeSet, ∃ i x, e = s(x,q i x)) :
    ∀ x y, (addCayley (S : Set A)).Adj x y ↔
      (y=x+a ∨ x=y+a) ∨ ∃ i, q i x=y ∨ q i y=x := by
  intro x y
  constructor
  · intro e
    have hyx := h.adj.mp e
    by_cases u : y-x=a
    · exact Or.inl (Or.inl (by rw [add_comm]; exact sub_eq_iff_eq_add.mp u))
    by_cases v : y-x= -a
    · left; right
      have z : x-y=a := by rw [← neg_sub,v,neg_neg]
      rw [add_comm]; exact sub_eq_iff_eq_add.mp z
    have hx : s(x,y) ∈ (addCayley (rest S a : Set A)).edgeSet := by
      apply (mem_edgeSet _).mpr
      apply (addCayley_adj _ _ _).mpr
      exact ⟨e.ne,Or.inl (by rw [← sub_eq_neg_add]; exact mem_rest.mpr ⟨hyx,u,v⟩)⟩
    obtain ⟨i,t,hxy⟩ := hc _ hx
    right
    refine ⟨i,?_⟩
    rcases Sym2.eq_iff.mp hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (e|⟨i,e⟩)
    · rcases e with e|e
      · apply h.adj.mpr
        rw [e,add_sub_cancel_left]
        exact ha
      · apply Adj.symm
        apply h.adj.mpr
        rw [e,add_sub_cancel_left]
        exact ha
    · rcases e with e|e
      · exact h.adj.mpr (e ▸ (mem_rest.mp (step i x)).1)
      · exact (h.adj.mpr (show x-y ∈ S from e ▸ (mem_rest.mp (step i y)).1)).symm

end Good

lemma lift_step (merge : Merge) (h : Good S (k+1)) (ha : a ∈ S) (hk : 2 ≤ k)
    (φ : A →+ Q) (hφ : φ.ker = zmultiples a) (hs : Function.Surjective φ)
    (ho : Even (addOrderOf a)) (sol : PermDecomp
      (addCayley (↑((rest S a).image φ) : Set Q)) k) :
    PermDecomp (addCayley (S : Set A)) (k+1) := by
  have hq : Good ((rest S a).image φ) k := h.proj_good ha φ hφ hs
  obtain ⟨p,hp,hadj,hd,hc⟩ := sol
  have rep (i : Fin k) (x : Q) : ∃ z ∈ rest S a, φ z = p i x - x :=
    mem_image.mp (hq.adj.mp (hadj i x))
  choose step hm he using rep
  let q := fun i => lifted φ (p i) (step i) (he i)
  have hqa (i) (x) : q i x = x + step i (φ x) := rfl
  have hpa : φ a = 0 := AddMonoidHom.mem_ker.mp (by rw [hφ]; exact mem_zmultiples _)
  have hcomm (i) (x) : q i (x+a) = q i x + a := by
    rw [hqa,hqa,map_add,hpa,add_zero]
    abel
  have hstep (i) (x) : q i x - x ∈ rest S a := by
    rw [hqa,add_sub_cancel_left]
    exact hm _ _
  rw [coe_image] at hc
  have cov := lift_coverage φ (rest S a) (h.symm_rest a) (h.proj_nz ha φ hφ)
    (h.proj_inj ha φ hφ) p step hm he hc
  obtain ⟨ℓ,η,hℓ,hη,hz⟩ := h.layers ha
  refine merge A Q _ a φ k p q hk (size_min _ hq)
    ho (h.order ha) hs hφ
    ⟨ℓ,η,hℓ,hη,?_⟩ hp (fun i => lift_proj φ (p i) (step i) (he i))
    hcomm hd ?_ (h.cover ha q hstep cov)
  · intro i x
    rw [hqa,map_add,hz _ (hm _ _),add_zero]
  intro i j _ x
  have hn : 9 ≤ Fintype.card Q :=
    (Nat.pow_le_pow_right (by decide : 0<3) hk).trans (size_min _ hq)
  exact hq.corners _ _ (hadj i) (hadj j) x (HamOdd.Place.lengths (hp j) hn x).2.2.1

end EvenLift
namespace EvenLift
open HamOdd (rest)
open HamDecomp SimpleGraph AddSubgroup Finset

variable {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
  {S : Finset A} {a : A} {k : ℕ}

lemma Good.base (h : Good S 1) : PermDecomp (addCayley (S : Set A)) 1 := by
  obtain ⟨a,ha⟩ := h.exists_mem le_rfl
  have eq : S = {a,-a} := by
    symm
    apply eq_of_subset_of_card_le
    · intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact ha
      · exact h.symm _ ha
    · rw [card_pair (h.distinct ha),h.card]
  have hgen : AddSubgroup.closure ({a} : Set A) = ⊤ := by
    apply eq_top_iff.mpr
    rw [← h.top]
    apply (AddSubgroup.closure_le _).mpr
    rw [eq,coe_pair]
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    have ma : a ∈ AddSubgroup.closure ({a} : Set A) := subset_closure (Set.mem_singleton _)
    rcases hx with rfl|rfl
    · exact ma
    · exact neg_mem ma
  let p := Equiv.addRight a
  refine ⟨fun _ => p,?_,?_,?_,?_⟩
  · intro _
    apply all_cycle p 0
    intro y
    have hy : y ∈ AddSubgroup.closure ({a} : Set A) := by rw [hgen]; trivial
    have z := additive_cycle p a (fun x => (Equiv.Perm.SameCycle.refl p x).apply_right) hy 0
    rwa [zero_add] at z
  · intro i x
    apply h.adj.mpr
    change x+a-x ∈ S
    rwa [add_sub_cancel_left]
  · intro i j ij
    exact (ij (Subsingleton.elim i j)).elim
  · intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      have m := h.adj.mp ((mem_edgeSet _).mp he)
      rw [eq,mem_insert,mem_singleton] at m
      rcases m with m|m
      · refine ⟨0,x,?_⟩
        change s(x,y)=s(x,x+a)
        rw [sub_eq_iff_eq_add.mp m,add_comm a x]
      · refine ⟨0,y,?_⟩
        change s(x,y)=s(y,y+a)
        have e' : x-y=a := by rw [← neg_sub,m,neg_neg]
        rw [sub_eq_iff_eq_add.mp e',add_comm a y,Sym2.eq_swap]

lemma Good.card_three (h : Good S k) (hk : 1 ≤ k) : 3 ≤ Fintype.card A := by
  have t := Nat.pow_le_pow_right (by decide : 0 < 3) hk
  exact (show 3 ≤ 3^k by simpa using t).trans (size_min _ h)

lemma solve (merge : Merge) (k : ℕ) : ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A]
    (S : Finset A), 1 ≤ k → Good S k → PermDecomp (addCayley (S : Set A)) k := by
  classical
  induction k with
  | zero =>
    intro A _ _ _ S hk
    omega
  | succ k ih =>
    intro A _ _ _ S _ h
    rcases Nat.eq_zero_or_pos k with he|hp
    · subst k
      exact h.base
    by_cases he : k = 1
    · subst k
      exact (perm_iff _ _ (h.card_three (by decide))).mp
        (Conjectures.AbelianCayleyHamilton.FourRegularComplete A S ⟨by decide,h.nz,h.symm,h.card,h.top⟩)
    rcases Nat.even_or_odd (Fintype.card A) with heven|hodd
    case inr =>
      have good : HamOdd.Good S (k+1) := ⟨hodd,h.nz,h.symm,h.card,h.top,h.min⟩
      exact HamOdd.solveH (HamOdd.merge_of_plan (HamOdd.oddTwisted HamOdd.third_direction))
        _ A S (Nat.succ_pos _) good
    obtain ⟨a,ha,ho⟩ := h.even_gen heven
    let K := zmultiples a
    let _ := Fintype.ofFinite (A ⧸ K)
    let φ := QuotientAddGroup.mk' K
    have hs := QuotientAddGroup.mk'_surjective K
    have hφ : φ.ker = zmultiples a := QuotientAddGroup.ker_mk' K
    have hq : Good ((rest S a).image φ) k := h.proj_good ha φ hφ hs
    exact lift_step merge h ha (by omega) φ hφ hs ho (ih _ _ hp hq)


end EvenLift
