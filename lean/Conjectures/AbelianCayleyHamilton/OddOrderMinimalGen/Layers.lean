import Conjectures.AbelianCayleyHamilton.FourRegularComplete

section


namespace HamOdd

def Merge : Prop :=
  ∀ (A Q : Type) [AddCommGroup A] [Fintype A] [AddCommGroup Q] [Fintype Q]
    (G : SimpleGraph A) (a : A) (φ : A →+ Q) (k : ℕ)
    (p : Fin k → Equiv.Perm Q) (q : Fin k → Equiv.Perm A),
    2 ≤ k → Odd (Fintype.card Q) → 3^k ≤ Fintype.card Q →
    Odd (addOrderOf a) → 3 ≤ addOrderOf a →
    Function.Surjective φ → φ.ker = AddSubgroup.zmultiples a →
    (∃ (ℓ : ℕ) (η : A →+ ZMod ℓ), 3 ≤ ℓ ∧ Odd ℓ ∧ η a = 1 ∧ ∀ i x, η (q i x) = η x) →
    (∀ i, (p i).IsCycleOn Set.univ) →
    (∀ i x, φ (q i x) = p i (φ x)) →
    (∀ i x, q i (x+a) = q i x+a) →
    (∀ i j, i≠j → ∀ x, p j x ≠ p i x ∧ p j x ≠ (p i)⁻¹ x) →
    (∀ x y, G.Adj x y ↔ (y=x+a ∨ x=y+a) ∨ ∃ i, q i x=y ∨ q i y=x) →
    HamDecomp.PermDecomp G (k+1)

end HamOdd

end

section


namespace HamOdd
open AddSubgroup Finset

variable {A Q : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
  [AddCommGroup Q] [Fintype Q] [DecidableEq Q]
  {S : Finset A} {a x : A} {k : ℕ}

def rest (S : Finset A) (a : A) := S \ {a,-a}

@[simp] lemma mem_rest : x ∈ rest S a ↔ x ∈ S ∧ x ≠ a ∧ x ≠ -a := by
  simp [rest]

structure Good (S : Finset A) (k : ℕ) : Prop where
  odd : Odd (Fintype.card A)
  nz : (0:A) ∉ S
  symm : ∀ a ∈ S, -a ∈ S
  card : S.card = 2*k
  top : AddSubgroup.closure (S : Set A) = ⊤
  min : ∀ a ∈ S, a ∉ AddSubgroup.closure (rest S a : Set A)

lemma big_order (ho : Odd (Fintype.card A)) (hx : x ≠ 0) : 3 ≤ addOrderOf x := by
  have he := ho.of_dvd_nat (addOrderOf_dvd_card (x:=x))
  have h := addOrderOf_nsmul_eq_zero x
  have hn : addOrderOf x ≠ 1 := by
    intro e
    rw [e,one_nsmul] at h
    exact hx h
  obtain ⟨j,hj⟩ := he
  omega

lemma not_self (ho : Odd (Fintype.card A)) (hx : x ≠ 0) : x ≠ -x := by
  intro e
  have h : 2 • x = 0 := by rw [two_nsmul,add_eq_zero_iff_eq_neg]; exact e
  have h' := Nat.le_of_dvd (by decide : 0 < 2) (addOrderOf_dvd_of_nsmul_eq_zero h)
  have := big_order ho hx
  omega

namespace Good
variable (h : Good S k)
include h

lemma nonzero (hx : x ∈ S) : x ≠ 0 := fun e => h.nz (e ▸ hx)

lemma distinct (hx : x ∈ S) : x ≠ -x := not_self h.odd (h.nonzero hx)

lemma order (hx : x ∈ S) : 3 ≤ addOrderOf x := big_order h.odd (h.nonzero hx)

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

lemma proj_inj (ha : a ∈ S) (φ : A →+ Q) (hφ : φ.ker = zmultiples a)
    (ho : Odd (Fintype.card Q)) : Set.InjOn φ (rest S a : Set A) := by
  intro x hx y hy e
  by_contra ne
  have hny : y ≠ -x := by
    intro he
    rw [he,map_neg] at e
    exact not_self ho (h.proj_nz ha φ hφ _ hx) e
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
    (hs : Function.Surjective φ) (ho : Odd (Fintype.card Q)) :
    Good ((rest S a).image φ) (k-1) := by
  refine ⟨ho,?_,?_,?_,h.proj_top ha φ hφ hs,?_⟩
  · intro e
    obtain ⟨x,hx,ex⟩ := mem_image.mp e
    exact h.proj_nz ha φ hφ _ hx ex
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨-x,h.symm_rest a x hx,map_neg _ _⟩
  · rw [card_image_of_injOn (h.proj_inj ha φ hφ ho),h.rest_card ha]
    omega
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    intro m
    apply h.proj_min ha φ hφ _ hx
    suffices L : AddSubgroup.closure (rest ((rest S a).image φ) (φ x) : Set Q) ≤
        (AddSubgroup.closure (rest S x : Set A)).map φ from L m
    apply (AddSubgroup.closure_le _).mpr
    intro z hz
    obtain ⟨m',p,q⟩ := mem_rest.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp m'
    have ym : y ∈ rest S x := mem_rest.mpr ⟨(mem_rest.mp hy).1,fun e => p (congrArg _ e),
      fun e => q (by rw [e,map_neg])⟩
    exact mem_map.mpr ⟨y,subset_closure ym,rfl⟩

end Good
end HamOdd

end

section


namespace HamOdd
open AddSubgroup Finset

variable {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
  {S : Finset A} {a : A} {k : ℕ}

omit [DecidableEq A] in
lemma odd_quotient (ho : Odd (Fintype.card A)) (K : AddSubgroup A) [Fintype (A ⧸ K)] :
    Odd (Fintype.card (A ⧸ K)) := by
  have e := card_eq_card_quotient_mul_card_addSubgroup K
  rw [Nat.card_eq_fintype_card (α:=A),Nat.card_eq_fintype_card (α:=A ⧸ K)] at e
  rw [e] at ho
  exact (Nat.odd_mul.mp ho).1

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
      (QuotientAddGroup.mk'_surjective K) (odd_quotient h.odd K)
    have b := ih g
    have e := card_eq_card_quotient_mul_card_addSubgroup K
    rw [Nat.card_eq_fintype_card (α:=A),Nat.card_eq_fintype_card (α:=A ⧸ K)] at e
    rw [pow_succ,e]
    exact Nat.mul_le_mul b ((h.order ha).trans_eq (Nat.card_zmultiples a).symm)

lemma Good.layers (h : Good S k) (ha : a ∈ S) :
    ∃ (ℓ : ℕ) (η : A →+ ZMod ℓ), 3 ≤ ℓ ∧ Odd ℓ ∧ η a = 1 ∧
      ∀ s ∈ rest S a, η s = 0 := by
  classical
  let H := AddSubgroup.closure (rest S a : Set A)
  let _ := Fintype.ofFinite (A ⧸ H)
  let π := QuotientAddGroup.mk' H
  have ho := odd_quotient h.odd H
  have nz : π a ≠ 0 := fun e => h.min a ha ((QuotientAddGroup.eq_zero_iff _).mp e)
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
  refine ⟨ℓ,η,big_order ho nz,ho.of_dvd_nat addOrderOf_dvd_card,?_,?_⟩
  · change (t a:ZMod ℓ) = 1
    simpa using spec a 1 (by simp)
  · intro s hs
    change (t s:ZMod ℓ) = 0
    simpa using spec s 0 (by rw [zero_smul,kill s hs])

end HamOdd

end

section


namespace HamOdd

def nextH {H : Type} [AddCommGroup H] {ℓ : ℕ} [NeZero ℓ] (τ : H)
    (x : Fin ℓ × H) : Fin ℓ × H :=
  (x.1 + 1, if x.1.val + 1 = ℓ then x.2 + τ else x.2)

def MergeH : Prop :=
  ∀ (H Q : Type) [AddCommGroup H] [Fintype H] [AddCommGroup Q] [Fintype Q]
    (ℓ : ℕ) [NeZero ℓ] (τ : H) (π : H →+ Q) (k : ℕ)
    (p : Fin k → Equiv.Perm H) (G : SimpleGraph (Fin ℓ × H)),
    2 ≤ k → Odd (Fintype.card Q) → 3^k ≤ Fintype.card Q →
    Odd (Fintype.card H) → 3 ≤ ℓ → Odd ℓ →
    Function.Surjective π → π.ker = AddSubgroup.zmultiples τ →
    (∀ i, (p i).IsCycleOn Set.univ) →
    (∀ i j, i≠j → ∀ x, p j x ≠ p i x ∧ p j x ≠ (p i)⁻¹ x) →
    (∀ i x, π (p i x) ≠ π x ∧ π (p i x) ≠ π ((p i)⁻¹ x)) →
    (∀ x y, G.Adj x y ↔ (y = nextH τ x ∨ x = nextH τ y) ∨
      (x.1 = y.1 ∧ ∃ i, p i x.2 = y.2 ∨ p i y.2 = x.2)) →
    HamDecomp.PermDecomp G (k+1)

end HamOdd

end

section


namespace HamOdd
open AddSubgroup Finset

variable {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
  {S : Finset A} {a : A} {k : ℕ}
  {H : AddSubgroup A} [Fintype H]

lemma Good.sub_good (h : Good S (k+1)) (ha : a ∈ S)
    (eH : H = AddSubgroup.closure (rest S a : Set A)) :
    ∃ T : Finset H, Good T k ∧ ∀ x : H, x ∈ T ↔ (x:A) ∈ rest S a := by
  classical
  let T := univ.filter fun x : H => (x:A) ∈ rest S a
  have memT (x : H) : x ∈ T ↔ (x:A) ∈ rest S a := by simp [T]
  have him : T.image H.subtype = rest S a := by
    ext x
    rw [mem_image]
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact (memT _).mp hy
    · intro hx
      have mx : x ∈ H := by rw [eH]; exact subset_closure hx
      exact ⟨⟨x,mx⟩,(memT _).mpr hx,rfl⟩
  refine ⟨T,⟨?_,?_,?_,?_,?_,?_⟩,memT⟩
  · have e := card_eq_card_quotient_mul_card_addSubgroup H
    rw [Nat.card_eq_fintype_card (α:=A),Nat.card_eq_fintype_card (α:=H)] at e
    have ho := h.odd
    rw [e] at ho
    exact (Nat.odd_mul.mp ho).2
  · intro hx
    exact h.nz (mem_rest.mp ((memT _).mp hx)).1
  · intro x hx
    exact (memT _).mpr (h.symm_rest a _ ((memT _).mp hx))
  · rw [← card_image_of_injOn (s:=T) H.subtype_injective.injOn,him,h.rest_card ha]
    omega
  · have e : (AddSubgroup.closure (T : Set H)).map H.subtype = H := by
      rw [AddMonoidHom.map_closure,← coe_image,him]
      exact eH.symm
    rw [eq_top_iff']
    intro x
    have mx : (x:A) ∈ (AddSubgroup.closure (T : Set H)).map H.subtype := by
      rw [e]
      exact x.property
    obtain ⟨y,hy,ey⟩ := mem_map.mp mx
    exact (Subtype.ext ey : y = x) ▸ hy
  · intro x hx he
    apply h.min _ (mem_rest.mp ((memT _).mp hx)).1
    suffices l : AddSubgroup.closure (rest T x : Set H) ≤
        (AddSubgroup.closure (rest S (x:A) : Set A)).comap H.subtype from mem_comap.mp (l he)
    apply (AddSubgroup.closure_le _).mpr
    intro y hy
    obtain ⟨my,p,q⟩ := mem_rest.mp hy
    apply mem_comap.mpr
    exact subset_closure (mem_rest.mpr ⟨(mem_rest.mp ((memT _).mp my)).1,
      fun e => p (Subtype.ext e),fun e => q (Subtype.ext e)⟩)

end HamOdd

end

section


namespace HamOdd
open AddSubgroup Finset

variable {A Q : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
  [AddCommGroup Q]
  {S : Finset A} {a : A} {k : ℕ}
  {H : AddSubgroup A} [Fintype H]

lemma Good.coordinates (h : Good S k) (ha : a ∈ S)
    (eH : H = AddSubgroup.closure (rest S a : Set A))
    (φ : A →+ Q) (hφ : φ.ker = zmultiples a) (hs : Function.Surjective φ) :
    ∃ (ℓ : ℕ) (τ : H), 3 ≤ ℓ ∧ Odd ℓ ∧ (τ:A) = ℓ • a ∧
      Function.Bijective (fun z : Fin ℓ × H => z.1.val • a + (z.2:A)) ∧
      Function.Surjective (φ.comp H.subtype) ∧ (φ.comp H.subtype).ker = zmultiples τ := by
  classical
  let _ := Fintype.ofFinite (A ⧸ H)
  let ρ := QuotientAddGroup.mk' H
  have ho := odd_quotient h.odd H
  have zero (x : A) : ρ x = 0 ↔ x ∈ H := QuotientAddGroup.eq_zero_iff _
  have nz : ρ a ≠ 0 := fun e => h.min a ha (by rw [← eH]; exact (zero _).mp e)
  have left : AddSubgroup.closure (S : Set A) ≤ (zmultiples (ρ a)).comap ρ := by
    apply (AddSubgroup.closure_le _).mpr
    intro x hx
    apply mem_comap.mpr
    by_cases p : x = a
    · rw [p]; exact mem_zmultiples _
    by_cases q : x = -a
    · rw [q,map_neg]; exact neg_mem (mem_zmultiples _)
    have mx : x ∈ H := by rw [eH]; exact subset_closure (mem_rest.mpr ⟨hx,p,q⟩)
    rw [(zero _).mpr mx]
    exact zero_mem _
  rw [h.top] at left
  have full : zmultiples (ρ a) = ⊤ := by
    rw [eq_top_iff']
    intro y
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective H y
    exact mem_comap.mp (left (show x ∈ (⊤ : AddSubgroup A) from trivial))
  let ℓ := addOrderOf (ρ a)
  let τ : H := ⟨ℓ • a,(zero _).mp (by rw [map_nsmul]; exact addOrderOf_nsmul_eq_zero _)⟩
  let coord := fun z : Fin ℓ × H => z.1.val • a + (z.2:A)
  have ht : (τ:A) = ℓ • a := rfl
  have bij : Function.Bijective coord := by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · rintro ⟨i,x⟩ ⟨j,y⟩ hxy
      change i.val • a + (x:A) = j.val • a + (y:A) at hxy
      have hij := congrArg ρ hxy
      rw [map_add,map_add,map_nsmul,map_nsmul,(zero _).mpr x.property,
        (zero _).mpr y.property,add_zero,add_zero] at hij
      have he : i = j := Fin.ext ((nsmul_eq_nsmul_iff_modEq.mp hij).eq_of_lt_of_lt i.isLt j.isLt)
      subst j
      exact Prod.ext rfl (Subtype.ext (add_left_cancel hxy))
    · rw [Fintype.card_prod,Fintype.card_fin]
      change addOrderOf (ρ a) * _ = _
      rw [addOrderOf_eq_card_of_zmultiples_eq_top full,← Nat.card_eq_fintype_card (α:=H),
        ← card_eq_card_quotient_mul_card_addSubgroup H,Nat.card_eq_fintype_card]
  have ea : φ a = 0 := AddMonoidHom.mem_ker.mp (by rw [hφ]; exact mem_zmultiples _)
  refine ⟨ℓ,τ,big_order ho nz,ho.of_dvd_nat addOrderOf_dvd_card,ht,bij,?_,?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := hs y
    obtain ⟨⟨i,u⟩,rfl⟩ := bij.surjective x
    refine ⟨u,?_⟩
    change φ (u:A) = φ (i.val • a + (u:A))
    rw [map_add,map_nsmul,ea,smul_zero,zero_add]
  · apply le_antisymm
    · intro x hx
      have mx : (x:A) ∈ φ.ker := hx
      rw [hφ] at mx
      obtain ⟨z,hz⟩ := mem_zmultiples_iff.mp mx
      have hm : z • ρ a = 0 := by rw [← map_zsmul,hz]; exact (zero _).mpr x.property
      obtain ⟨j,ej⟩ := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hm
      apply mem_zmultiples_iff.mpr
      refine ⟨j,Subtype.ext ?_⟩
      change j • (τ:A) = (x:A)
      rw [ht,← hz,ej,mul_comm,mul_smul,Nat.cast_smul_eq_nsmul]
    · apply zmultiples_le.mpr
      apply AddMonoidHom.mem_ker.mpr
      change φ (τ:A) = 0
      rw [ht,map_nsmul,ea,smul_zero]

omit [Fintype A] [DecidableEq A] [Fintype H] in
lemma coord_next {ℓ : ℕ} [NeZero ℓ] {τ : H} (hl : 3 ≤ ℓ) (ht : (τ:A) = ℓ • a)
    (x : Fin ℓ × H) :
    (nextH τ x).1.val • a + ((nextH τ x).2:A) = x.1.val • a + (x.2:A) + a := by
  simp only [nextH,Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < ℓ by omega)]
  by_cases e : x.1.val + 1 = ℓ
  · rw [ite_eq_left e,e,Nat.mod_self,zero_smul,zero_add]
    change (x.2:A) + (τ:A) = _
    rw [ht,congrArg (fun r : ℕ => r • a) e.symm,add_smul,one_smul]
    abel
  · rw [ite_eq_right e,Nat.mod_eq_of_lt (show x.1.val + 1 < ℓ by omega),add_smul,one_smul]
    abel

end HamOdd

end

section


namespace HamOdd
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
    (ho : Odd (Fintype.card Q)) (sol : PermDecomp
      (addCayley (↑((rest S a).image φ) : Set Q)) k) :
    PermDecomp (addCayley (S : Set A)) (k+1) := by
  have hq : Good ((rest S a).image φ) k := h.proj_good ha φ hφ hs ho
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
    (h.proj_inj ha φ hφ ho) p step hm he hc
  obtain ⟨ℓ,η,hℓ,hoℓ,hη,hz⟩ := h.layers ha
  refine merge A Q _ a φ k p q hk ho (size_min _ hq)
    (h.odd.of_dvd_nat addOrderOf_dvd_card) (h.order ha) hs hφ
    ⟨ℓ,η,hℓ,hoℓ,hη,?_⟩ hp (fun i => lift_proj φ (p i) (step i) (he i))
    hcomm hd (h.cover ha q hstep cov)
  intro i x
  rw [hqa,map_add,hz _ (hm _ _),add_zero]

end HamOdd

end

section


namespace HamOdd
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
    obtain ⟨a,ha⟩ := h.exists_mem (Nat.succ_pos _)
    let K := zmultiples a
    let _ := Fintype.ofFinite (A ⧸ K)
    let φ := QuotientAddGroup.mk' K
    have hs := QuotientAddGroup.mk'_surjective K
    have ho := odd_quotient h.odd K
    have hφ : φ.ker = zmultiples a := QuotientAddGroup.ker_mk' K
    have hq : Good ((rest S a).image φ) k := h.proj_good ha φ hφ hs ho
    exact lift_step merge h ha (by omega) φ hφ hs ho (ih _ _ hp hq)

theorem assemble (merge : Merge)
    (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A) (k : ℕ)
    (ho : Odd (Fintype.card A))
    (hs : 1 ≤ k ∧ (0:A) ∉ S ∧ (∀ s ∈ S, -s ∈ S) ∧ S.card = 2*k ∧
      AddSubgroup.closure (S : Set A) = ⊤)
    (hm : ∀ s ∈ S, AddSubgroup.closure ((S \ {s,-s} : Finset A) : Set A) ≠ ⊤) :
    HasHamiltonDecomp (addCayley (S : Set A)) k := by
  obtain ⟨hk,hz,hn,hc,ht⟩ := hs
  have h : Good S k := by
    refine ⟨ho,hz,hn,hc,ht,?_⟩
    intro a ha bad
    apply hm a ha
    apply eq_top_iff.mpr
    rw [← ht]
    apply (AddSubgroup.closure_le _).mpr
    intro x hx
    by_cases b : x = a
    · exact b.symm ▸ bad
    by_cases c : x = -a
    · rw [c]
      exact neg_mem bad
    exact subset_closure (show x ∈ rest S a from mem_rest.mpr ⟨hx,b,c⟩)
  exact (perm_iff _ _ (h.card_three hk)).mpr (solve merge k A S hk h)

end HamOdd

end

section


namespace HamOdd
open HamDecomp SimpleGraph AddSubgroup Finset

variable {A Q : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
  [AddCommGroup Q] [Fintype Q]
  {S : Finset A} {a : A} {k : ℕ}
  {H : AddSubgroup A} [Fintype H] {T : Finset H}

lemma forward_ne_back {X : Type} [Fintype X] {p : Equiv.Perm X}
    (hp : p.IsCycleOn Set.univ) (hx : 3 ≤ Fintype.card X) (x : X) : p x ≠ p⁻¹ x := by
  intro e
  have eq : (p ^ (2:ℕ)) x = (p ^ (0:ℕ)) x := by
    rw [pow_two,Equiv.Perm.mul_apply,e]
    simp
  have h : p.IsCycleOn (↑(univ : Finset X) : Set X) := by simpa using hp
  have b : (2 : ℕ) = 0 := h.injOn_pow_apply (Finset.mem_univ x)
    (show 2 < (univ : Finset X).card by rw [card_univ]; omega)
    (show 0 < (univ : Finset X).card by rw [card_univ]; omega) eq
  omega

lemma Good.forward_proj (h : Good S (k+1)) (ha : a ∈ S) (hk : 1 ≤ k)
    (ht : Good T k) (memT : ∀ x : H, x ∈ T ↔ (x:A) ∈ rest S a)
    (φ : A →+ Q) (hφ : φ.ker = zmultiples a) (ho : Odd (Fintype.card Q))
    {p : Equiv.Perm H} (hp : p.IsCycleOn Set.univ)
    (hadj : ∀ x, (addCayley (T : Set H)).Adj x (p x)) (x : H) :
    (φ.comp H.subtype) (p x) ≠ (φ.comp H.subtype) x ∧
    (φ.comp H.subtype) (p x) ≠ (φ.comp H.subtype) (p⁻¹ x) := by
  classical
  have nb (y : H) (hy : (addCayley (T : Set H)).Adj x y) : (y:A) - (x:A) ∈ rest S a :=
    (memT _).mp (ht.adj.mp hy)
  have m := nb (p x) (hadj x)
  have b : (addCayley (T : Set H)).Adj x (p⁻¹ x) := by simpa using (hadj (p⁻¹ x)).symm
  change φ (p x:A) ≠ φ (x:A) ∧ φ (p x:A) ≠ φ (p⁻¹ x:A)
  constructor
  · intro e
    apply h.proj_nz ha φ hφ _ m
    rw [map_sub,e,sub_self]
  · intro e
    have eq := h.proj_inj ha φ hφ ho m (nb _ b) (by rw [map_sub,map_sub,e])
    exact forward_ne_back hp (ht.card_three hk) x (Subtype.ext (sub_left_inj.mp eq))

omit [Fintype A] in
lemma Good.adj_perms (ht : Good T k) (p : Fin k → Equiv.Perm H)
    (hadj : ∀ i x, (addCayley (T : Set H)).Adj x (p i x))
    (hc : ∀ e ∈ (addCayley (T : Set H)).edgeSet, ∃ i x, e = s(x,p i x))
    (x y : H) : y-x ∈ T ↔ ∃ i, p i x = y ∨ p i y = x := by
  rw [← ht.adj]
  constructor
  · intro h
    obtain ⟨i,z,e⟩ := hc _ ((mem_edgeSet _).mpr h)
    refine ⟨i,?_⟩
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro ⟨i,e|e⟩
    · exact e ▸ hadj i x
    · exact e ▸ (hadj i y).symm

end HamOdd

end

section


namespace HamOdd
open HamDecomp SimpleGraph AddSubgroup Finset

variable {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
  {S : Finset A} {a : A} {k ℓ : ℕ}
  {H : AddSubgroup A} [Fintype H] {T : Finset H}

omit [Fintype A] [Fintype H] in
lemma same_layer (eH : H = AddSubgroup.closure (rest S a : Set A))
    (memT : ∀ x : H, x ∈ T ↔ (x:A) ∈ rest S a)
    (e : Fin ℓ × H ≃ A) (he : ∀ x, e x = x.1.val • a + (x.2:A))
    (x y : Fin ℓ × H) : e y - e x ∈ rest S a ↔ x.1 = y.1 ∧ y.2 - x.2 ∈ T := by
  have eq (h : x.1 = y.1) : e y - e x = ((y.2 - x.2:H):A) := by
    rw [he,he,h,add_sub_add_left_eq_sub]
    rfl
  constructor
  · intro h
    have s : (rest S a : Set A) ⊆ H := by rw [eH]; exact subset_closure
    have m : e y - e x ∈ H := s h
    let z : H := ⟨e y - e x,m⟩
    have ee : (x.1,x.2+z) = y := by
      apply e.injective
      rw [he]
      change x.1.val • a + ((x.2:A) + (e y - e x)) = e y
      rw [← add_assoc,← he,add_sub_cancel]
    have aeq : x.1 = y.1 := by have t := congrArg Prod.fst ee; exact t
    rw [eq aeq] at h
    exact ⟨aeq,(memT _).mpr h⟩
  · rintro ⟨aeq,h⟩
    rw [eq aeq]
    exact (memT _).mp h

lemma Good.coord_edges [NeZero ℓ] {τ : H} (h : Good S (k+1)) (ha : a ∈ S)
    (eH : H = AddSubgroup.closure (rest S a : Set A))
    (ht : Good T k) (memT : ∀ x : H, x ∈ T ↔ (x:A) ∈ rest S a)
    (p : Fin k → Equiv.Perm H)
    (hadj : ∀ i x, (addCayley (T : Set H)).Adj x (p i x))
    (hc : ∀ e ∈ (addCayley (T : Set H)).edgeSet, ∃ i x, e = s(x,p i x))
    (e : Fin ℓ × H ≃ A) (he : ∀ x, e x = x.1.val • a + (x.2:A))
    (hl : 3 ≤ ℓ) (hτ : (τ:A) = ℓ • a)
    (x y : Fin ℓ × H) :
    (SimpleGraph.comap e (addCayley (S : Set A))).Adj x y ↔
      (y = nextH τ x ∨ x = nextH τ y) ∨
      (x.1 = y.1 ∧ ∃ i, p i x.2 = y.2 ∨ p i y.2 = x.2) := by
  have vertical (u v : Fin ℓ × H) : v = nextH τ u ↔ e v - e u = a := by
    rw [← e.injective.eq_iff,he (nextH τ u),coord_next hl hτ,← he u,
      sub_eq_iff_eq_add,add_comm a]
  rw [SimpleGraph.comap_adj,h.adj,vertical,vertical,
    ← ht.adj_perms p hadj hc,← same_layer eH memT e he,mem_rest]
  constructor
  · intro m
    by_cases ea : e y - e x = a
    · exact Or.inl (Or.inl ea)
    by_cases eb : e y - e x = -a
    · exact Or.inl (Or.inr (by rw [← neg_sub,eb,neg_neg]))
    exact Or.inr ⟨m,ea,eb⟩
  · rintro ((e'|e')|⟨m,_⟩)
    · rwa [e']
    · rw [← neg_sub,e']
      exact h.symm _ ha
    · exact m

end HamOdd

end

section


namespace HamOdd
open HamDecomp SimpleGraph AddSubgroup Finset

lemma solveH (merge : MergeH) (k : ℕ) : ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A]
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
    obtain ⟨a,ha⟩ := h.exists_mem (Nat.succ_pos _)
    let K := zmultiples a
    let _ := Fintype.ofFinite (A ⧸ K)
    let φ := QuotientAddGroup.mk' K
    have hs := QuotientAddGroup.mk'_surjective K
    have ho := odd_quotient h.odd K
    have hφ : φ.ker = zmultiples a := QuotientAddGroup.ker_mk' K
    have hq : Good ((rest S a).image φ) k := h.proj_good ha φ hφ hs ho
    let H := AddSubgroup.closure (rest S a : Set A)
    let _ := Fintype.ofFinite H
    obtain ⟨T,ht,memT⟩ := h.sub_good (H:=H) ha rfl
    obtain ⟨p,pc,pa,pd,pe⟩ := ih _ T hp ht
    obtain ⟨ℓ,τ,hl,ol,et,bj,sj,ker⟩ := h.coordinates (H:=H) ha rfl φ hφ hs
    let _ : NeZero ℓ := ⟨by omega⟩
    let e : Fin ℓ × H ≃ A := Equiv.ofBijective _ bj
    let G := SimpleGraph.comap e (addCayley (S : Set A))
    apply HamFour.transport (P:=G) e (fun _ _ => Iff.rfl)
    exact merge H (A ⧸ K) ℓ τ (φ.comp H.subtype) k p G (by omega) ho (size_min k hq)
      ht.odd hl ol sj ker pc pd (fun i => h.forward_proj ha hp ht memT φ hφ ho (pc i) (pa i))
      (h.coord_edges ha rfl ht memT p pa pe e (fun _ => rfl) hl et)

theorem assembleH (merge : MergeH)
    (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A) (k : ℕ)
    (ho : Odd (Fintype.card A))
    (hs : 1 ≤ k ∧ (0:A) ∉ S ∧ (∀ s ∈ S, -s ∈ S) ∧ S.card = 2*k ∧
      AddSubgroup.closure (S : Set A) = ⊤)
    (hm : ∀ s ∈ S, AddSubgroup.closure ((S \ {s,-s} : Finset A) : Set A) ≠ ⊤) :
    HasHamiltonDecomp (addCayley (S : Set A)) k := by
  obtain ⟨hk,hz,hn,hc,ht⟩ := hs
  have h : Good S k := by
    refine ⟨ho,hz,hn,hc,ht,?_⟩
    intro a ha bad
    apply hm a ha
    apply eq_top_iff.mpr
    rw [← ht]
    apply (AddSubgroup.closure_le _).mpr
    intro x hx
    by_cases b : x = a
    · exact b.symm ▸ bad
    by_cases c : x = -a
    · rw [c]
      exact neg_mem bad
    exact subset_closure (show x ∈ rest S a from mem_rest.mpr ⟨hx,b,c⟩)
  exact (perm_iff _ _ (h.card_three hk)).mpr (solveH merge k A S hk h)

end HamOdd

end

section


theorem oddMinimalH (merge : HamOdd.MergeH) : (by
  let HasHamiltonDecomp : ∀ {V : Type} [DecidableEq V], (SimpleGraph V → ℕ → Prop) :=
    fun {V} _ G k =>
      ∃ (u : Fin k → V) (c : ∀ i, G.Walk (u i) (u i)),
        (∀ i, (c i).IsHamiltonianCycle) ∧
        (∀ i j, (i ≠ j → ∀ e ∈ (c i).edges, e ∉ (c j).edges)) ∧
        (∀ e ∈ G.edgeSet, ∃ i, e ∈ (c i).edges)
  let IsValidCayleyGen : ∀ {A : Type} [AddCommGroup A], (Finset A → ℕ → Prop) :=
    fun {A} _ S k =>
      1 ≤ k ∧ (0 : A) ∉ S ∧ (∀ s ∈ S, -s ∈ S) ∧ S.card = 2 * k ∧
      AddSubgroup.closure (S : Set A) = ⊤
  exact ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A) (k : ℕ),
    Odd (Fintype.card A) → IsValidCayleyGen S k →
    (∀ s ∈ S, AddSubgroup.closure ((S \ {s, -s} : Finset A) : Set A) ≠ ⊤) →
    HasHamiltonDecomp (SimpleGraph.addCayley (S : Set A)) k) := by
  exact HamOdd.assembleH merge

end
