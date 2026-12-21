import Conjectures.ListEdgeColouring.GlynnPfaffianPrimeMinusOneComplete.SignSum
import Conjectures.ListEdgeColouring.GlynnPfaffianPrimeMinusOneComplete.PfaffianExpansion

open Finset MvPolynomial LecCross OMA.BGS
open scoped Classical

namespace Glynn19
noncomputable section

variable {E V : Type} {n m k : ℕ} {p : ℕ} [Fact p.Prime]
variable {g : E → Sym2 V} {S M : Finset E} {o : Fin n ↪ V}
variable {b : Fin m × Fin 2 ≃ Fin n} {ι : Equiv.Perm (Fin m × Fin 2)}


def Label (g : E → Sym2 V) (S : Finset E) (o : Fin n ↪ V)
    (l : Fin n × Fin n → E) :=
  ∀ i j, i < j → l (i,j) ∈ S ∧ g (l (i,j)) = s(o i, o j)

variable {l : Fin n × Fin n → E}

lemma labelExists (hg : Loop g) (ho : univ.map o = Act g S) (hr : Reg g S (n-1))
    (hn : 2 ≤ n) : ∃ l, Label g S o l := by
  have hs := complete hg ho hr
  have h0 : ∀ i j : Fin n, i < j → ∃ e ∈ S, g e = s(o i, o j) :=
    fun i j h => hs _ (active ho i) _ (active ho j) (o.injective.ne h.ne)
  obtain ⟨e,_,_⟩ := h0 ⟨0,by omega⟩ ⟨1,by omega⟩ (by simp)
  let l (q : Fin n × Fin n) := if h : q.1 < q.2 then (h0 _ _ h).choose else e
  refine ⟨l,fun i j h => ?_⟩
  simp only [l,dite_eq_left h]
  exact (h0 i j h).choose_spec

lemma ordPairEq {i j x y : Fin n} (hi : i < j) (hx : x < y)
    (h : s(o i, o j) = s(o x, o y)) : i = x ∧ j = y := by
  rcases Sym2.eq_iff.mp h with hh|hh
  · exact ⟨o.injective hh.1,o.injective hh.2⟩
  · have := o.injective hh.1
    have := o.injective hh.2
    omega

lemma Label.inj (a : Label g S o l) : Set.InjOn l (upper (Fin n)) := by
  rintro ⟨i,j⟩ hi ⟨x,y⟩ hx he
  have hij : i < j := (memUpper _).mp hi
  have hxy : x < y := (memUpper _).mp hx
  have h := (a i j hij).2.symm.trans ((congrArg g he).trans (a x y hxy).2)
  exact Prod.ext (ordPairEq hij hxy h).1 (ordPairEq hij hxy h).2

lemma Label.image (a : Label g S o l) (hg : Loop g) (ho : univ.map o = Act g S)
    (hr : Reg g S k) : (upper (Fin n)).image l = S := by
  apply Finset.Subset.antisymm
  · intro e he
    obtain ⟨⟨i,j⟩,h,rfl⟩ := mem_image.mp he
    exact (a i j ((memUpper _).mp h)).1
  · intro e he
    obtain ⟨i,j,h,hg'⟩ := bd hg ho he
    obtain ⟨hx,heq⟩ := a i j h
    exact mem_image.mpr ⟨(i,j),(memUpper _).mpr h,simple hr hx he (heq.trans hg'.symm)⟩

def matSet (g : E → Sym2 V) (S : Finset E) (o : Fin n ↪ V)
    (b : Fin m × Fin 2 ≃ Fin n) (ι : Equiv.Perm (Fin m × Fin 2)) : Finset E :=
  S.filter fun e => ∃ x, g e = s(o (b x),o (b (ι x)))

lemma twice (hι : ι ∈ fpfInvolutions (Fin m × Fin 2)) (x : Fin m × Fin 2) :
    ι (ι x) = x := by
  change (ι * ι) x = x
  rw [(mem_filter.mp hι).2.1]
  rfl

lemma matIncl {e : E} (he : e ∈ matSet g S o b ι) :
    e ∈ S := (mem_filter.mp he).1

lemma matEnd (hι : ι ∈ fpfInvolutions (Fin m × Fin 2))
    {e : E} (he : e ∈ matSet g S o b ι)
    {x : Fin m × Fin 2} (hx : o (b x) ∈ g e) :
    g e = s(o (b x),o (b (ι x))) := by
  obtain ⟨y,hy⟩ := (mem_filter.mp he).2
  rw [hy] at hx
  simp only [Sym2.mem_iff, o.injective.eq_iff, b.injective.eq_iff] at hx
  rcases hx with rfl|rfl
  · exact hy
  · rw [twice hι]
    exact hy.trans Sym2.eq_swap

lemma matPM (hg : Loop g) (ho : univ.map o = Act g S) (hr : Reg g S (n-1))
    (b : Fin m × Fin 2 ≃ Fin n) (hι : ι ∈ fpfInvolutions (Fin m × Fin 2)) :
    PM g S (matSet g S o b ι) := by
  refine ⟨fun _ he => matIncl he,?_,?_⟩
  · intro e he f hf h
    obtain ⟨hne,v,hev,hfv⟩ := h
    obtain ⟨i,rfl⟩ := valid ho (vertex.mpr ⟨e,matIncl he,hev⟩)
    obtain ⟨x,rfl⟩ := b.surjective i
    exact hne (simple hr (matIncl he) (matIncl hf)
      ((matEnd hι he hev).trans (matEnd hι hf hfv).symm))
  · intro v hv
    obtain ⟨i,rfl⟩ := valid ho hv
    obtain ⟨x,rfl⟩ := b.surjective i
    obtain ⟨e,he,hg'⟩ := complete hg ho hr _ hv _ (active ho (b (ι x)))
      (o.injective.ne (b.injective.ne ((mem_filter.mp hι).2.2 x).symm))
    exact ⟨e,mem_filter.mpr ⟨he,x,hg'⟩, by simp [hg']⟩


lemma matInj (hg : Loop g) (ho : univ.map o = Act g S) (hr : Reg g S (n-1))
    (b : Fin m × Fin 2 ≃ Fin n) :
    Set.InjOn (matSet g S o b) (fpfInvolutions (Fin m × Fin 2)) := by
  intro ι hi κ hk he
  apply Equiv.ext
  intro x
  obtain ⟨e,he',hx⟩ := (matPM hg ho hr b hi).2.2 _ (active ho (b x))
  have hh := matEnd hi he' hx
  rw [he] at he'
  have h := hh.symm.trans (matEnd hk he' hx)
  rcases Sym2.eq_iff.mp h with h|h
  · exact b.injective (o.injective h.2)
  · exact (b.injective (o.injective h.2)).trans (b.injective (o.injective h.1))

lemma conjugateInv (π : Equiv.Perm (Fin m × Fin 2)) :
    π * baseInv m * π⁻¹ ∈ fpfInvolutions (Fin m × Fin 2) := by
  refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
  · have hh : baseInv m * baseInv m = 1 := by
      ext ⟨i,j⟩ : 1
      fin_cases j <;> simp [baseInv]
    group
    rw [mul_assoc π (baseInv m), hh]
    group
  · intro x
    obtain ⟨⟨i,j⟩,rfl⟩ := π.surjective x
    fin_cases j <;> simp [baseInv]

lemma matOnto (hg : Loop g) (ho : univ.map o = Act g S) (hr : Reg g S (n-1))
    (b : Fin m × Fin 2 ≃ Fin n) (hm : PM g S M) :
    ∃ ι ∈ fpfInvolutions (Fin m × Fin 2), matSet g S o b ι = M := by
  obtain ⟨t,ht⟩ := pm_index hg ho hm
  have hc : M.card = m := by
    have ha := pm_card hg ho hm
    have he : m * 2 = n := by simpa using Fintype.card_congr b
    omega
  let f : Fin m ≃ ↥M := (Fintype.equivFinOfCardEq (by simp [hc])).symm
  let π : Equiv.Perm (Fin m × Fin 2) :=
    ((Equiv.prodCongr f (Equiv.refl (Fin 2))).trans t).trans b.symm
  have hv (i : Fin m) (s : Fin 2) : b (π (i,s)) = t (f i, s) := by simp [π]
  let ι := π * baseInv m * π⁻¹
  have hi := conjugateInv π
  refine ⟨ι,hi,?_⟩
  apply Eq.symm
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro e he
    obtain ⟨i,hf⟩ := f.surjective ⟨e,he⟩
    refine mem_filter.mpr ⟨hm.1 he,π (i,0),?_⟩
    have hu : ι (π (i,0)) = π (i,1) := by simp [ι, baseInv]
    rw [hu,hv,hv,hf]
    exact ht ⟨e,he⟩
  · have ha := pm_card hg ho (matPM hg ho hr b hi)
    have hh := pm_card hg ho hm
    change (matSet g S o b ι).card * 2 = n at ha
    omega


lemma orderedConj (b : Fin m × Fin 2 ≃ Fin n)
    (hi : ι ∈ fpfInvolutions (Fin m × Fin 2)) :
    ∃ π : Equiv.Perm (Fin m × Fin 2), π * baseInv m * π⁻¹ = ι ∧
      ∀ i, b (π (i,0)) < b (π (i,1)) := by
  obtain ⟨ρ,rfl⟩ := zz07 hi
  let f (i : Fin m) := decide (b (ρ (i,1)) < b (ρ (i,0)))
  let a := pairAction 1 f
  have ha : a * baseInv m = baseInv m * a := by
    apply Equiv.ext
    rintro ⟨i,j⟩
    change a (baseInv m (i,j)) = baseInv m (a (i,j))
    fin_cases j <;> simp [a, baseInv,pairAction] <;> split <;> rfl
  refine ⟨ρ*a,?_,?_⟩
  · rw [mul_assoc ρ a, ha, ← mul_assoc, mul_inv_rev, ← mul_assoc,
      mul_assoc (ρ * baseInv m), mul_inv_cancel, mul_one]
  · intro i
    have hne : b (ρ (i,0)) ≠ b (ρ (i,1)) := by simp
    by_cases h : b (ρ (i,1)) < b (ρ (i,0))
    · simp [a,pairAction,f,h]
    · simpa [a,pairAction,f,h] using lt_of_le_of_ne (le_of_not_gt h) hne


lemma matImage (hg : Loop g) (ho : univ.map o = Act g S)
    (hr : Reg g S (n-1)) (hl : Label g S o l)
    (π : Equiv.Perm (Fin m × Fin 2))
    (hs : ∀ i, b (π (i,0)) < b (π (i,1))) :
    (pairs (π.trans b)).image l = matSet g S o b (π * baseInv m * π⁻¹) := by
  have ht : ∀ i, (π.trans b) (i,0) < (π.trans b) (i,1) := hs
  apply Finset.eq_of_subset_of_card_le
  · intro e he
    obtain ⟨q,hq,rfl⟩ := mem_image.mp he
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    obtain ⟨he,he'⟩ := hl _ _ (hs i)
    refine mem_filter.mpr ⟨he,π (i,0),?_⟩
    have hι : (π * baseInv m * π⁻¹) (π (i,0)) = π (i,1) := by simp [baseInv]
    rw [hι]
    exact he'
  · have he := pm_card hg ho (matPM hg ho hr b (conjugateInv π))
    rw [card_image_of_injOn (hl.inj.mono (subUpper _ ht)), pairs,
      card_image_of_injective _ (pairInj _), card_univ,Fintype.card_fin]
    have hb : m * 2 = n := by simpa using Fintype.card_congr b
    omega

lemma matCoords (hg : Loop g) (ho : univ.map o = Act g S)
    (hr : Reg g S (n-1)) (hl : Label g S o l)
    (π : Equiv.Perm (Fin m × Fin 2))
    (hs : ∀ i, b (π (i,0)) < b (π (i,1))) {e : E}
    (he : e ∈ matSet g S o b (π * baseInv m * π⁻¹)) :
    ∃ i, g e = s(o (b (π (i,0))),o (b (π (i,1)))) := by
  rw [← matImage hg ho hr hl π hs] at he
  obtain ⟨q,hq,rfl⟩ := mem_image.mp he
  obtain ⟨i,_,rfl⟩ := mem_image.mp hq
  exact ⟨i,(hl _ _ (hs i)).2⟩

lemma adjacentSign (hb : AdjPairs b)
    (hM : ∀ e ∈ M, ∃ i, g e = s(o (b (i,0)),o (b (i,1)))) :
    MS g o M = 1 := by
  have h : ((M.powersetCard 2).filter (Cross g o)) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro P hp
    obtain ⟨hP,i,j,k,a,hij,hjk,_,e,he,_,_,heq,_⟩ := mem_filter.mp hp
    obtain ⟨u,hu⟩ := hM e ((mem_powersetCard.mp hP).1 he)
    obtain ⟨hi,hk⟩ := ordPairEq (hij.trans hjk) (hb.lt u) (heq.symm.trans hu)
    have hx := hb u 0
    have hy := hb u 1
    simp only [Fin.val_zero,Fin.val_one] at hx hy
    omega
  rw [MS,h,card_empty,pow_zero]


lemma matSign (hg : Loop g) (ho : univ.map o = Act g S)
    (hr : Reg g S (n-1)) (hl : Label g S o l) (hb : AdjPairs b)
    (π : Equiv.Perm (Fin m × Fin 2))
    (hs : ∀ i, b (π (i,0)) < b (π (i,1))) :
    MS g o (matSet g S o b (π * baseInv m * π⁻¹)) = (Equiv.Perm.sign π : ℤ) := by
  let T := matSet g S o b (π * baseInv m * π⁻¹)
  let P := b.permCongr π
  have hx (x : Fin m × Fin 2) : P (b x) = b (π x) := by simp [P]
  have hy (x : Fin m × Fin 2) : P⁻¹ (b (π x)) = b x := by rw [← hx]; simp
  have hn : T.filter (Inv g o P⁻¹) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro e he
    obtain ⟨he',i,j,h,h',hu⟩ := mem_filter.mp he
    obtain ⟨u,hg'⟩ := matCoords hg ho hr hl π hs he'
    obtain ⟨ha,hb'⟩ := ordPairEq h (hs u) (hu.symm.trans hg')
    rw [ha,hb',hy,hy] at h'
    exact (hb.lt u).not_gt h'
  have ha : MS g (P.toEmbedding.trans o) T = 1 := by
    apply adjacentSign hb
    intro e he
    obtain ⟨i,hi⟩ := matCoords hg ho hr hl π hs he
    exact ⟨i, by simpa [hx] using hi⟩
  have hm := ms_move hg ho P⁻¹ (show PM g S T from matPM hg ho hr b (conjugateInv π))
  rw [inv_inv, ha, Equiv.Perm.sign_inv, σ, hn, card_empty, pow_zero, mul_one,
      show Equiv.Perm.sign P = Equiv.Perm.sign π from Equiv.Perm.sign_permCongr b π] at hm
  have he := square_ms g o T
  change MS g o T = _
  calc
    _ = 1 * MS g o T := (one_mul _).symm
    _ = _ := by rw [hm, mul_assoc, he, mul_one]


variable [Fintype E]
def vx (R : Type) [CommRing R] (l : Fin n × Fin n → E) :=
  skew (fun q => X (l q) : Fin n × Fin n → MvPolynomial E R)

omit [Fintype E] in
set_option maxHeartbeats 800000 in
lemma matMono (hg : Loop g) (ho : univ.map o = Act g S)
    (hr : Reg g S (n-1)) (hl : Label g S o l) (hb : AdjPairs b)
    (hi : ι ∈ fpfInvolutions (Fin m × Fin 2)) :
    let A := (vx ℚ l).submatrix b b
    pfTerm A ι = monomial (tag (matSet g S o b ι)) (MS g o (matSet g S o b ι) :
      ℚ) := by
  intro A
  have hsk : ∀ i j, A j i = -A i j := fun i j => skewSwap (fun q => X (l q) : Fin n × Fin n → MvPolynomial E ℚ) (b i) (b j)
  obtain ⟨π,rfl,hs⟩ := orderedConj b hi
  have ht : ∀ i, (π.trans b) (i,0) < (π.trans b) (i,1) := hs
  have he (i : Fin m) :
      A (π (i,0)) (π (i,1)) = X (l (twinPair (π.trans b) i)) :=
    skewGt (fun q => X (l q) : Fin n × Fin n → MvPolynomial E ℚ) (hs i)
  rw [zz0h hsk hi (π:=π) rfl, matSign hg ho hr hl hb π hs, monomial_eq, map_intCast,
    Finsupp.prod, tagSupp]
  simp_rw [he]
  congr 1
  have hu : ∀ e ∈ matSet g S o b (π * baseInv m * π⁻¹),
      (X e : MvPolynomial E ℚ)^tag (matSet g S o b (π * baseInv m * π⁻¹)) e = X e := by
    intro e h
    simp [h]
  rw [prod_congr rfl hu, ← matImage hg ho hr hl π hs,
    prod_image (hl.inj.mono (subUpper _ ht)), pairs,prod_image (pairInj _).injOn]

set_option maxHeartbeats 800000 in
theorem pfSquareRat (hg : Loop g) (ho : univ.map o = Act g S)
    (hr : Reg g S (n-1)) (hl : Label g S o l) (hb : AdjPairs b) :
    pf ℚ g S o ^ 2 = (vx ℚ l).det := by
  let A := (vx ℚ l).submatrix b b
  have hsk : ∀ i j, A j i = -A i j := fun i j => skewSwap (fun q => X (l q) : Fin n × Fin n → MvPolynomial E ℚ) (b i) (b j)
  have hz : ∀ i, A i i = 0 := fun i => skewDiag (fun q => X (l q) : Fin n × Fin n → MvPolynomial E ℚ) (b i)
  have he : pfaffian A = pf ℚ g S o := by
    rw [zz0w hsk, pf]
    refine sum_bij (fun ι _ => matSet g S o b ι) ?_ ?_ ?_ ?_
    · exact fun ι hi => mem_filter.mpr ⟨mem_univ _,matPM hg ho hr b hi⟩
    · exact fun _ hi _ hj he => matInj hg ho hr b hi hj he
    · intro M hm
      obtain ⟨ι,hi,he⟩ := matOnto hg ho hr b (mem_filter.mp hm).2
      exact ⟨ι,hi,he⟩
    · exact fun _ hi => matMono hg ho hr hl hb hi
  rw [← he, zz20 hz hsk]
  exact Matrix.det_submatrix_equiv_self b (vx ℚ l)


omit [Fintype E] in
lemma mapVx {R T : Type} [CommRing R] [CommRing T] (f : R →+* T) :
    MvPolynomial.map f (vx R l).det = (vx T l).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j : 1
  by_cases h : i < j <;> by_cases h' : j < i <;> simp [vx,skew,h,h']

lemma pfSquare (hg : Loop g) (ho : univ.map o = Act g S)
    (hr : Reg g S (n-1)) (hl : Label g S o l) (hb : AdjPairs b) :
    pf (ZMod p) g S o ^ 2 = (vx (ZMod p) l).det := by
  have hz : pf ℤ g S o ^ 2 = (vx ℤ l).det := by
    apply MvPolynomial.map_injective (Int.castRingHom ℚ) (by exact Int.cast_injective)
    rw [map_pow, pf_map, mapVx]
    exact pfSquareRat hg ho hr hl hb
  have hh := congrArg (MvPolynomial.map (Int.castRingHom (ZMod p))) hz
  rw [map_pow, pf_map, mapVx] at hh
  exact hh

omit [Fintype E] in
lemma canonicalPM (hg : Loop g) (ho : univ.map o = Act g S)
    (hr : Reg g S (n-1)) (hl : Label g S o l) (hb : AdjPairs b) :
    PM g S ((pairs b).image l) ∧ MS g o ((pairs b).image l) = 1 := by
  let π : Equiv.Perm (Fin m × Fin 2) := 1
  have hs : ∀ i, b (π (i,0)) < b (π (i,1)) := hb.lt
  have he : (pairs b).image l = matSet g S o b (π * baseInv m * π⁻¹) :=
    matImage hg ho hr hl π hs
  rw [he]
  refine ⟨matPM hg ho hr b (conjugateInv π),?_⟩
  rw [matSign hg ho hr hl hb π hs]
  simp [π]


lemma completePF {o : Fin (p-1) ↪ V} (hp : Odd p)
    (hg : Loop g) (ho : univ.map o = Act g S) (hr : Reg g S (p-2)) :
    (PF g o S (p-2) : ZMod p) = (legendreSym p (-2) : ZMod p) := by
  have hp3 : 3 ≤ p := by
    obtain ⟨j,hj⟩ := hp
    have := (Fact.out : p.Prime).two_le
    omega
  have hn : Even (p-1) := by
    obtain ⟨j,hj⟩ := hp
    exact ⟨j, by omega⟩
  have hreg : Reg g S (p-1-1) := hr
  obtain ⟨m,b,hb⟩ := chooseAdj hn
  obtain ⟨l,hl⟩ := labelExists hg ho hreg (by omega)
  let M := (pairs b).image l
  have hm : PM g S M ∧ MS g o M = 1 := canonicalPM hg ho hreg hl hb
  have hne : (Act g S).Nonempty := ⟨_, active ho ⟨0,by omega⟩⟩
  have hs : (target p S M).support ⊆ (upper (Fin (p-1))).image l := by
    rw [hl.image hg ho hr]
    intro e he
    by_contra he'
    have hm' : e ∉ M := fun h => he' (hm.1.1 h)
    exact Finsupp.mem_support_iff.mp he (by simp [target, he',hm'])
  have hk (q : Fin (p-1) × Fin (p-1)) (hq : q ∈ upper (Fin (p-1))) :
      target p S M (l q) = need p b q := by
    have hm' : l q ∈ M ↔ q ∈ pairs b := by
      refine ⟨?_,mem_image_of_mem _⟩
      intro hh
      obtain ⟨u,hu,h⟩ := mem_image.mp hh
      rwa [← hl.inj (subUpper b hb.lt hu) hq h]
    have hq' : l q ∈ S := (hl _ _ ((memUpper _).mp hq)).1
    simp only [target, need, Finsupp.add_apply, Finsupp.smul_apply, tagAt, hq', hm',
      ↓reduceIte,smul_eq_mul]
    split <;> simp [add_comm]
  rw [← pfSelect hg ho hr hne hm.1 hm.2, pow_mul, pfSquare hg ho hreg hl hb]
  exact skewAnswer l hl.inj _ hs b hb rfl hp hk

end
end Glynn19
