import Mathlib.Data.Nat.Dist
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators

private theorem edgeFiber (F : Finset ℕ) (p k : ℕ) :
    (F.filter (fun q => Nat.dist p q = k)).card ≤ 2 := by
  have hs : F.filter (fun q => Nat.dist p q = k) ⊆ {p+k,p-k} := by
    intro q hq
    have he := (mem_filter.mp hq).2
    simp only [mem_insert, mem_singleton]
    unfold Nat.dist at he
    omega
  exact (card_le_card hs).trans (card_insert_le _ _ |>.trans (by simp))

private theorem cappedFibers {L K : Finset ℕ} {a : ℕ → ℕ}
    (ha : ∀ x ∈ L, a x ∈ K)
    (hf : ∀ k, (L.filter (fun x => a x = k)).card ≤ 2) :
    L.card ≤ 2*K.card := calc
  L.card = ∑ y ∈ K, (L.filter (fun x => a x = y)).card := card_eq_sum_card_fiberwise ha
  _ ≤ ∑ _ ∈ K, (2:ℕ) := sum_le_sum fun y _ => hf y
  _ = 2*K.card := (sum_const_nat fun _ _ => rfl).trans (Nat.mul_comm _ _)

private theorem crossAtMostThree {L R : Finset ℕ} {a b : ℕ → ℕ}
    (hL : L.Nonempty) (hb : ∀ k, (R.filter (fun y => b y = k)).card ≤ 2)
    (hx : ∀ x ∈ L, ∀ y ∈ R, x = y ∨ a x = b y) :
    R.card ≤ 3 := by
  obtain ⟨x,hxx⟩ := hL
  have hs : R ⊆ insert x (R.filter fun y => b y = a x) := by
    intro y hy
    exact mem_insert.mpr ((hx x hxx y hy).imp Eq.symm (fun h => mem_filter.mpr ⟨hy,h.symm⟩))
  exact (card_le_card hs).trans ((card_insert_le _ _).trans (by have := hb (a x); omega))

private theorem crossSparse {L R : Finset ℕ} {a b : ℕ → ℕ}
    (hL : 2 < L.card) (ha : ∀ k, (L.filter (fun x => a x = k)).card ≤ 2)
    (hx : ∀ x ∈ L, ∀ y ∈ R, x = y ∨ a x = b y) :
    R.card ≤ 1 := by
  by_contra hn
  obtain ⟨y,hy,z,hz,hyz⟩ := one_lt_card.mp (by omega : 1 < R.card)
  by_cases he : b y = b z
  · have hs : L ⊆ L.filter (fun x => a x = b y) := by
      intro x hxx
      refine mem_filter.mpr ⟨hxx, ?_⟩
      rcases hx x hxx y hy with hxy | hxy
      · rcases hx x hxx z hz with hxz | hxz
        · exact (hyz (hxy.symm.trans hxz)).elim
        · exact hxz.trans he.symm
      · exact hxy
    exact (not_le_of_gt hL) ((card_le_card hs).trans (ha _))
  · have hs : L ⊆ {y,z} := by
      intro x hxx
      simp only [mem_insert,mem_singleton]
      rcases hx x hxx y hy with hxy | hxy
      · exact Or.inl hxy
      · rcases hx x hxx z hz with hxz | hxz
        · exact Or.inr hxz
        · exact (he (hxy.symm.trans hxz)).elim
    exact (not_le_of_gt hL) ((card_le_card hs).trans ((card_insert_le _ _).trans (by simp)))

private theorem crossBound {L R K : Finset ℕ} {a b : ℕ → ℕ}
    (ha : ∀ x ∈ L, a x ∈ K) (hb : ∀ y ∈ R, b y ∈ K)
    (hfa : ∀ k, (L.filter (fun x => a x = k)).card ≤ 2)
    (hfb : ∀ k, (R.filter (fun y => b y = k)).card ≤ 2)
    (hx : ∀ x ∈ L, ∀ y ∈ R, x = y ∨ a x = b y) :
    L.card+R.card ≤ max 4 (2*K.card) := by
  by_cases hf : L.Nonempty
  · by_cases hg : R.Nonempty
    · have hx' (y : ℕ) (hy : y ∈ R) (x : ℕ) (ht : x ∈ L) :=
        (hx x ht y hy).imp Eq.symm Eq.symm
      have h₁ := crossAtMostThree hf hfb hx
      have h₂ := crossAtMostThree hg hfa hx'
      have hsum : L.card + R.card ≤ 4 := by
        by_cases h : L.card ≤ 2
        · by_cases h' : R.card ≤ 2
          · omega
          · have hsmall := crossSparse (by omega : 2 < R.card) hfb hx'
            omega
        · have hsmall := crossSparse (by omega : 2 < L.card) hfa hx
          omega
      exact hsum.trans (le_max_left _ _)
    · rw [not_nonempty_iff_eq_empty.mp hg,card_empty, add_zero]
      exact (cappedFibers ha hfa).trans (le_max_right _ _)
  · rw [not_nonempty_iff_eq_empty.mp hf,card_empty, zero_add]
    exact (cappedFibers hb hfb).trans (le_max_right _ _)


private def Vtx (e : ℕ × ℕ) : Finset ℕ := {e.1,e.2}
private def colour (e : ℕ × ℕ) : ℕ := e.2 - e.1
private def normEdge (x y : ℕ) : ℕ × ℕ := (min x y, max x y)
private def edges (X H : Finset ℕ) : Finset (ℕ × ℕ) :=
  (X.product X).filter (fun p => p.1 < p.2 ∧ colour p ∈ H)
private def Good (S : Finset (ℕ × ℕ)) : Prop :=
  ∀ e ∈ S, ∀ f ∈ S, e ≠ f → colour e ≠ colour f ∧ Disjoint (Vtx e) (Vtx f)
private def used (S : Finset (ℕ × ℕ)) : Finset ℕ := S.biUnion Vtx
private def missing (H : Finset ℕ) (S : Finset (ℕ × ℕ)) : Finset ℕ := H \ S.image colour
private def nbrs (F K : Finset ℕ) (p : ℕ) : Finset ℕ :=
  F.filter (fun q => Nat.dist p q ∈ K)

private theorem normVtx (x y : ℕ) : Vtx (normEdge x y) = {x,y} := by
  rcases le_total x y with h | h
  · simp [Vtx,normEdge,min_eq_left h,max_eq_right h]
  · ext z; simp [Vtx,normEdge,min_eq_right h,max_eq_left h,or_comm]

private theorem normColour (x y : ℕ) : colour (normEdge x y) = Nat.dist x y :=
  Nat.dist_eq_max_sub_min.symm

private theorem norm_mem {X H : Finset ℕ} {x y : ℕ} (hx : x ∈ X) (hy : y ∈ X)
    (hne : x ≠ y) (hcol : Nat.dist x y ∈ H) : normEdge x y ∈ edges X H := by
  refine mem_filter.mpr ⟨?_, min_lt_max.mpr hne, by simpa only [normColour]⟩
  rcases le_total x y with h | h
  · simp [normEdge,min_eq_left h,max_eq_right h,hx,hy]
  · simp [normEdge,min_eq_right h,max_eq_left h,hx,hy]

private theorem goodSubset {S T : Finset (ℕ × ℕ)} (hst : S ⊆ T) (ht : Good T) : Good S :=
  fun e he f hf hn => ht e (hst he) f (hst hf) hn

private theorem goodInsert {S : Finset (ℕ × ℕ)} {e : ℕ × ℕ} (hS : Good S)
    (h : ∀ f ∈ S, colour e ≠ colour f ∧ Disjoint (Vtx e) (Vtx f)) : Good (insert e S) := by
  intro x hx y hy hxy
  rcases mem_insert.mp hx with heq | hx'
  · rcases mem_insert.mp hy with heq' | hy'
    · exact (hxy (heq.trans heq'.symm)).elim
    · subst x
      exact h y hy'
  · rcases mem_insert.mp hy with heq | hy'
    · subst y
      exact ⟨(h x hx').1.symm, (h x hx').2.symm⟩
    · exact hS x hx' y hy' hxy

private theorem maxMatching (X H : Finset ℕ) :
    ∃ S ⊆ edges X H, Good S ∧
      ∀ W ⊆ edges X H, Good W → W.card ≤ S.card := by
  classical
  let F := (edges X H).powerset.filter Good
  have hF : F.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [Good]⟩⟩
  obtain ⟨S,hS,hmax⟩ := exists_max_image F Finset.card hF
  exact ⟨S,mem_powerset.mp (mem_filter.mp hS).1,(mem_filter.mp hS).2,
    fun W hW hg => hmax W (mem_filter.mpr ⟨mem_powerset.mpr hW,hg⟩)⟩

private theorem unused_diff {H : Finset ℕ} {S : Finset (ℕ × ℕ)} {e f : ℕ × ℕ}
    (he : colour e ∈ missing H S) (hf : f ∈ S) : colour e ≠ colour f := by
  intro heq
  have hn := (mem_sdiff.mp he).2
  exact hn (mem_image.mpr ⟨f,hf,heq.symm⟩)

private theorem in_used {S : Finset (ℕ × ℕ)} {f : ℕ × ℕ} {x : ℕ}
    (hf : f ∈ S) (hx : x ∈ Vtx f) : x ∈ used S := mem_biUnion.mpr ⟨f,hf,hx⟩

private theorem used_disjoint {S : Finset (ℕ × ℕ)} {e : ℕ × ℕ} (h : Disjoint (Vtx e) (used S)) :
    ∀ f ∈ S, Disjoint (Vtx e) (Vtx f) := fun _f hf => h.mono_right (fun _ hx => in_used hf hx)

private theorem noFreeEdge {X H : Finset ℕ} {S : Finset (ℕ × ℕ)} (hS : Good S)
    (hsub : S ⊆ edges X H) (hmax : ∀ W ⊆ edges X H, Good W → W.card ≤ S.card)
    {e : ℕ × ℕ} (he : e ∈ edges X H) (hcol : colour e ∈ missing H S) :
    e.1 ∈ used S ∨ e.2 ∈ used S := by
  by_contra h
  have hd : Disjoint (Vtx e) (used S) := by
    rw [disjoint_left]
    intro x hx hx'
    rcases mem_insert.mp hx with rfl | hx
    · exact h (Or.inl hx')
    · have ex := mem_singleton.mp hx
      subst x
      exact h (Or.inr hx')
  have hg := goodInsert hS (fun f hf => ⟨unused_diff hcol hf,used_disjoint hd f hf⟩)
  have hC := hmax (insert e S) (insert_subset he hsub) hg
  have heS : e ∉ S := fun ht => unused_diff hcol ht rfl
  rw [card_insert_of_notMem heS] at hC
  omega


private theorem exchangeDisjoint {S : Finset (ℕ × ℕ)} (hS : Good S)
    {e f : ℕ × ℕ} (he : e ∈ S) (hf : f ∈ S.erase e) {p x : ℕ}
    (hp : p ∈ Vtx e) (hx : x ∉ used S) :
    Disjoint (Vtx (normEdge p x)) (Vtx f) := by
  rw [normVtx, disjoint_left]
  intro z hz hz'
  rcases mem_insert.mp hz with rfl | hz
  · exact disjoint_left.mp (hS e he f (mem_of_mem_erase hf) (ne_of_mem_erase hf).symm).2 hp hz'
  · have heq := mem_singleton.mp hz
    subst z
    exact hx (in_used (mem_of_mem_erase hf) hz')

private theorem exchangeCross {X H : Finset ℕ} {S : Finset (ℕ × ℕ)} (hS : Good S)
    (hsub : S ⊆ edges X H) (hmax : ∀ W ⊆ edges X H, Good W → W.card ≤ S.card)
    {e : ℕ × ℕ} (he : e ∈ S) :
    ∀ x ∈ nbrs (X \ used S) (missing H S) e.1,
    ∀ y ∈ nbrs (X \ used S) (missing H S) e.2,
      x = y ∨ Nat.dist e.1 x = Nat.dist e.2 y := by
  intro x hx y hy
  by_contra hn
  have hxy : x ≠ y := fun h => hn (Or.inl h)
  have hcol : Nat.dist e.1 x ≠ Nat.dist e.2 y := fun h => hn (Or.inr h)
  have ex : e.1 ∈ X ∧ e.2 ∈ X := mem_product.mp (mem_filter.mp (hsub he)).1
  have hlt : e.1 < e.2 := (mem_filter.mp (hsub he)).2.1
  have hx' := mem_sdiff.mp (mem_filter.mp hx).1
  have hy' := mem_sdiff.mp (mem_filter.mp hy).1
  have hxK := (mem_filter.mp hx).2
  have hyK := (mem_filter.mp hy).2
  have hvl : e.1 ∈ Vtx e := mem_insert_self _ _
  have hvr : e.2 ∈ Vtx e := mem_insert_of_mem (mem_singleton_self _)
  have hlU := in_used he hvl
  have hrU := in_used he hvr
  let l := normEdge e.1 x
  let r := normEdge e.2 y
  have hl : l ∈ edges X H := norm_mem ex.1 hx'.1 (fun h => hx'.2 (h ▸ hlU)) (mem_sdiff.mp hxK).1
  have hr : r ∈ edges X H := norm_mem ex.2 hy'.1 (fun h => hy'.2 (h ▸ hrU)) (mem_sdiff.mp hyK).1
  have hlK : colour l ∈ missing H S := by simpa only [l,normColour] using hxK
  have hrK : colour r ∈ missing H S := by simpa only [r,normColour] using hyK
  have hneq : colour l ≠ colour r := by simpa only [l,r,normColour] using hcol
  have hdisj : Disjoint (Vtx l) (Vtx r) := by
    simp only [l,r,normVtx,disjoint_left]
    intro z hz hz'
    simp only [mem_insert,mem_singleton] at hz hz'
    rcases hz with h | h <;> rcases hz' with hh | hh
    · exact hlt.ne (h.symm.trans hh)
    · exact hy'.2 ((h.symm.trans hh) ▸ hlU)
    · exact hx'.2 ((hh.symm.trans h) ▸ hrU)
    · exact hxy (h.symm.trans hh)
  let W := S.erase e
  have hW : Good W := goodSubset (erase_subset _ _) hS
  have hrGood : Good (insert r W) := goodInsert hW fun f hf =>
    ⟨unused_diff hrK (mem_of_mem_erase hf),exchangeDisjoint hS he hf hvr hy'.2⟩
  have hlGood : Good (insert l (insert r W)) := goodInsert hrGood fun f hf => by
    rcases mem_insert.mp hf with rfl | hf
    · exact ⟨hneq,hdisj⟩
    · exact ⟨unused_diff hlK (mem_of_mem_erase hf), exchangeDisjoint hS he hf hvl hx'.2⟩
  have hrNot : r ∉ W := fun h => unused_diff hrK (mem_of_mem_erase h) rfl
  have hlNot : l ∉ insert r W := by
    intro h
    rcases mem_insert.mp h with heq | heq
    · exact hneq (congrArg colour heq)
    · exact unused_diff hlK (mem_of_mem_erase heq) rfl
  have hfinal := hmax (insert l (insert r W))
    (insert_subset hl (insert_subset hr ((erase_subset _ _).trans hsub))) hlGood
  rw [card_insert_of_notMem hlNot, card_insert_of_notMem hrNot] at hfinal
  have hw : W.card + 1 = S.card := card_erase_add_one he
  omega


private theorem usedCard {X H : Finset ℕ} {S : Finset (ℕ × ℕ)}
    (hS : Good S) (hsub : S ⊆ edges X H) : (used S).card = 2*S.card := by
  unfold used
  have hd : (S : Set (ℕ × ℕ)).PairwiseDisjoint Vtx :=
    fun e he f hf h => (hS e he f hf h).2
  rw [card_biUnion hd]
  calc
    (∑ e ∈ S, (Vtx e).card) = ∑ _ ∈ S, (2:ℕ) := by
      refine sum_congr rfl fun e he => ?_
      have h := (mem_filter.mp (hsub he)).2.1
      simp [Vtx,h.ne]
    _ = _ := (sum_const_nat fun _ _ => rfl).trans (Nat.mul_comm _ _)

private theorem chooseDouble (n : ℕ) : (2*n).choose 2 = n + 2*n*(n-1) := by
  rw [Nat.choose_two_right, show 2*n*(2*n-1) = (n*(2*n-1))*2 by ring, Nat.mul_div_cancel _ (by omega)]
  cases n with
  | zero => simp
  | succ n =>
    rw [show 2*(n+1)-1 = 2*n+1 by omega, Nat.succ_sub_one]
    ring

private theorem internalCount {X H : Finset ℕ} {S J : Finset (ℕ × ℕ)}
    (hS : Good S) (hsub : S ⊆ edges X H)
    (hJ : ∀ p ∈ J, p.1 ∈ used S ∧ p.2 ∈ used S ∧ p.1 < p.2 ∧ colour p ∈ missing H S) :
    J.card ≤ 2*S.card*(S.card-1) := by
  let U := used S
  let P := (U.product U).filter (fun p => p.1 < p.2)
  have hsP : S ⊆ P := by
    intro e he
    exact mem_filter.mpr ⟨mem_product.mpr ⟨in_used he (mem_insert_self _ _),
      in_used he (mem_insert_of_mem (mem_singleton_self _))⟩, (mem_filter.mp (hsub he)).2.1⟩
  have hJP : J ⊆ P := fun p hp =>
    let hh := hJ p hp
    mem_filter.mpr ⟨mem_product.mpr ⟨hh.1,hh.2.1⟩,hh.2.2.1⟩
  have hd : Disjoint S J := disjoint_left.mpr fun e he hf => unused_diff (hJ e hf).2.2.2 he rfl
  have hcard : (S ∪ J).card ≤ P.card := card_le_card (union_subset hsP hJP)
  rw [card_union_of_disjoint hd] at hcard
  have hp : P.card = S.card + 2*S.card*(S.card-1) := by
    have hPcard : P.card = U.card.choose 2 := card_product_filter_lt
    rw [hPcard]
    change (used S).card.choose 2 = _
    rw [usedCard hS hsub, chooseDouble]
  omega

private def band (F K : Finset ℕ) (e : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  ((nbrs F K e.1).image (normEdge e.1)) ∪ ((nbrs F K e.2).image (normEdge e.2))

private theorem in_band {F K : Finset ℕ} {e : ℕ × ℕ} {v q : ℕ}
    (hv : v ∈ Vtx e) (hq : q ∈ nbrs F K v) : normEdge v q ∈ band F K e := by
  rcases mem_insert.mp hv with rfl | hv
  · exact mem_union_left _ (mem_image.mpr ⟨q,hq,rfl⟩)
  · have he := mem_singleton.mp hv
    subst v
    exact mem_union_right _ (mem_image.mpr ⟨q,hq,rfl⟩)

private theorem bandCard {X H : Finset ℕ} {S : Finset (ℕ × ℕ)}
    (hS : Good S) (hsub : S ⊆ edges X H)
    (hmax : ∀ W ⊆ edges X H, Good W → W.card ≤ S.card)
    {e : ℕ × ℕ} (he : e ∈ S) :
    (band (X \ used S) (missing H S) e).card ≤ max 4 (2*(missing H S).card) := by
  unfold band
  refine (card_union_le _ _).trans ?_
  refine (add_le_add card_image_le card_image_le).trans ?_
  exact crossBound (fun x hx => (mem_filter.mp hx).2) (fun y hy => (mem_filter.mp hy).2)
    (edgeFiber _ _) (edgeFiber _ _) (exchangeCross hS hsub hmax he)

private theorem boundaryCount {X H : Finset ℕ} {S J : Finset (ℕ × ℕ)}
    (hS : Good S) (hsub : S ⊆ edges X H)
    (hmax : ∀ W ⊆ edges X H, Good W → W.card ≤ S.card)
    (hJ : ∀ p ∈ J, p ∈ edges X H ∧ colour p ∈ missing H S ∧
      ¬(p.1 ∈ used S ∧ p.2 ∈ used S)) :
    J.card ≤ S.card * max 4 (2*(missing H S).card) := by
  let F := X \ used S
  let K := missing H S
  have hb : J ⊆ S.biUnion (band F K) := by
    intro p hp
    have hh := hJ p hp
    have hX : p.1 ∈ X ∧ p.2 ∈ X := mem_product.mp (mem_filter.mp hh.1).1
    have hpord : p.1 < p.2 := (mem_filter.mp hh.1).2.1
    have hnorm : normEdge p.1 p.2 = p := by
      simp [normEdge,min_eq_left hpord.le,max_eq_right hpord.le]
    have hnorm' : normEdge p.2 p.1 = p := by
      simp [normEdge,min_eq_right hpord.le,max_eq_left hpord.le]
    have hd1 : Nat.dist p.1 p.2 ∈ K := by
      rw [Nat.dist_eq_sub_of_le hpord.le]
      exact hh.2.1
    have hd2 : Nat.dist p.2 p.1 ∈ K := by rwa [Nat.dist_comm]
    rcases noFreeEdge hS hsub hmax hh.1 hh.2.1 with hp1 | hp2
    · have hp2out : p.2 ∈ F := mem_sdiff.mpr ⟨hX.2,fun h => hh.2.2 ⟨hp1,h⟩⟩
      obtain ⟨e,he,he1⟩ := mem_biUnion.mp hp1
      exact mem_biUnion.mpr ⟨e,he,hnorm ▸ in_band he1 (mem_filter.mpr ⟨hp2out,hd1⟩)⟩
    · have hp1out : p.1 ∈ F := mem_sdiff.mpr ⟨hX.1,fun h => hh.2.2 ⟨h,hp2⟩⟩
      obtain ⟨e,he,he2⟩ := mem_biUnion.mp hp2
      exact mem_biUnion.mpr ⟨e,he,hnorm' ▸ in_band he2 (mem_filter.mpr ⟨hp1out,hd2⟩)⟩
  exact (card_le_card hb).trans
    (card_biUnion_le_card_mul S (band F K) _ fun e he => bandCard hS hsub hmax he)


theorem Conjectures.Goldbach.Hpz59sRainbow : (by
  classical
  exact
    ∀ (X H : Finset ℕ),
      let E := (X.product X).filter (fun p => p.1 < p.2 ∧ p.2 - p.1 ∈ H)
      let h := fun p : ℕ × ℕ => p.2 - p.1
      let V := fun e : ℕ × ℕ => ({e.1,e.2} : Finset ℕ)
      ∃ S : Finset (ℕ × ℕ), S ⊆ E ∧
        (∀ e ∈ S, ∀ f ∈ S, e ≠ f → h e ≠ h f ∧ Disjoint (V e) (V f)) ∧
        let K := H \ S.image h
        (E.filter (fun p => h p ∈ K)).card ≤
          2 * S.card * (S.card - 1) + S.card * max 4 (2 * K.card)) := by
  intro X H
  obtain ⟨S,hsub,hS,hmax⟩ := maxMatching X H
  refine ⟨S,hsub,hS,?_⟩
  let K := missing H S
  let R := (edges X H).filter (fun p => colour p ∈ K)
  let J := R.filter (fun p => p.1 ∈ used S ∧ p.2 ∈ used S)
  let W := R \ J
  change R.card ≤ 2*S.card*(S.card-1) + S.card*max 4 (2*K.card)
  have hJ : ∀ p ∈ J, p.1 ∈ used S ∧ p.2 ∈ used S ∧ p.1 < p.2 ∧ colour p ∈ K := by
    intro p hp
    have h := mem_filter.mp hp
    have hr := mem_filter.mp h.1
    exact ⟨h.2.1,h.2.2,(mem_filter.mp hr.1).2.1,hr.2⟩
  have hW : ∀ p ∈ W, p ∈ edges X H ∧ colour p ∈ K ∧ ¬(p.1 ∈ used S ∧ p.2 ∈ used S) := by
    intro p hp
    have h := mem_sdiff.mp hp
    have hf := mem_filter.mp h.1
    exact ⟨hf.1,hf.2,fun hU => h.2 (mem_filter.mpr ⟨h.1,hU⟩)⟩
  have hi := internalCount hS hsub hJ
  have hw := boundaryCount hS hsub hmax hW
  change W.card ≤ S.card * max 4 (2*K.card) at hw
  have hcard : W.card+J.card = R.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  omega
