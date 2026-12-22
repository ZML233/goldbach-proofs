import Mathlib

namespace CX
open scoped Classical
def D := Finset.range 80
def parts := fun (P : Finset (Finset (Finset ℕ))) (B L : Finset (Finset ℕ)) =>
  P.card = 3 ∧ (∀ A ∈ P, A.card = 20 ∧ (∀ U ∈ A, U ⊆ D ∧ U.card = 4) ∧
    (∀ x ∈ D, ∃! U, U ∈ A ∧ x ∈ U)) ∧
  B = P.biUnion id ∧ B.card = 60 ∧
  (∀ U ∈ B, ∀ V ∈ B, U ≠ V → (U ∩ V).card ≤ 1) ∧
  L.card = 120 ∧ (∀ V ∈ L, V.card = 2 ∧ ∃ U ∈ B, V ⊆ U) ∧
  (∀ U ∈ B, ∀ x ∈ U, ∃! V, V ∈ L ∧ V ⊆ U ∧ x ∈ V)
def test3 := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x ≠ y → x ≠ z → y ≠ z →
    2 ≤ (H.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (x ∈ U ↔ z ∉ U)).card
def test4 := fun (H : Finset (Finset ℕ)) =>
  ∀ W ∈ D.powerset, W.card = 4 → ∀ E ∈ H,
    3 ≤ (W.filter fun x => ∃ U ∈ H.erase E,
      W ∩ U = {x} ∨ W \ U = {x}).card

def Bs : Finset (Finset ℕ) := {{0,1,2,3},{4,5,6,7},{8,9,10,11},{12,13,14,15},{0,4,8,12},{1,5,9,13},{2,6,10,14},{3,7,11,15},{0,5,10,15},{1,4,11,14},{2,7,8,13},{3,6,9,12}}
def Ls : Finset (Finset ℕ) := {{0,1},{2,3},{4,7},{5,6},{8,9},{10,11},{12,15},{13,14},{0,4},{8,12},{1,13},{9,5},{2,6},{10,14},{3,15},{11,7},{0,10},{5,15},{1,11},{4,14},{8,2},{13,7},{9,3},{12,6}}
def H0 := Bs ∪ Ls.erase {0,10}
def liftB (b : ℕ) (U : Finset ℕ) := U.image (fun x => 16*b+x)
def covers (H : Finset (Finset ℕ)) := ∀ b < 5, ∀ U ∈ H0, liftB b U ∈ H
end CX

namespace CX
open Finset

def rowSets : Finset (Finset ℕ) :=
  {{0,1,2,3},{4,5,6,7},{8,9,10,11},{12,13,14,15}}
def colSets : Finset (Finset ℕ) :=
  {{0,4,8,12},{1,5,9,13},{2,6,10,14},{3,7,11,15}}
def xorSets : Finset (Finset ℕ) :=
  {{0,5,10,15},{1,4,11,14},{2,7,8,13},{3,6,9,12}}

def expandRows (s : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  (range 5).biUnion fun i => s.image (liftB i)
def p0 : Finset (Finset (Finset ℕ)) := {expandRows rowSets, expandRows colSets, expandRows xorSets}
def b0 := p0.biUnion id
def l0 := expandRows Ls
def k0 := expandRows (Ls.erase {0,10})

private lemma chk1 : p0.card = 3 ∧
    (∀ a ∈ p0, a.card = 20 ∧ (∀ u ∈ a, u ⊆ D ∧ u.card = 4) ∧
      ∀ x ∈ D, (a.filter fun u => x ∈ u).card = 1) := by decide +kernel
private lemma chk2 : b0.card = 60 ∧
    (∀ u ∈ b0, ∀ v ∈ b0, u ≠ v → (u ∩ v).card ≤ 1) := by decide +kernel
private lemma chk3 : l0.card = 120 ∧
    (∀ v ∈ l0, v.card = 2 ∧ ∃ u ∈ b0, v ⊆ u) := by decide +kernel
private lemma chk4 :
    (∀ u ∈ b0, ∀ x ∈ u, (l0.filter fun v => v ⊆ u ∧ x ∈ v).card = 1) := by decide +kernel

private lemma ksize : k0.card = 115 := by decide +kernel
private lemma expandMono {s t : Finset (Finset ℕ)} (hst : s ⊆ t) :
    expandRows s ⊆ expandRows t := by
  unfold expandRows
  intro v hv
  obtain ⟨i,hi,hu⟩ := mem_biUnion.mp hv
  exact mem_biUnion.mpr ⟨i,hi,image_mono (liftB i) hst hu⟩

private lemma kl : k0 ⊆ l0 :=
  expandMono (erase_subset {0,10} Ls)

private lemma coverage : covers (b0 ∪ k0) := by
  intro i hi u hu
  have hh (s : Finset (Finset ℕ)) (hs : u ∈ s) : liftB i u ∈ expandRows s :=
    mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_image.mpr ⟨u,hs,rfl⟩⟩
  rcases mem_union.mp hu with hB|hL
  · apply mem_union_left
    apply mem_biUnion.mpr
    have hs : ∀ v ∈ Bs, v ∈ rowSets ∨ v ∈ colSets ∨ v ∈ xorSets := by decide +kernel
    rcases hs u hB with h|h|h
    · exact ⟨expandRows rowSets,by simp [p0],hh rowSets h⟩
    · exact ⟨expandRows colSets,by simp [p0],hh colSets h⟩
    · exact ⟨expandRows xorSets,by simp [p0],hh xorSets h⟩
  · exact mem_union_right _ (hh _ hL)

private lemma fromOne {s : Finset (Finset ℕ)} {p : Finset ℕ → Prop}
    [DecidablePred p] (h : (s.filter p).card = 1) : ∃! u, u ∈ s ∧ p u := by
  obtain ⟨u,hu⟩ := card_eq_one.mp h
  exact ⟨u, mem_filter.mp (hu.symm ▸ mem_singleton_self u),
    fun v hv => mem_singleton.mp (hu ▸ mem_filter.mpr hv)⟩


theorem build : ∃ P B L, parts P B L ∧ ∃ K : Finset (Finset ℕ), K ⊆ L ∧ K.card = 115 ∧ covers (B ∪ K) := by
  refine ⟨p0,b0,l0,⟨chk1.1,?_,rfl,chk2.1,chk2.2,chk3.1,chk3.2,?_⟩,k0,kl,ksize,coverage⟩
  · intro a ha
    obtain ⟨h1,h2,h3⟩ := chk1.2 a ha
    exact ⟨h1,h2,fun x hx => fromOne (h3 x hx)⟩
  · exact fun u hu x hx => fromOne (chk4 u hu x hx)

end CX

namespace CX
open Finset

private lemma tall :
    ∀ x ∈ range 16, ∀ y ∈ range 17, ∀ z ∈ range 17, x ≠ y → x ≠ z →
      2 ≤ (H0.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (x ∈ U ↔ z ∉ U)).card := by
  decide +kernel

private lemma tiny : ∀ U ∈ H0, U ⊆ range 16 := by decide +kernel

private def projB (b y : ℕ) := if y / 16 = b then y % 16 else 16

private lemma projlt (b y : ℕ) : projB b y ∈ range 17 := by
  rw [mem_range]
  unfold projB
  split <;> omega

private lemma projne (x y : ℕ) (h : x ≠ y) : x % 16 ≠ projB (x / 16) y := by
  unfold projB
  split <;> omega

private lemma liftmem {U : Finset ℕ} (hu : U ∈ H0) (b a : ℕ) :
    a ∈ liftB b U ↔ projB b a ∈ U := by
  unfold liftB projB
  rw [mem_image]
  constructor
  · rintro ⟨i,hi,rfl⟩
    have := mem_range.mp (tiny U hu hi)
    rwa [if_pos (by omega), show (16*b+i) % 16 = i by omega]
  · intro h
    split at h
    · exact ⟨a % 16,h,by omega⟩
    · have := mem_range.mp (tiny U hu h)
      omega

private lemma liftinj (b : ℕ) : Function.Injective (liftB b) := by
  intro u v he
  ext i
  have hi (s : Finset ℕ) : 16*b+i ∈ liftB b s ↔ i ∈ s := by
    unfold liftB
    simp
  rw [← hi, ← hi v, he]

lemma three {H : Finset (Finset ℕ)} (h : covers H) : test3 D H := by
  intro x hx y hy z hz hxy hxz _
  have hx' : x < 80 := mem_range.mp hx
  let b := x / 16
  have hb : b < 5 := by unfold b; omega
  have ht := tall (x % 16) (mem_range.mpr (by omega)) _ (projlt b y) _ (projlt b z)
    (projne x y hxy) (projne x z hxz)
  refine ht.trans ?_
  rw [← card_image_of_injective _ (liftinj b)]
  apply card_le_card
  intro U hU
  obtain ⟨V, hv, rfl⟩ := mem_image.mp hU
  obtain ⟨hV,h1,h2⟩ := mem_filter.mp hv
  refine mem_filter.mpr ⟨h b hb V hV, ?_⟩
  simp only [liftmem hV]
  rw [show projB b x = x % 16 by simp [projB,b]]
  exact ⟨h1,h2⟩
end CX

namespace CX
open Finset

private lemma mxCells : (∀ x ∈ range 16, 3 ≤ (Bs.filter fun u => x ∈ u).card) ∧
    (∀ u ∈ Bs, u ⊆ range 16) ∧
    (∀ u ∈ Bs, ∀ v ∈ Bs, u ≠ v → (u ∩ v).card ≤ 1) := by
  decide +kernel

private lemma mxExpose {H : Finset (Finset ℕ)} (h : covers H)
    (W : Finset ℕ) (hW : W ⊆ D) (hc : W.card = 4)
    (hmix : ¬ ∃ i < 5, ∀ x ∈ W, x / 16 = i) (x : ℕ) (hx : x ∈ W) :
    ∃ U ∈ H, W ∩ U = {x} := by
  have h80 : x < 80 := mem_range.mp (hW hx)
  let b := x / 16
  have hb : b < 5 := by dsimp [b]; omega
  have hex : ∃ t ∈ W, t / 16 ≠ b := by
    by_contra! hall
    exact hmix ⟨b,hb,hall⟩
  obtain ⟨t,ht,htb⟩ := hex
  have htx : t ≠ x := fun e => htb (by rw [e])
  have hte : t ∈ W.erase x := mem_erase.mpr ⟨htx,ht⟩
  have h2 : ((W.erase x).erase t).card = 2 := by
    rw [card_erase_of_mem hte,card_erase_of_mem hx,hc]
  obtain ⟨y,z,_,hyz⟩ := card_eq_two.mp h2
  let R := Bs.filter fun u => x % 16 ∈ u
  let bad := fun j => R.filter fun u => j ∈ liftB b u
  have hR : 3 ≤ R.card := mxCells.1 _ (mem_range.mpr (Nat.mod_lt _ (by decide)))
  have hsmall (j : ℕ) (hj : j ≠ x) : (bad j).card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    obtain ⟨hu,hju⟩ := mem_filter.mp hu
    obtain ⟨hv,hjv⟩ := mem_filter.mp hv
    obtain ⟨hu,hxu⟩ := mem_filter.mp hu
    obtain ⟨hv,hxv⟩ := mem_filter.mp hv
    obtain ⟨a,ha,he⟩ := mem_image.mp hju
    obtain ⟨c,hc',he'⟩ := mem_image.mp hjv
    have heac : a = c := by omega
    subst c
    by_contra hne
    have hsub := mxCells.2.2 u hu v hv hne
    have heq : a = x % 16 := card_le_one.mp hsub _ (mem_inter.mpr ⟨ha,hc'⟩)
      _ (mem_inter.mpr ⟨hxu,hxv⟩)
    apply hj
    dsimp only [b] at he
    omega
  have hy : y ∈ (W.erase x).erase t := by rw [hyz]; simp
  have hz : z ∈ (W.erase x).erase t := by rw [hyz]; simp
  have hu : (bad y ∪ bad z).card < R.card := by
    have hy' := hsmall y (ne_of_mem_erase (mem_of_mem_erase hy))
    have hz' := hsmall z (ne_of_mem_erase (mem_of_mem_erase hz))
    have hi := card_union_le (bad y) (bad z)
    omega
  obtain ⟨u,hur,huo⟩ := exists_mem_notMem_of_card_lt_card hu
  obtain ⟨hub,hxu⟩ := mem_filter.mp hur
  refine ⟨liftB b u,h b hb u (mem_union_left _ hub),?_⟩
  ext j
  rw [mem_singleton,mem_inter]
  constructor
  · rintro ⟨hj,hju⟩
    by_contra hjx
    have hjt : j ≠ t := by
      obtain ⟨a,ha,he⟩ := mem_image.mp hju
      have ha' := mem_range.mp (mxCells.2.1 u hub ha)
      intro ej
      apply htb
      omega
    have hm : j ∈ (W.erase x).erase t := mem_erase.mpr ⟨hjt,mem_erase.mpr ⟨hjx,hj⟩⟩
    rw [hyz,mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl
    · exact huo (mem_union_left _ (mem_filter.mpr ⟨hur,hju⟩))
    · exact huo (mem_union_right _ (mem_filter.mpr ⟨hur,hju⟩))
  · intro e
    subst j
    exact ⟨hx,mem_image.mpr ⟨_,hxu,Nat.div_add_mod x 16⟩⟩

lemma mixed {H : Finset (Finset ℕ)} (h : covers H) (W : Finset ℕ) (hW : W ⊆ D)
    (hc : W.card = 4) (E : Finset ℕ) (hmix : ¬ ∃ i < 5, ∀ x ∈ W, x / 16 = i) :
    3 ≤ (W.filter fun x => ∃ U ∈ H.erase E, W ∩ U = {x} ∨ W \ U = {x}).card := by
  classical
  let good := fun x => ∃ U ∈ H.erase E, W ∩ U = {x} ∨ W \ U = {x}
  change 3 ≤ (W.filter good).card
  have doneOrE (x : ℕ) (hx : x ∈ W) : good x ∨ W ∩ E = {x} := by
    obtain ⟨u,hu,he⟩ := mxExpose h W hW hc hmix x hx
    by_cases hne : u = E
    · exact Or.inr (hne ▸ he)
    · exact Or.inl ⟨u,mem_erase.mpr ⟨hne,hu⟩,Or.inl he⟩
  by_cases hall : ∀ x ∈ W, good x
  · rw [filter_true_of_mem hall,hc]
    decide
  push Not at hall
  obtain ⟨x,hx,hbad⟩ := hall
  have he := (doneOrE x hx).resolve_left hbad
  have hsub : W.erase x ⊆ W.filter good := by
    intro y hy
    obtain ⟨hyx,hy⟩ := mem_erase.mp hy
    exact mem_filter.mpr ⟨hy,(doneOrE y hy).resolve_right
      (fun ey => hyx (singleton_inj.mp (ey.symm.trans he)))⟩
  have hcard := card_le_card hsub
  rw [card_erase_of_mem hx,hc] at hcard
  exact hcard

end CX

namespace CX
open Finset

private def forced (x : ℕ) := insert x ((range 16).filter fun y => ({x,y} : Finset ℕ) ∈ H0)
private def expo (S : Finset ℕ) (x : ℕ) :=
  H0.filter fun U => S ∩ U = {x} ∨ S \ U = {x}

private abbrev GoodFour (x : ℕ) (S : Finset ℕ) :=
  S.card = 4 → (expo S x).card = 0 →
  ∀ y ∈ S, x ≠ y → 2 ≤ (expo S y).card

private instance decGoodFour (x : ℕ) (S : Finset ℕ) : Decidable (GoodFour x S) := by
  unfold GoodFour
  infer_instance

private def valid (x : ℕ) : Prop := 3 ≤ (forced x).card ∧
    ((forced x).card = 4 → GoodFour x (forced x)) ∧
    ((forced x).card = 3 → ∀ t ∈ range 16, GoodFour x (insert t (forced x)))
private instance decValid (x : ℕ) : Decidable (valid x) := by
  unfold valid
  infer_instance

private lemma fcert : ∀ x ∈ range 16, valid x := by
  decide +kernel


private lemma unexposed {S : Finset ℕ} (hS : S ⊆ range 16) (h4 : S.card = 4)
    {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y)
    (he : (expo S x).card = 0) : 2 ≤ (expo S y).card := by
  have hf : forced x ⊆ S := by
    intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact hx
    by_contra hn
    have hmem : ({x,z} : Finset ℕ) ∈ expo S x := by
      apply mem_filter.mpr
      refine ⟨(mem_filter.mp hz).2, Or.inl ?_⟩
      ext a
      simp only [mem_inter, mem_insert, mem_singleton]
      grind
    rw [card_eq_zero.mp he] at hmem
    exact notMem_empty _ hmem
  obtain ⟨h3,h4',h3'⟩ := fcert x (hS hx)
  have hle := card_le_card hf
  have hs : GoodFour x S := by
    by_cases h : (forced x).card = 4
    · exact (eq_of_subset_of_card_le hf (by omega)) ▸ h4' h
    have heq : (forced x).card = 3 := by omega
    obtain ⟨t,ht,hnt⟩ := exists_mem_notMem_of_card_lt_card
      (show (forced x).card < S.card by omega)
    have hi : insert t (forced x) = S := eq_of_subset_of_card_le (insert_subset ht hf)
      (by rw [card_insert_of_notMem hnt]; omega)
    exact hi ▸ h3' heq t (hS ht)
  exact hs h4 he y hy hxy

private lemma lonely {S : Finset ℕ} (hS : S ⊆ range 16) (h4 : S.card = 4)
    {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    2 ≤ (expo S x ∪ expo S y).card := by
  by_cases he : (expo S x).card = 0
  · exact (unexposed hS h4 hx hy hxy he).trans (card_le_card subset_union_right)
  by_cases hf : (expo S y).card = 0
  · exact (unexposed hS h4 hy hx hxy.symm hf).trans (card_le_card subset_union_left)
  have hd : Disjoint (expo S x) (expo S y) := by
    apply disjoint_left.mpr
    intro U hU hV
    have hs := card_sdiff (s := U) (t := S)
    rw [inter_comm U S] at hs
    rcases (mem_filter.mp hU).2 with h|h <;>
      rcases (mem_filter.mp hV).2 with h'|h'
    · exact hxy (singleton_inj.mp (h.symm.trans h'))
    · rw [h,h',card_singleton,card_singleton] at hs
      omega
    · rw [h,h',card_singleton,card_singleton] at hs
      omega
    · exact hxy (singleton_inj.mp (h.symm.trans h'))
  rw [card_union_of_disjoint hd]
  omega


lemma four {H : Finset (Finset ℕ)} (h : covers H) (i : ℕ) (hi : i < 5)
    (W : Finset ℕ) (hW : ∀ x ∈ W, x / 16 = i) (hc : W.card = 4) (E : Finset ℕ) :
    3 ≤ (W.filter fun x => ∃ U ∈ H.erase E, W ∩ U = {x} ∨ W \ U = {x}).card := by
  classical
  let f := fun x : ℕ => 16*i+x
  have hf : Function.Injective f := fun _ _ he => Nat.add_left_cancel he
  let S := W.image fun x => x - 16*i
  have hS : S ⊆ range 16 := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    have := hW a ha
    rw [mem_range]
    omega
  have him : S.image f = W := by
    unfold S
    rw [image_image]
    refine (image_congr (g := id) ?_).trans image_id
    intro a ha
    have := hW a ha
    change 16*i+(a-16*i) = a
    omega
  have h4 : S.card = 4 := by rw [← card_image_of_injective S hf, him, hc]
  let T := S.filter fun x => ∃ U ∈ expo S x, liftB i U ≠ E
  have small : (S \ T).card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro x y hx hy
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    obtain ⟨hy,hy'⟩ := mem_sdiff.mp hy
    by_contra hxy
    have kill : ∀ U ∈ expo S x ∪ expo S y, liftB i U = E := by
      intro U hU
      by_contra hne
      rcases mem_union.mp hU with hu|hu
      · exact hx' (mem_filter.mpr ⟨hx,U,hu,hne⟩)
      · exact hy' (mem_filter.mpr ⟨hy,U,hu,hne⟩)
    have hu : (expo S x ∪ expo S y).card ≤ 1 :=
      card_le_one_iff.mpr fun u v => image_injective hf ((kill _ u).trans (kill _ v).symm)
    exact (by decide : ¬2 ≤ 1) ((lonely hS h4 hx hy hxy).trans hu)
  have h3 : 3 ≤ T.card := by
    have := card_sdiff_add_card_eq_card (show T ⊆ S from filter_subset _ _)
    omega
  rw [← card_image_of_injective T hf] at h3
  refine h3.trans (card_le_card ?_)
  intro x hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨ha,U,hu,hne⟩ := mem_filter.mp ha
  obtain ⟨h0,h1⟩ := mem_filter.mp hu
  refine mem_filter.mpr ⟨him ▸ mem_image_of_mem f ha, liftB i U,
    mem_erase.mpr ⟨hne, h i hi U h0⟩, ?_⟩
  change W ∩ U.image f = {f a} ∨ W \ U.image f = {f a}
  rw [← him, ← image_inter _ _ hf, ← image_sdiff _ _ hf]
  rcases h1 with h1 | h1
  · left; rw [h1, image_singleton]
  · right; rw [h1, image_singleton]

end CX

theorem Conjectures.TriangleLogSaving.Jx01 : (open scoped Classical in
let D := Finset.range 80
let parts := fun (P : Finset (Finset (Finset ℕ))) (B L : Finset (Finset ℕ)) =>
  P.card = 3 ∧ (∀ A ∈ P, A.card = 20 ∧ (∀ U ∈ A, U ⊆ D ∧ U.card = 4) ∧
    (∀ x ∈ D, ∃! U, U ∈ A ∧ x ∈ U)) ∧
  B = P.biUnion id ∧ B.card = 60 ∧
  (∀ U ∈ B, ∀ V ∈ B, U ≠ V → (U ∩ V).card ≤ 1) ∧
  L.card = 120 ∧ (∀ V ∈ L, V.card = 2 ∧ ∃ U ∈ B, V ⊆ U) ∧
  (∀ U ∈ B, ∀ x ∈ U, ∃! V, V ∈ L ∧ V ⊆ U ∧ x ∈ V)
let test3 := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x ≠ y → x ≠ z → y ≠ z →
    2 ≤ (H.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (x ∈ U ↔ z ∉ U)).card
let test4 := fun (H : Finset (Finset ℕ)) =>
  ∀ W ∈ D.powerset, W.card = 4 → ∀ E ∈ H,
    3 ≤ (W.filter fun x => ∃ U ∈ H.erase E,
      W ∩ U = {x} ∨ W \ U = {x}).card
∃ P B L, parts P B L ∧ ∃ K : Finset (Finset ℕ), K ⊆ L ∧ K.card = 115 ∧
  test3 D (B ∪ K) ∧ test4 (B ∪ K)) := by
  classical
  intro D parts test3 test4
  obtain ⟨P,B,L,hp,K,hk,hc,h⟩ := CX.build
  refine ⟨P,B,L,hp,K,hk,hc,CX.three h,?_⟩
  intro W hw h4 E _
  by_cases him : ∃ i < 5, ∀ x ∈ W, x / 16 = i
  · obtain ⟨i,hi,hW⟩ := him
    exact CX.four h i hi W hW h4 E
  · exact CX.mixed h W (Finset.mem_powerset.mp hw) h4 E him
