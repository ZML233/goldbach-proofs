import Mathlib
namespace JX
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
def A : Finset ℕ := {0,1,2}
def C : Finset ℕ := {20,21,22}
end JX


namespace JX
open Finset
def sig (i : ℕ) := if i < 3 then (i+1) % 3 else 3 + (i-2) % 17
def ab (m i : ℕ) : Finset ℕ := {i,20+(if m=0 then i else if m=1 then sig i else sig (sig i))}
def cd (m i : ℕ) : Finset ℕ := {40+(i+3*m) % 20,60+(i+5*m) % 20}
def row (m i : ℕ) := ab m i ∪ cd m i
def part (m : ℕ) := (range 20).image (row m)
def p0 := (range 3).image part
def b0 := p0.biUnion id
def l0 : Finset (Finset ℕ) := (range 3).biUnion fun m => (range 20).biUnion fun i => {ab m i,cd m i}

def col (x : ℕ) : Bool := decide (20 ≤ x ∧ x < 40 ∨ 60 ≤ x)


private lemma chk1 : p0.card = 3 ∧
    (∀ a ∈ p0, a.card = 20 ∧ (∀ u ∈ a, u ⊆ D ∧ u.card = 4) ∧
      ∀ x ∈ D, (a.filter fun u => x ∈ u).card = 1) := by decide +kernel
private lemma chk2 : b0.card = 60 ∧
    (∀ u ∈ b0, ∀ v ∈ b0, u ≠ v → (u ∩ v).card ≤ 1) := by decide +kernel
private lemma chk3 : l0.card = 120 ∧
    (∀ v ∈ l0, v.card = 2 ∧ ∃ u ∈ b0, v ⊆ u) := by decide +kernel
private lemma chk4 :
    (∀ u ∈ b0, ∀ x ∈ u, (l0.filter fun v => v ⊆ u ∧ x ∈ v).card = 1) := by decide +kernel
private lemma chk5 :
    (∀ v ∈ l0, ∀ x ∈ v, ∀ y ∈ v, x ≠ y → col y ≠ col x) ∧
    (∀ u ∈ b0 ∪ l0, (u ∩ A).card = (u ∩ C).card) := by decide +kernel

private lemma fromOne {s : Finset (Finset ℕ)} {p : Finset ℕ → Prop}
    [DecidablePred p] (h : (s.filter p).card = 1) : ∃! u, u ∈ s ∧ p u := by
  obtain ⟨u,hu⟩ := card_eq_one.mp h
  exact ⟨u, mem_filter.mp (hu.symm ▸ mem_singleton_self u),
    fun v hv => mem_singleton.mp (hu ▸ mem_filter.mpr hv)⟩

lemma build : ∃ P B L, parts P B L ∧
    (∃ side : ℕ → Bool, ∀ x y : ℕ, x ≠ y → ({x,y} : Finset ℕ) ∈ L → side y ≠ side x) ∧
    (∀ U ∈ B ∪ L, (U ∩ A).card = (U ∩ C).card) := by
  refine ⟨p0,b0,l0,⟨chk1.1,?_,rfl,chk2.1,chk2.2,chk3.1,chk3.2,?_⟩,
    ⟨col,?_⟩,chk5.2⟩
  · intro a ha
    obtain ⟨h1,h2,h3⟩ := chk1.2 a ha
    exact ⟨h1,h2,fun x hx => fromOne (h3 x hx)⟩
  · exact fun u hu x hx => fromOne (chk4 u hu x hx)
  · intro x y hxy h
    exact chk5.1 _ h x (by simp) y (by simp) hxy
end JX


namespace JX
open Finset
open scoped Classical

private lemma bx {P B L} (h : parts P B L) (x : ℕ) (hx : x ∈ D) :
    3 ≤ (B.filter fun U => x ∈ U).card := by
  obtain ⟨hp,ha,hb,hc,_⟩ := h
  have cov : ∀ A : ↥P, ∃ U, U ∈ A.val ∧ x ∈ U := fun A =>
    ((ha _ A.property).2.2 x hx).exists
  choose f hf using cov
  let φ : ↥P → ↥(B.filter fun U => x ∈ U) :=
    fun A => ⟨f A, mem_filter.mpr ⟨hb.symm ▸ mem_biUnion.mpr ⟨A.val,A.property,(hf A).1⟩,
      (hf A).2⟩⟩
  rw [← hp]
  apply card_le_card_of_injective (f := φ)
  intro A A' hφ
  by_contra hn
  have hne : A.val ≠ A'.val := fun h => hn (Subtype.ext h)
  have he : f A = f A' := congrArg Subtype.val hφ
  let V := (P.erase A.val).biUnion id
  have hv : V.card ≤ 40 := by
    refine card_biUnion_le.trans ?_
    change (∑ T ∈ P.erase A.val, T.card) ≤ 40
    rw [sum_congr (rfl : P.erase A.val = P.erase A.val) (g := fun _ => 20) (fun T hT => (ha _ (mem_of_mem_erase hT)).1)]
    simp [card_erase_of_mem A.property, hp]
  have heq : A.val ∪ V = B := by
    unfold V
    rw [hb]
    exact (biUnion_insert (t := id) (s := P.erase A.val) (a := A.val)).symm.trans
      (by rw [insert_erase A.property])
  have hdis : Disjoint A.val V := by
    apply card_union_eq_card_add_card.mp
    rw [heq,hc,(ha _ A.property).1]
    have hle := card_union_le A.val V
    rw [heq,hc,(ha _ A.property).1] at hle
    omega
  exact disjoint_left.mp hdis (hf A).1 (mem_biUnion.mpr
    ⟨A'.val,mem_erase.mpr ⟨hne.symm,A'.property⟩,he.symm ▸ (hf A').1⟩)

private lemma pairUnique {P B L} (h : parts P B L) {x y : ℕ} (hxy : x ≠ y)
    {U V : Finset ℕ} (hu : U ∈ B) (hv : V ∈ B)
    (hxu : x ∈ U) (hxv : x ∈ V) (hyu : y ∈ U) (hyv : y ∈ V) : U = V := by
  by_contra hne
  exact hxy (card_le_one_iff.mp (h.2.2.2.2.1 _ hu _ hv hne)
    (mem_inter.mpr ⟨hxu,hxv⟩) (mem_inter.mpr ⟨hyu,hyv⟩))


lemma three {P B L} (h : parts P B L) : test3 D (B ∪ L) := by
  intro x hx y _ z _ hxy hxz _
  let S := B.filter fun U => x ∈ U
  have small (t : ℕ) (hxt : x ≠ t) : (S.filter fun U => t ∈ U).card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro U V hu hv
    obtain ⟨hu,h₁⟩ := mem_filter.mp hu
    obtain ⟨hv,h₂⟩ := mem_filter.mp hv
    obtain ⟨hU,hxU⟩ := mem_filter.mp hu
    obtain ⟨hV,hxV⟩ := mem_filter.mp hv
    exact pairUnique h hxt hU hV hxU hxV h₁ h₂
  have pick : ∃ U ∈ S, y ∉ U ∧ z ∉ U := by
    by_contra! hn
    have sub : S ⊆ (S.filter fun U => y ∈ U) ∪ (S.filter fun U => z ∈ U) := by
      intro U hu
      by_cases hy : y ∈ U
      · exact mem_union_left _ (mem_filter.mpr ⟨hu,hy⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hu,hn U hu hy⟩)
    have hle := (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add (small y hxy) (small z hxz)))
    exact (by decide : ¬ 3 ≤ 1 + 1) ((bx h x hx).trans hle)
  obtain ⟨U,hu,hy,hz⟩ := pick
  obtain ⟨hU,hxU⟩ := mem_filter.mp hu
  obtain ⟨V,⟨hV,hsub,hxV⟩,_⟩ := h.2.2.2.2.2.2.2 _ hU x hxU
  have hne : U ≠ V := by
    obtain ⟨T,hT,hUT⟩ := mem_biUnion.mp (h.2.2.1 ▸ hU : U ∈ P.biUnion id)
    have h4 := ((h.2.1 _ hT).2.1 U hUT).2
    have h2 := (h.2.2.2.2.2.2.1 _ hV).1
    intro e
    rw [e] at h4
    omega
  apply Finset.Nontrivial.two_le_card
  exact ⟨U,mem_filter.mpr ⟨mem_union_left _ hU, iff_of_true hxU hy, iff_of_true hxU hz⟩,
    V,mem_filter.mpr ⟨mem_union_right _ hV, iff_of_true hxV (fun a => hy (hsub a)),
      iff_of_true hxV (fun a => hz (hsub a))⟩,hne⟩


lemma neighbors {P B L} (h : parts P B L) (x : ℕ) (hx : x ∈ D) :
    3 ≤ (D.filter fun y => x ≠ y ∧ ({x,y} : Finset ℕ) ∈ L).card := by
  let S := B.filter fun U => x ∈ U
  let T := D.filter fun y => x ≠ y ∧ ({x,y} : Finset ℕ) ∈ L
  have pick (U : ↥S) : ∃ y : ↥T, y.val ∈ U.val := by
    obtain ⟨hU,hxU⟩ := mem_filter.mp U.property
    obtain ⟨V,⟨hV,hsub,hxV⟩,_⟩ := h.2.2.2.2.2.2.2 _ hU x hxU
    obtain ⟨A,hA,hUA⟩ := mem_biUnion.mp (h.2.2.1 ▸ hU : U.val ∈ P.biUnion id)
    have hD := ((h.2.1 _ hA).2.1 U.val hUA).1
    obtain ⟨u,v,huv,hv⟩ := card_eq_two.mp (h.2.2.2.2.2.2.1 _ hV).1
    rw [hv] at hxV hsub hV
    simp only [mem_insert, mem_singleton] at hxV
    rcases hxV with hxu|hxv
    · subst u
      have hv' := hsub (show v ∈ ({x,v} : Finset ℕ) by simp)
      exact ⟨⟨v,mem_filter.mpr ⟨hD hv',huv,hV⟩⟩,hv'⟩
    · subst v
      have hu' := hsub (show u ∈ ({u,x} : Finset ℕ) by simp)
      rw [pair_comm] at hV
      exact ⟨⟨u,mem_filter.mpr ⟨hD hu',huv.symm,hV⟩⟩,hu'⟩
  choose f hf using pick
  refine (bx h x hx).trans (card_le_card_of_injective (f := f) ?_)
  intro U V eq
  obtain ⟨hU,hxU⟩ := mem_filter.mp U.property
  obtain ⟨hV,hxV⟩ := mem_filter.mp V.property
  exact Subtype.ext (pairUnique h (mem_filter.mp (f U).property).2.1 hU hV hxU hxV (hf U)
    (by rw [eq]; exact hf V))

end JX



namespace JX
open Finset

lemma four {H L : Finset (Finset ℕ)} (side : ℕ → Bool) (hL : L ⊆ H)
    (hd : ∀ x ∈ D, 3 ≤ (D.filter fun y => side y ≠ side x ∧ ({x,y} : Finset ℕ) ∈ L).card) :
    test4 H := by
  classical
  intro W hw h4 E _
  have sub := mem_powerset.mp hw
  let N := fun x => D.filter fun y => side y ≠ side x ∧ ({x,y} : Finset ℕ) ∈ L
  let good := fun x => ∃ U ∈ H.erase E, W ∩ U = {x} ∨ W \ U = {x}
  change 3 ≤ (W.filter good).card
  have edge (x : ℕ) (hx : x ∈ W) (y : ℕ) (hy : y ∈ N x) (ho : y ∉ W) :
      good x ∨ W ∩ E = {x} := by
    have he : W ∩ ({x,y} : Finset ℕ) = {x} := by
      ext z
      simp only [mem_inter, mem_insert, mem_singleton]
      grind
    by_cases h : ({x,y} : Finset ℕ) = E
    · right
      rw [← h]
      exact he
    · exact Or.inl ⟨_,mem_erase.mpr ⟨h,hL (mem_filter.mp hy).2.2⟩,Or.inl he⟩
  have allBut (x : ℕ) (hx : x ∈ W) (h : ∀ y ∈ W, y ≠ x → good y) :
      3 ≤ (W.filter good).card := by
    have hs : W.erase x ⊆ W.filter good := by
      intro y hy
      obtain ⟨hne,hwy⟩ := mem_erase.mp hy
      exact mem_filter.mpr ⟨hwy,h y hwy hne⟩
    have hc := card_le_card hs
    rw [card_erase_of_mem hx,h4] at hc
    exact hc
  by_cases h : ∀ x ∈ W, ∃ y ∈ N x, y ∉ W
  · by_cases hbad : ∀ x ∈ W, good x
    · rw [filter_true_of_mem hbad,h4]
      decide
    push Not at hbad
    obtain ⟨x,hx,hx'⟩ := hbad
    obtain ⟨z,hz,ho⟩ := h x hx
    have ex := (edge x hx z hz ho).resolve_left hx'
    apply allBut x hx
    intro y hy hne
    obtain ⟨z',hz',ho'⟩ := h y hy
    exact (edge y hy z' hz' ho').resolve_right (fun ey =>
      hne (singleton_inj.mp (ey.symm.trans ex)))
  push Not at h
  obtain ⟨x,hx,hN⟩ := h
  have hW : insert x (N x) = W := by
    apply eq_of_subset_of_card_le (insert_subset hx (fun y hy => hN y hy))
    have hn : x ∉ N x := by simp [N]
    rw [card_insert_of_notMem hn,h4]
    have h3 : 3 ≤ (N x).card := hd x (sub hx)
    omega
  apply allBut x hx
  intro y hy hne
  have hys : side y ≠ side x :=
    (mem_filter.mp ((mem_insert.mp (hW.symm ▸ hy : y ∈ insert x (N x))).resolve_left hne)).2.1
  have out (z : ℕ) (hz : z ∈ (N y).erase x) : z ∉ W := by
    obtain ⟨hzx,hz'⟩ := mem_erase.mp hz
    intro hzw
    rw [← hW] at hzw
    have hzs := (mem_filter.mp ((mem_insert.mp hzw).resolve_left hzx)).2.1
    have hzy := (mem_filter.mp hz').2.1
    cases ax : side x <;> cases ay : side y <;> cases az : side z <;>
      simp [ax,ay,az] at hys hzs hzy
  have hbig : 1 < ((N y).erase x).card := by
    have h3 : 3 ≤ (N y).card := hd y (sub hy)
    have hl := pred_card_le_card_erase (s := N y) (a := x)
    omega
  obtain ⟨z,hz,t,ht,hzt⟩ := one_lt_card.mp hbig
  have distinct : ({y,z} : Finset ℕ) ≠ {y,t} := by
    intro e
    have hzmem : z ∈ ({y,t} : Finset ℕ) := e ▸ mem_insert_of_mem (mem_singleton_self _)
    have zy : z ≠ y := fun h => out z hz (h.symm ▸ hy)
    exact hzt (mem_singleton.mp ((mem_insert.mp hzmem).resolve_left zy))
  have isolate (z : ℕ) (hz : z ∈ (N y).erase x) (ne : ({y,z} : Finset ℕ) ≠ E) : good y := by
    refine ⟨{y,z},mem_erase.mpr ⟨ne,hL (mem_filter.mp (mem_of_mem_erase hz)).2.2⟩,Or.inl ?_⟩
    have ho := out z hz
    ext w
    simp only [mem_inter, mem_insert, mem_singleton]
    grind
  by_cases he : ({y,z} : Finset ℕ) = E
  · exact isolate t ht (fun he' => distinct (he.trans he'.symm))
  · exact isolate z hz he

end JX
namespace JX
open Finset

def wt (s : Finset ℕ) (x : ℕ) : ℝ := if x ∈ s then 1 else 0

lemma support (s : Finset ℕ) (hs : s ⊆ D) :
    D.filter (fun x => 0 < wt s x) = s := by
  ext x
  rw [Finset.mem_filter]
  unfold wt
  by_cases h : x ∈ s
  · simp [h, hs h]
  · simp [h]

lemma readWt (s u : Finset ℕ) (hs : s ⊆ D) :
    (∑ i ∈ D, if i ∈ u then -wt s i else wt s i) =
    (s.card : ℝ) - 2 * ((u ∩ s).card : ℝ) := by
  have hf : D.filter (fun i => i ∈ s) = s := by
    ext i
    exact mem_filter.trans ⟨And.right, fun h => ⟨hs h,h⟩⟩
  have hu : s.filter (fun i => i ∈ u) = u ∩ s := by
    ext i
    simp only [mem_filter, mem_inter, and_comm]
  calc
    _ = ∑ i ∈ D, if i ∈ s then (1 - 2 * (if i ∈ u then 1 else 0) : ℝ) else 0 := by
      refine sum_congr rfl (fun i _ => ?_)
      by_cases hi : i ∈ s <;> by_cases hj : i ∈ u <;> norm_num [wt,hi,hj]
    _ = _ := by
      rw [← sum_filter,hf,sum_sub_distrib,← mul_sum,← sum_filter,hu]
      simp

end JX
open JX
theorem Conjectures.Cuts.Refute79c788b319c17a94dd7c64d6 : ¬ (open scoped Classical in
let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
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
∀ P B L, parts P B L → ∀ K : Finset (Finset ℕ), K ⊆ L →
  let H := B ∪ K
  test3 D H → test4 H →
  ∀ E ∈ H, ∀ w v : ℕ → ℝ, good D w → good D v →
    (D.filter fun x => 0 < w x ∨ 0 < v x).card ≤ 6 →
    (∀ U ∈ H.erase E, sq D U w = sq D U v) → ∀ i ∈ D, w i = v i) := by
  classical
  intro h
  obtain ⟨P,B,L,hp,⟨side,hs⟩,he⟩ := build
  have hf : test4 (B ∪ L) := by
    refine four side (L := L) (fun _ hL => Finset.mem_union_right _ hL) ?_
    intro x hx
    refine (neighbors hp x hx).trans (Finset.card_le_card ?_)
    intro y hy
    obtain ⟨hy,hxy,hL⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hy,hs x y hxy hL,hL⟩
  have hA : A ⊆ D := by decide
  have hC : C ⊆ D := by decide
  have hpos (s : Finset ℕ) (x : ℕ) : 0 ≤ wt s x := by
    unfold wt
    split <;> norm_num
  have cA : 3 ≤ (D.filter fun x => 0 < wt A x).card := by rw [support A hA]; decide
  have cC : 3 ≤ (D.filter fun x => 0 < wt C x).card := by rw [support C hC]; decide
  obtain ⟨E,hE⟩ := Finset.card_pos.mp (show 0 < B.card by rw [hp.2.2.2.1]; decide)
  have bad := h P B L hp L (Finset.Subset.refl L) (three hp) hf E
    (Finset.mem_union_left _ hE) (wt A) (wt C)
    ⟨fun x _ => hpos A x, cA⟩
    ⟨fun x _ => hpos C x, cC⟩
  have bound : (D.filter (fun x => 0 < wt A x ∨ 0 < wt C x)).card ≤ 6 := by
    rw [Finset.filter_or,support A hA,support C hC]
    decide
  have same (U : Finset ℕ) (hU : U ∈ (B ∪ L).erase E) :
      (∑ i ∈ D, if i ∈ U then -wt A i else wt A i)^2 =
      (∑ i ∈ D, if i ∈ U then -wt C i else wt C i)^2 := by
    rw [readWt A U hA,readWt C U hC,he U (Finset.mem_of_mem_erase hU),
      show A.card = C.card by decide]
  have contra := bad bound same 0 (by decide)
  norm_num [wt,A,C] at contra
