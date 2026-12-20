import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.Reduction

/-! The two terminal trees have exactly 28 indexed moves. This file
obtains the order and size checks from the labels, transports the
local congruences to the actual shifts, and removes pairwise conflicts
from independent lists of candidate primes. -/

namespace GN06.Segments.Gate.TreeBuild

open GN06.Obstruction

abbrev Mid := Bool × Bool
abbrev Tip := Mid × Bool
abbrev Node := Bool ⊕ (Mid ⊕ Tip)
abbrev Edge := Bool × Node

def first (s i : Bool) : Edge := (s, .inl i)
def middle (s : Bool) (i : Mid) : Edge := (s, .inr (.inl i))
def last (s : Bool) (i : Tip) : Edge := (s, .inr (.inr i))

theorem card_edge : Fintype.card Edge = 28 := by
  simp [Edge, Node, Mid, Tip, Fintype.card_prod, Fintype.card_sum]

def tree (F : Plan) (s : Bool) : Tree := if s then F.right else F.left

def startAt (T : Tree) : Node → ℕ
  | .inl i => Tree.root i
  | .inr (.inl i) => T.second i
  | .inr (.inr i) => T.third i

def finishAt (T : Tree) (c : ℕ) : Node → ℕ
  | .inl i => T.h i
  | .inr (.inl i) => T.c i
  | .inr (.inr i) => T.shift i + c

def source (F : Plan) (e : Edge) := startAt (tree F e.1) e.2
def offset (F : Plan) (e : Edge) := signed e.1 (source F e)
def label (F : Plan) (c : ℕ) (e : Edge) :=
  finishAt (tree F e.1) c e.2 - source F e

variable {F : Plan} {c b k C ρ W N ell Q H d X : ℕ} {S : Segment}
  {T : Tree} {D : Template d}

private theorem bridge_witness {s : Bool} {a : Tag} (ha : a ∈ tags T c s) :
    ∃ i : Node, (signed s (startAt T i), finishAt T c i - startAt T i) = a := by
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp ha
  have h : (T.bridge c).Fits (fun u p =>
      ∃ i : Node, (signed s (startAt T i), finishAt T c i - startAt T i) =
        (signed s u, p)) := by
    rw [Tree.fits_bridge]
    exact ⟨fun i => ⟨.inl i, rfl⟩, fun i => ⟨.inr (.inl i), rfl⟩,
      fun i => ⟨.inr (.inr i), rfl⟩⟩
  exact h f hf

theorem witness {a : Tag} (ha : a ∈ F.assignments c) :
    ∃ e : Edge, (offset F e, label F c e) = a := by
  rcases Finset.mem_union.mp ha with h | h
  · obtain ⟨i, hi⟩ := bridge_witness h
    exact ⟨(true, i), hi⟩
  · obtain ⟨i, hi⟩ := bridge_witness h
    exact ⟨(false, i), hi⟩

/-- All size conditions refer only to the auxiliary modulus, the
largest new label and the multiplier length. -/
structure Limits (S : Segment) (b k C N W ell : ℕ) : Prop where
  odd : N % 2 = 1
  three : 3 ∣ N
  old : Centers.modulus (S.oddSet b k) ∣ N
  modulus : N ≤ (baseModulus S b k)^7
  top : W ≤ 2 ^ cost k
  room : 2048 + 3*W + 100*(scale k)^2 + 10 ≤ ell
  budget : ell ≤ 2 ^ (C * cost k)

/-- Direct checks on the indexed sources and labels, before collapsing
repeated values into the finsets used by the terminal certificate. -/
structure Raw (S : Segment) (F : Plan) (b k C ρ : ℕ) : Prop where
  limits : Limits S b k C F.N F.W F.ell
  primes : ∀ e, (label F S.input₁ e).Prime ∧
    2 * scale k < label F S.input₁ e ∧ label F S.input₁ e ≤ F.W ∧
    ¬ label F S.input₁ e ∣ F.N
  units : ∀ e, (source F e).Coprime F.N
  distinct : Function.Injective (label F S.input₁)
  separate : ∀ e f, e ≠ f → ¬ (label F S.input₁ e : ℤ) ∣ offset F e - offset F f
  leaves : ∀ s i, Shift (S.template b k ρ) F.N ((tree F s).shift i)

private theorem three_of_cap {p : ℕ} (h : 2 * scale k < p) : 3 ≤ p := by
  have ht : 0 < scale k := Nat.pow_pos (by decide : 0 < 2)
  omega

private theorem signed_unit {a q : ℕ} {s : Bool} (h : a.Coprime N)
    (hp : q.Prime) (hd : q ∣ N) : ¬ (q : ℤ) ∣ signed s a := by
  have hv := hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hd h.symm)
  cases s <;> simpa [signed, Int.natCast_dvd_natCast] using hv

theorem Raw.compatible (h : Raw S F b k C ρ) :
    Compatible F.N (2 * scale k) F.W (F.assignments S.input₁) := by
  refine ⟨h.limits.odd, h.limits.three, ?_⟩
  intro a ha
  obtain ⟨e, rfl⟩ := witness ha
  obtain ⟨hp, hl, hw, hn⟩ := h.primes e
  refine ⟨hp, three_of_cap hl, hl, hw, hn, ?_, ?_⟩
  · exact fun _ _ hq hd => signed_unit (h.units e) hq hd
  · intro a' ha' hne
    obtain ⟨f, rfl⟩ := witness ha'
    have hef : e ≠ f := by rintro rfl; exact hne rfl
    exact ⟨fun heq => hef (h.distinct heq), h.separate e f hef⟩

private theorem neighbor_bound {x : ℕ} (hx : x % 2 = 1) (s : Bool) :
    neighbor x s % 2 = 0 ∧ neighbor x s ≤ x+1 := by
  unfold neighbor
  split <;> omega

private theorem one_step {x y : ℕ} (hx : x % 2 = 0)
    (hp : (y-x).Prime ∧ 3 ≤ y-x ∧ y-x ≤ W) :
    x < y ∧ y % 2 = 1 ∧ y ≤ x + W := by
  have hodd := hp.1.mod_two_eq_one_iff_ne_two.mpr (by omega)
  omega

/-- Evenness of both intermediate source layers and all geometric
bounds follow already from the prime gaps on the three levels. -/
theorem layout_of_primes
    (hp : ∀ i, (finishAt T D.entrance i - startAt T i).Prime ∧
      3 ≤ finishAt T D.entrance i - startAt T i ∧ finishAt T D.entrance i - startAt T i ≤ W)
    (hh : ∀ i, Shift D N (T.shift i)) (hq : 0 < Q) (hl : 3*W + H + 9 ≤ ell) :
    Layout T D N Q ell H := by
  have hroom := hl.trans (Nat.le_mul_of_pos_left ell (by omega : 0 < 2*Q))
  have hroot (i : Bool) : Tree.root i % 2 = 0 ∧ Tree.root i ≤ 4 :=
    neighbor_bound (x := 3) (by decide) i
  have ha (i : Bool) : Tree.root i < T.h i ∧ T.h i % 2 = 1 ∧ T.h i ≤ Tree.root i + W :=
    one_step (hroot i).1 (hp (.inl i))
  have hs (i : Mid) : T.second i % 2 = 0 ∧ T.second i ≤ W + 5 := by
    obtain ⟨he, hu⟩ := neighbor_bound (ha i.1).2.1 i.2
    have := (ha i.1).2.2
    have := (hroot i.1).2
    exact ⟨he, hu.trans (by omega)⟩
  have hc (i : Mid) : T.second i < T.c i ∧ T.c i % 2 = 1 ∧ T.c i ≤ T.second i + W :=
    one_step (hs i).1 (hp (.inr (.inl i)))
  have ht (i : Tip) : T.third i % 2 = 0 ∧ T.third i ≤ 2*W + 6 := by
    obtain ⟨he, hu⟩ := neighbor_bound (hc i.1).2.1 i.2
    have := (hc i.1).2.2
    have := (hs i.1).2
    exact ⟨he, hu.trans (by omega)⟩
  have hd (i : Tip) : T.third i < T.shift i + D.entrance ∧
      (T.shift i + D.entrance) % 2 = 1 ∧ T.shift i + D.entrance ≤ T.third i + W :=
    one_step (ht i).1 (hp (.inr (.inr i)))
  refine ⟨⟨fun i => (ha i).1, fun i => (hc i).1, fun i => (hd i).1⟩,
    Tree.fits_bridge.mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i
    exact ⟨(hroot i).1, by have := (hroot i).2; omega⟩
  · intro i
    exact ⟨(hs i).1, by have := (hs i).2; omega⟩
  · intro i
    exact ⟨(ht i).1, by have := (ht i).2; omega⟩
  · intro i
    have := (hd i).2.2
    have := (ht i).2
    exact ⟨hh i, by omega⟩

theorem Raw.price_sound (h : Raw S F b k C ρ) :
    Price S F b k C ∧ F.Sound (S.template b k ρ) (100 * (scale k)^2) := by
  have hlim := h.limits
  have hp := h.primes (first true true)
  have hc := h.compatible
  have hn : 0 < F.N := by have := hlim.odd; omega
  have hq : 0 < F.oddPart S.input₁ :=
    Nat.mul_pos hn (Finset.prod_pos (fun e he => (hc.2.2 e he).1.pos))
  have hs : 2048 ≤ F.oddPart S.input₁ * F.ell :=
    (show 2048 ≤ F.ell by have := hlim.room; omega).trans (Nat.le_mul_of_pos_left _ hq)
  have ht (s : Bool) : Layout (tree F s) (S.template b k ρ) F.N
      (F.oddPart S.input₁) F.ell (100 * (scale k)^2) := by
    refine layout_of_primes (W := F.W) ?_ (h.leaves s) hq (by have := hlim.room; omega)
    intro i
    obtain ⟨h1,h2,h3,_⟩ := h.primes (s,i)
    exact ⟨h1, three_of_cap h2, h3⟩
  exact ⟨⟨hlim.modulus, hp.1.pos.trans_le hp.2.2.1, hlim.top, hlim.budget⟩,
    hlim.old, hc, hs, ht true, ht false⟩

end GN06.Segments.Gate.TreeBuild


namespace GN06.Segments.Gate.TreeBuild

open GN06.Obstruction

section Counting

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

def Away (j : ι) (x y : ι → ℕ) : Prop := ∀ i, i ≠ j → x i = y i

/-- Every bad assignment along a fixed coordinate accounts for as
many different points of the full box as there are choices there. -/
private theorem slice_card {A : ι → Finset ℕ} {B : Finset (ι → ℕ)} {j : ι}
    (hsub : B ⊆ Fintype.piFinset A)
    (huniq : ∀ x ∈ B, ∀ y ∈ B, Away j x y → x j = y j) :
    B.card * (A j).card ≤ (Fintype.piFinset A).card := by
  let f : (ι → ℕ) × ℕ → ι → ℕ := fun u => Function.update u.1 j u.2
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn f
  · rintro ⟨x,a⟩ h
    obtain ⟨hx,ha⟩ := Finset.mem_product.mp h
    apply Fintype.mem_piFinset.mpr
    intro i
    by_cases hij : i = j
    · subst i
      simpa [f] using ha
    · simpa [f, Function.update_of_ne hij] using Fintype.mem_piFinset.mp (hsub hx) i
  · rintro ⟨x,a⟩ hx ⟨y,b⟩ hy he
    change Function.update x j a = Function.update y j b at he
    have ha : a = b := by simpa using congrFun he j
    have hf : Away j x y := fun i hi => by
      simpa [Function.update_of_ne hi] using congrFun he i
    have heq : x = y := by
      funext i
      by_cases hi : i = j
      · subst i
        exact huniq x (Finset.mem_product.mp hx).1 y (Finset.mem_product.mp hy).1 hf
      · exact hf i hi
    exact Prod.ext heq ha

/-- A union bound for arbitrary lists. Each obstruction must determine
at most one value in one of the lists after all other values are fixed. -/
theorem avoid_slices (A : ι → Finset ℕ) (bad : κ → (ι → ℕ) → Prop)
    (hl : ∀ i, Fintype.card κ < (A i).card)
    (hu : ∀ v, ∃ j, ∀ x ∈ Fintype.piFinset A, ∀ y ∈ Fintype.piFinset A,
      Away j x y → bad v x → bad v y → x j = y j) :
    ∃ x ∈ Fintype.piFinset A, ∀ v, ¬ bad v x := by
  classical
  let Ω := Fintype.piFinset A
  let B (v : κ) := Ω.filter (bad v)
  have hpos : 0 < Ω.card := Finset.card_pos.mpr <| Fintype.piFinset_nonempty.mpr
    (fun i => Finset.card_pos.mp ((Nat.zero_le _).trans_lt (hl i)))
  have hbound (v : κ) : (B v).card * (Fintype.card κ + 1) ≤ Ω.card := by
    obtain ⟨j,hj⟩ := hu v
    apply (Nat.mul_le_mul_left _ (hl j)).trans
    apply slice_card (Finset.filter_subset _ _)
    intro x hx y hy he
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3,h4⟩ := Finset.mem_filter.mp hy
    exact hj x h1 y h3 he h2 h4
  by_contra hh
  have hall : Ω ⊆ Finset.univ.biUnion B := by
    intro x hx
    by_contra hn
    refine hh ⟨x, hx, ?_⟩
    intro v hv
    exact hn (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨hx,hv⟩⟩)
  have hle := (Finset.card_le_card hall).trans Finset.card_biUnion_le
  have hmul := Nat.mul_le_mul_right (Fintype.card κ + 1) hle
  rw [Finset.sum_mul] at hmul
  have he := hmul.trans (Finset.sum_le_sum (fun v _ => hbound v))
  rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ, Nat.mul_comm] at he
  exact Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hpos) he

end Counting

end GN06.Segments.Gate.TreeBuild

namespace GN06.Segments.Gate.TreeBuild

open GN06.Obstruction

abbrev Labels := Edge → ℕ

def hpos (x : Labels) (s i : Bool) := Tree.root i + x (first s i)
def cpos (x : Labels) (s : Bool) (i : Mid) :=
  neighbor (hpos x s i.1) i.2 + x (middle s i)

/-- The unsigned source of a prospective edge, computed from earlier
labels. The last layer of labels does not affect this function. -/
def atEdge (x : Labels) : Edge → ℕ
  | (_, .inl i) => Tree.root i
  | (s, .inr (.inl i)) => neighbor (hpos x s i.1) i.2
  | (s, .inr (.inr i)) => neighbor (cpos x s i.1) i.2

def pos (x : Labels) (e : Edge) : ℤ := signed e.1 (atEdge x e)

def Short (X : ℕ) (x : Labels) : Prop := ∀ i, X < x i ∧ x i ≤ 2*X
def Collision (e f : Edge) (x : Labels) : Prop := (x e : ℤ) ∣ pos x e - pos x f

variable {X : ℕ} {x y : Labels} {e f g : Edge}

theorem hpos_lb (x : Labels) (s i : Bool) : 2 ≤ hpos x s i := by
  unfold hpos Tree.root neighbor
  split <;> omega

theorem cpos_pos (x : Labels) (s : Bool) (i : Mid) : 0 < cpos x s i := by
  have := hpos_lb x s i.1
  unfold cpos neighbor
  split <;> omega

private theorem mid_pos (x : Labels) (s : Bool) (i : Mid) : 0 < atEdge x (middle s i) := by
  change 0 < neighbor (hpos x s i.1) i.2
  have := hpos_lb x s i.1
  unfold neighbor
  split <;> omega

private def Stationary (g e : Edge) : Prop := ∀ x y : Labels, Away g x y → pos x e = pos y e

private def Varies (g e : Edge) : Prop := ∀ x y : Labels, Away g x y →
  pos x e - pos y e = signed e.1 (x g) - signed e.1 (y g)

private theorem stat_first (g : Edge) (s i : Bool) : Stationary g (first s i) :=
  fun _ _ _ => rfl

private theorem stat_middle (s : Bool) (i : Mid) (h : first s i.1 ≠ g) :
    Stationary g (middle s i) := by
  intro x y he
  change signed s (neighbor (hpos x s i.1) i.2) = signed s (neighbor (hpos y s i.1) i.2)
  unfold hpos
  rw [he _ h]

private theorem stat_last (s : Bool) (i : Tip)
    (h : first s i.1.1 ≠ g) (h' : middle s i.1 ≠ g) :
    Stationary g (last s i) := by
  intro x y he
  change signed s (neighbor (cpos x s i.1) i.2) = signed s (neighbor (cpos y s i.1) i.2)
  unfold cpos hpos
  rw [he _ h, he _ h']

private theorem move (a u v : ℕ) (s i : Bool) (ha : 0 < a) :
    signed s (neighbor (a + u) i) - signed s (neighbor (a + v) i) =
      signed s u - signed s v := by
  unfold signed neighbor
  split_ifs <;> omega

private theorem vary_middle (s : Bool) (i : Mid) :
    Varies (first s i.1) (middle s i) := by
  intro x y _
  exact move (Tree.root i.1) (x (first s i.1)) (y (first s i.1)) s i.2
    (by unfold Tree.root neighbor; split <;> omega)

private theorem vary_last (s : Bool) (i : Tip) :
    Varies (middle s i.1) (last s i) := by
  intro x y he
  have h : atEdge y (middle s i.1) = atEdge x (middle s i.1) := by
    change neighbor (hpos y s i.1.1) i.1.2 = neighbor (hpos x s i.1.1) i.1.2
    unfold hpos
    rw [he _ (by simp [first, middle] : first s i.1.1 ≠ middle s i.1)]
  change signed s (neighbor (atEdge x (middle s i.1) + x (middle s i.1)) i.2) -
    signed s (neighbor (atEdge y (middle s i.1) + y (middle s i.1)) i.2) = _
  rw [h]
  exact move _ _ _ s i.2 (mid_pos x s i.1)

/-- Vary a label other than the modulus. On the interval (X,2X],
a residue modulo any candidate determines a unique integer. -/
private theorem hit_once (hx : Short X x) (hy : Short X y)
    (hg : e ≠ g) (he : Away g x y) (ha : Collision e f x) (hb : Collision e f y)
    (h : (Varies g e ∧ Stationary g f) ∨ (Stationary g e ∧ Varies g f)) :
    x g = y g := by
  unfold Collision at ha hb
  rw [← he _ hg] at hb
  have hd := Int.dvd_sub ha hb
  obtain ⟨hx1,hx2⟩ := hx g
  obtain ⟨hy1,hy2⟩ := hy g
  have hm := (hx e).1
  rcases h with ⟨hc,hf⟩ | ⟨hf,hc⟩
  · have h1 := hc x y he
    have h2 := hf x y he
    unfold signed at h1
    split at h1 <;>
      have h0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega) <;> omega
  · have h1 := hc x y he
    have h2 := hf x y he
    unfold signed at h1
    split at h1 <;>
      have h0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega) <;> omega

private theorem child {p a : ℕ} (hp : 2 < p) (s i : Bool) :
    ¬ (p : ℤ) ∣ signed s a - signed s (neighbor (a+p) i) := by
  intro hd
  have h := Int.dvd_add hd (show (p : ℤ) ∣ signed s p by cases s <;> simp [signed])
  have h0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by
    unfold signed neighbor
    split_ifs <;> omega)
  unfold signed neighbor at h0
  split_ifs at h0 <;> omega

private theorem siblings {p a : ℕ} (hp : 2 < p) (ha : 0 < a) (s i j : Bool) (h : i ≠ j) :
    ¬ (p : ℤ) ∣ signed s (neighbor a i) - signed s (neighbor a j) := by
  intro hd
  have h0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by
    unfold signed neighbor
    split_ifs <;> omega)
  cases s <;> cases i <;> cases j <;> simp [signed, neighbor] at h h0 <;> omega

private theorem roots {s t i j : Bool} {p : ℕ} (hp : 8 < p) (h : first s i ≠ first t j) :
    ¬ (p : ℤ) ∣ signed s (Tree.root i) - signed t (Tree.root j) := by
  intro hd
  have h0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by
    unfold signed Tree.root neighbor
    split_ifs <;> omega)
  apply h
  have hinj : ∀ s t i j : Bool, signed s (Tree.root i) = signed t (Tree.root j) →
      first s i = first t j := by decide
  exact hinj s t i j (sub_eq_zero.mp h0)


private def Thin (X : ℕ) (e f : Edge) : Prop :=
  ∃ g, ∀ x y, Short X x → Short X y → Away g x y →
    Collision e f x → Collision e f y → x g = y g

private theorem never (h : ∀ x, Short X x → ¬ Collision e f x) : Thin X e f :=
  ⟨e, fun x _ hx _ _ ha _ => (h x hx ha).elim⟩

private theorem pivot (hg : e ≠ g)
    (h : (Varies g e ∧ Stationary g f) ∨ (Stationary g e ∧ Varies g f)) :
    Thin X e f :=
  ⟨g, fun _ _ hx hy he ha hb => hit_once hx hy hg he ha hb h⟩

/-- Two different first moves, siblings and an immediate child never
collide. Otherwise a parent label occurs in exactly one of the two
source formulas and is different from the tested modulus. -/
private theorem thin_of_ne (hX : 8 ≤ X) (hne : e ≠ f) : Thin X e f := by
  rcases e with ⟨s, i | ⟨i,u⟩ | ⟨i,u⟩⟩ <;> rcases f with ⟨t, j | ⟨j,v⟩ | ⟨j,v⟩⟩
  · apply never
    intro x hx
    exact roots (hX.trans_lt (hx (first s i)).1) hne
  · by_cases he : first s i = first t j
    · simp [first] at he
      obtain ⟨rfl, rfl⟩ := he
      apply never
      intro x hx
      exact child (a := Tree.root i) (lt_of_le_of_lt (by omega) (hx (first s i)).1) s v
    · exact pivot (g := first t j) he (.inr ⟨stat_first _ s i, vary_middle t (j,v)⟩)
  · exact pivot (g := middle t j) (by simp [middle])
      (.inr ⟨stat_first _ s i, vary_last t (j,v)⟩)
  · exact pivot (g := first s i) (by simp [first])
      (.inl ⟨vary_middle s (i,u), stat_first _ t j⟩)
  · by_cases he : first s i = first t j
    · simp [first] at he
      obtain ⟨rfl,rfl⟩ := he
      apply never
      intro x hx
      exact siblings (lt_of_le_of_lt (by omega) (hx (middle s (i,u))).1)
        (lt_of_lt_of_le (by decide : 0 < 2) (hpos_lb x s i)) s u v
        (by rintro rfl; exact hne rfl)
    · exact pivot (g := first s i) (by simp [first])
        (.inl ⟨vary_middle s (i,u), stat_middle t (j,v) (Ne.symm he)⟩)
  · by_cases he : middle s (i,u) = middle t j
    · simp [middle] at he
      obtain ⟨rfl, rfl⟩ := he
      apply never
      intro x hx
      exact child (a := atEdge x (middle s (i,u)))
        (lt_of_le_of_lt (by omega) (hx (middle s (i,u))).1) s v
    · exact pivot (g := middle t j) he
        (.inr ⟨stat_middle s (i,u) (by simp [first,middle]), vary_last t (j,v)⟩)
  · exact pivot (g := middle s i) (by simp [middle])
      (.inl ⟨vary_last s (i,u), stat_first _ t j⟩)
  · exact pivot (g := middle s i) (by simp [middle])
      (.inl ⟨vary_last s (i,u), stat_middle t (j,v) (by simp [first,middle])⟩)
  · by_cases he : middle s i = middle t j
    · simp [middle] at he
      obtain ⟨rfl, rfl⟩ := he
      apply never
      intro x hx
      exact siblings (lt_of_le_of_lt (by omega) (hx (last s (i,u))).1)
        (cpos_pos x s i) s u v (by rintro rfl; exact hne rfl)
    · exact pivot (g := middle s i) (by simp [middle])
        (.inl ⟨vary_last s (i,u), stat_last t (j,v) (by simp [first,middle]) (Ne.symm he)⟩)

private def badPair (v : Bool × Edge × Edge) (x : Labels) : Prop :=
  v.2.1 ≠ v.2.2 ∧ (if v.1 then x v.2.1 = x v.2.2 else Collision v.2.1 v.2.2 x)

/-- The lists need not be identical or disjoint. A total of 1568
ordered tests suffices, counting both repeated labels and collisions. -/
theorem choose_labels (A : Edge → Finset ℕ) (hX : 8 ≤ X)
    (hsize : ∀ e, 1568 < (A e).card)
    (hr : ∀ e, ∀ p ∈ A e, X < p ∧ p ≤ 2*X) :
    ∃ x : Labels, (∀ e, x e ∈ A e) ∧ Function.Injective x ∧
      ∀ e f, e ≠ f → ¬ Collision e f x := by
  have hshort (x : Labels) (hx : x ∈ Fintype.piFinset A) : Short X x :=
    fun i => hr i _ (Fintype.mem_piFinset.mp hx i)
  have hcard : Fintype.card (Bool × Edge × Edge) = 1568 := by
    rw [Fintype.card_prod, Fintype.card_prod, card_edge, Fintype.card_bool]
  have hu (v : Bool × Edge × Edge) : ∃ j,
      ∀ x ∈ Fintype.piFinset A, ∀ y ∈ Fintype.piFinset A,
      Away j x y → badPair v x → badPair v y → x j = y j := by
    obtain ⟨s,e,f⟩ := v
    by_cases hne : e = f
    · exact ⟨e, fun _ _ _ _ _ h _ => (h.1 hne).elim⟩
    cases s with
    | false =>
      obtain ⟨j,hj⟩ := thin_of_ne hX hne
      exact ⟨j, fun x hx y hy h ha hb =>
        hj x y (hshort x hx) (hshort y hy) h ha.2 hb.2⟩
    | true =>
      refine ⟨e, ?_⟩
      intro x _ y _ h ha hb
      exact (show x e = x f from ha.2).trans
        ((h f (Ne.symm hne)).trans (show y e = y f from hb.2).symm)
  obtain ⟨x,hx,hgood⟩ := avoid_slices A badPair (fun i => hcard ▸ hsize i) hu
  refine ⟨x, Fintype.mem_piFinset.mp hx, ?_, ?_⟩
  · intro e f heq
    by_contra hne
    exact hgood (true,e,f) ⟨hne,heq⟩
  · exact fun e f hne h => hgood (false,e,f) ⟨hne,h⟩

end GN06.Segments.Gate.TreeBuild


namespace GN06.Segments.Gate.TreeBuild

open GN06.Obstruction

variable {b k C ρ X N ell a m c : ℕ} {S : Segment} {x y r : Labels}
  {d : ℕ} {D : Template d}

def growTree (x : Labels) (c : ℕ) (s : Bool) : Tree where
  h := hpos x s
  c := cpos x s
  shift i := atEdge x (last s i) + x (last s i) - c

def grow (N W ell c : ℕ) (x : Labels) : Plan :=
  ⟨N, ell, W, growTree x c true, growTree x c false⟩

variable {W : ℕ}

theorem grow_side (s : Bool) : tree (grow N W ell c x) s = growTree x c s := by
  cases s <;> rfl

theorem grow_source (e : Edge) : source (grow N W ell c x) e = atEdge x e := by
  unfold source
  rw [grow_side]
  rcases e with ⟨s, i | i | i⟩ <;> rfl

theorem grow_offset (e : Edge) : offset (grow N W ell c x) e = pos x e := by
  rw [offset, grow_source, pos]

theorem grow_label (h : Short X x) (hc : c ≤ X) :
    label (grow N W ell c x) c = x := by
  funext e
  rw [label, grow_source, grow_side]
  rcases e with ⟨s, i | i | i⟩
  · exact Nat.add_sub_cancel_left _ _
  · exact Nat.add_sub_cancel_left _ _
  · change atEdge x (last s i) + x (last s i) - c + c - atEdge x (last s i) =
      x (last s i)
    have := (h (last s i)).1
    omega

private theorem neighbor_congr {u v : ℕ} (h : u ≡ v [MOD m])
    (hu : 0 < u) (hv : 0 < v) (i : Bool) :
    neighbor u i ≡ neighbor v i [MOD m] := by
  unfold neighbor
  split
  · exact h.add_right 1
  · exact h.sub_right hu hv

theorem atEdge_congr (h : ∀ e, x e ≡ y e [MOD m]) (e : Edge) :
    atEdge x e ≡ atEdge y e [MOD m] := by
  have hm (s : Bool) (i : Mid) :
      neighbor (hpos x s i.1) i.2 ≡ neighbor (hpos y s i.1) i.2 [MOD m] :=
    neighbor_congr ((h (first s i.1)).add_left _)
      (lt_of_lt_of_le (by decide : 0 < 2) (hpos_lb x s i.1))
      (lt_of_lt_of_le (by decide : 0 < 2) (hpos_lb y s i.1)) _
  rcases e with ⟨s, i | i | i⟩
  · exact Nat.ModEq.refl _
  · exact hm s i
  · exact neighbor_congr ((hm s i.1).add (h (middle s i.1)))
      (cpos_pos x s i.1) (cpos_pos y s i.1) i.2

theorem shift_congr {A : ℕ} (ha : Shift D N a)
    (hd : D.modulus ∣ N) (he : A ≡ a [MOD 2*N]) : Shift D N A := by
  refine ⟨(show A % 2 = a % 2 from he.of_dvd (Nat.dvd_mul_right 2 N)).trans ha.1,
    (show A % D.modulus = a % D.modulus from
      he.of_dvd (hd.trans (Nat.dvd_mul_left N 2))).trans ha.2.1, ?_⟩
  intro u hu q hq hp h2 hn hm hv
  exact ha.2.2 u hu q hq hp h2 hn hm ((he.add_right u).dvd_iff
    (hn.trans (Nat.dvd_mul_left N 2)) |>.mp hv)

/-- A single permitted old translation and 28 residue representatives.
All checks here are local to the auxiliary modulus, before any prime
has been selected from a progression. -/
structure Classes (S : Segment) (b k ρ N a : ℕ) (r : Labels) : Prop where
  leaf : Shift (S.template b k ρ) N a
  labels : ∀ e, (r e).Coprime (2*N)
  sources : ∀ e, (atEdge r e).Coprime N
  joins : ∀ s i, atEdge r (last s i) + r (last s i) ≡ a + S.input₁ [MOD 2*N]

/-- Only the selected residue classes require enough primes. In
particular the statement permits the favorable exceptional signs. -/
def Supply (N X : ℕ) (r : Labels) : Prop :=
  ∀ e, ∃ P : Finset ℕ, 1568 < P.card ∧
    ∀ p ∈ P, p.Prime ∧ X < p ∧ p ≤ 2*X ∧ p ≡ r e [MOD 2*N]

theorem build (hl : Limits S b k C N (2*X) ell) (hX : 8 ≤ X)
    (hcap : 2 * scale k ≤ X) (hc : S.input₁ ≤ X)
    (h : Classes S b k ρ N a r) (hp : Supply N X r) :
    ∃ F : Plan, F.N = N ∧ F.W = 2*X ∧ F.ell = ell ∧ Raw S F b k C ρ := by
  let A (e : Edge) := (hp e).choose
  have hv (e : Edge) := (hp e).choose_spec
  obtain ⟨x,hx,hinj,hsep⟩ := choose_labels A hX (fun i => (hv i).1)
    (fun e p he => ⟨((hv e).2 p he).2.1, ((hv e).2 p he).2.2.1⟩)
  have hf (e : Edge) := (hv e).2 _ (hx e)
  have hs : Short X x := fun e => ⟨(hf e).2.1, (hf e).2.2.1⟩
  have he : ∀ e, x e ≡ r e [MOD 2*N] := fun e => (hf e).2.2.2
  let F := grow N (2*X) ell S.input₁ x
  have hlab : label F S.input₁ = x := grow_label hs hc
  refine ⟨F,rfl,rfl,rfl,hl,?_,?_,?_,?_,?_⟩
  · intro e
    rw [hlab]
    have hco : (x e).Coprime (2*N) :=
      Nat.coprime_iff_gcd_eq_one.mpr ((he e).gcd_eq.trans
        (Nat.coprime_iff_gcd_eq_one.mp (h.labels e)))
    exact ⟨(hf e).1, hcap.trans_lt (hs e).1, (hs e).2,
      (hf e).1.coprime_iff_not_dvd.mp
        (Nat.Coprime.of_dvd_right (Nat.dvd_mul_left N 2) hco)⟩
  · intro e
    rw [show source F e = atEdge x e from grow_source e]
    exact Nat.coprime_iff_gcd_eq_one.mpr
      (((atEdge_congr he e).of_dvd (Nat.dvd_mul_left N 2)).gcd_eq.trans
        (Nat.coprime_iff_gcd_eq_one.mp (h.sources e)))
  · rwa [hlab]
  · intro e f hne
    rw [hlab, show offset F e = pos x e from grow_offset e,
      show offset F f = pos x f from grow_offset f]
    exact hsep e f hne
  · intro s i
    rw [show tree F s = growTree x S.input₁ s from grow_side s]
    apply shift_congr h.leaf hl.old
    have ht := ((atEdge_congr he (last s i)).add (he _)).trans (h.joins s i)
    have hlarge : S.input₁ ≤ atEdge x (last s i) + x (last s i) := by
      have := (hs (last s i)).1
      omega
    exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl S.input₁)
      (by rw [show (growTree x S.input₁ s).shift i + S.input₁ =
            atEdge x (last s i) + x (last s i) from Nat.sub_add_cancel hlarge]
          exact ht)

end GN06.Segments.Gate.TreeBuild

namespace GN06.Segments.Gate.TreeBuild

open GN06.Obstruction

variable {b k C ρ N a : ℕ} {S : Segment} {r : Labels}

theorem input_bound (h : S.Fits b k) : S.input₁ ≤ 100*(scale k)^2 := by
  obtain ⟨_,he,_⟩ := h.entry
  have hu : S.input₁ + 1 ∈ S.block.layers ⟨0, Nat.zero_lt_succ _⟩ := by
    simpa [Block.first, Block.layer, neighbor] using he true
  obtain ⟨_,_,_,_,_,_,_,_,_,hs,_⟩ := h
  exact le_trans (Nat.le_succ _) (hs _ _ hu).2.2

theorem old_room (hk : 6 ≤ k) : 100 * (scale k)^2 ≤ scale (advance k) := by
  have := big_advance hk
  calc
    _ ≤ 2^7 * (scale k)^2 := Nat.mul_le_mul_right _ (by decide : 100 ≤ 2^7)
    _ = 2 ^ (7 + 4*k*2) := by rw [pow_add, scale, ← pow_mul]
    _ ≤ scale (advance k) := Nat.pow_le_pow_right (by decide) (by omega : 7 + 4*k*2 ≤ 4*advance k)

theorem cap_room (hk : 6 ≤ k) : 2 * scale k ≤ scale (advance k) := by
  have := big_advance hk
  rw [scale, Nat.mul_comm, ← pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by omega : 4*k+1 ≤ 4*advance k)

theorem min_room (hk : 6 ≤ k) : 2048 ≤ scale (advance k) := by
  have := big_advance hk
  exact (show 2048 ≤ 2^11 by decide).trans
    (Nat.pow_le_pow_right (by decide) (by omega : 11 ≤ 4*advance k))

theorem multiplier_room (hk : 6 ≤ k) (hC : 1 ≤ C) :
    2048 + 3*(2*scale (advance k)) + 100*(scale k)^2 + 10 ≤ 2^(C * cost k) := by
  have hs := old_room hk
  have hm := min_room hk
  have ha := big_advance hk
  calc
    _ ≤ 16 * scale (advance k) := by omega
    _ = 2 ^ (4 + 4 * advance k) := by rw [pow_add,scale]; rfl
    _ ≤ 2 ^ cost k := Nat.pow_le_pow_right (by decide) (by unfold advance at *; omega)
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ hC)

theorem build_dyadic (hs : S.Fits b k) (hk : 6 ≤ k) (hC : 1 ≤ C)
    (hn : N % 2 = 1) (h3 : 3 ∣ N) (hd : Centers.modulus (S.oddSet b k) ∣ N)
    (hN : N ≤ (baseModulus S b k)^7)
    (h : Classes S b k ρ N a r) (hp : Supply N (scale (advance k)) r) :
    ∃ F : Plan, F.N = N ∧ F.W = 2 * scale (advance k) ∧ F.ell = 2 ^ (C * cost k) ∧
      Raw S F b k C ρ := by
  have hl : Limits S b k C N (2 * scale (advance k)) (2 ^ (C * cost k)) :=
    ⟨hn,h3,hd,hN,scale_next_bits hk,multiplier_room hk hC,le_rfl⟩
  exact build hl ((by decide : 8 ≤ 2048).trans (min_room hk)) (cap_room hk)
    ((input_bound hs).trans (old_room hk)) h hp

end GN06.Segments.Gate.TreeBuild


namespace GN06.Segments.Gate.TreeBuild

open GN06.Obstruction

variable {b k C ρ N H K c a u q m : ℕ} {S : Segment}

private def forbidden (q u : ℕ) : Finset ℕ :=
  (Finset.univ : Finset (Bool × Bool)).image
    (fun z => ((if z.1 then u else 0) + (if z.2 then q-1 else 1)) % q)

private theorem pick_residue (u q : ℕ) (hu : 3 ∣ u) (hp : q.Prime) (hne : q ≠ 2) :
    ∃ r < q, r ∉ forbidden q u := by
  by_cases h3 : q = 3
  · subst q
    refine ⟨0, by decide, ?_⟩
    intro h
    obtain ⟨⟨i,j⟩,_,he⟩ := Finset.mem_image.mp h
    have := Nat.mod_eq_zero_of_dvd hu
    cases i <;> cases j <;> simp at he <;> omega
  · have hf : (forbidden q u).card ≤ 4 := by
      apply Finset.card_image_le.trans
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
    have hl : 4 < q := by
      have := hp.eq_two_or_odd
      have := hp.two_le
      omega
    obtain ⟨r,hr,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show (forbidden q u).card < (Finset.range q).card by
        rw [Finset.card_range]
        exact hf.trans_lt hl)
    exact ⟨r, Finset.mem_range.mp hr, hn⟩

private theorem hits_forbidden {v : ℕ} {s : Bool} (hp : 0 < q) (hc : 0 < c)
    (hv : v = 0 ∨ v = u) (he : neighbor c s ≡ v [MOD q]) :
    c % q ∈ forbidden q u := by
  obtain ⟨i, hi⟩ : ∃ i : Bool, (if i then u else 0) = v := by
    rcases hv with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  apply Finset.mem_image.mpr
  refine ⟨(i,s), Finset.mem_univ _, ?_⟩
  change ((if i then u else 0) + (if s then q-1 else 1)) % q = c % q
  rw [hi]
  cases s with
  | false =>
    change (v+1) % q = c % q
    have he' : v+1 ≡ (c-1)+1 [MOD q] := he.symm.add_right 1
    rwa [Nat.sub_add_cancel hc] at he'
  | true =>
    change (v + (q-1)) % q = c % q
    have he' : v + (q-1) ≡ c+1+(q-1) [MOD q] := he.symm.add_right _
    rw [show c+1+(q-1) = c+q by omega] at he'
    exact he'.trans (show c+q ≡ c [MOD q] from Nat.add_mod_right _ _)

/-- The shared second center only has to avoid four residue classes.
At 3 the two forbidden centers agree and a zero residue works. -/
theorem common_center (hn : N % 2 = 1) (hu : 3 ∣ u) (H : ℕ) :
    ∃ K, H+1 < K ∧ K % 2 = 1 ∧ ∀ q, q.Prime → q ∣ N → ∀ i,
      ¬ q ∣ neighbor K i ∧ ¬ neighbor K i ≡ u [MOD q] := by
  classical
  let I := insert 2 N.primeFactors
  have hpr (q : ℕ) (hq : q ∈ I) : q.Prime := by
    rcases Finset.mem_insert.mp hq with rfl | h
    · exact Nat.prime_two
    · exact (Nat.mem_primeFactors.mp h).1
  let r (q : ℕ) := if h : q.Prime ∧ q ≠ 2 then
      (pick_residue u q hu h.1 h.2).choose else 1
  obtain ⟨t,_,ht⟩ := Centers.crt_residue hpr r
  let K := t + 2*N*(H+2)
  have he : K ≡ t [MOD 2*N] := Nat.add_mul_mod_self_left _ _ _
  have hk : H+1 < K := by
    have := Nat.le_mul_of_pos_left (H+2) (by omega : 0 < 2*N)
    unfold K
    omega
  have h2 : t % 2 = 1 := by
    have h := ht 2 (Finset.mem_insert_self _ _)
    simpa [r] using h
  refine ⟨K,hk,(show K % 2 = t % 2 from he.of_dvd (Nat.dvd_mul_right 2 N)).trans h2, ?_⟩
  intro q hp hd i
  have hne : q ≠ 2 := by rintro rfl; have := Nat.mod_eq_zero_of_dvd hd; omega
  have hq : q ∈ I := Finset.mem_insert_of_mem
    (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩)
  have hbad : r q % q ∉ forbidden q u := by
    rw [show r q = _ from dite_eq_left (show q.Prime ∧ q ≠ 2 from ⟨hp,hne⟩)]
    obtain ⟨hl,hv⟩ := (pick_residue u q hu hp hne).choose_spec
    rwa [Nat.mod_eq_of_lt hl]
  have hv : K % q ∉ forbidden q u := by
    rw [show K % q = t % q from he.of_dvd (hd.trans (Nat.dvd_mul_left N 2)), ht q hq]
    exact hbad
  exact ⟨fun hh => hv (hits_forbidden hp.pos (by omega : 0 < K) (.inl rfl)
    (Nat.modEq_zero_iff_dvd.mpr hh)),
    fun hh => hv (hits_forbidden hp.pos (by omega : 0 < K) (.inr rfl) hh)⟩

private theorem reverse_neighbor {y : ℕ} {s : Bool} (hc : 0 < c)
    (hy : 0 < y) (h : neighbor c s ≡ y [MOD q]) :
    neighbor y (!s) ≡ c [MOD q] := by
  cases s with
  | false =>
    have he : y+1 ≡ c-1+1 [MOD q] := h.symm.add_right 1
    rw [Nat.sub_add_cancel hc] at he
    exact he
  | true =>
    have he : y-1 ≡ c+1-1 [MOD q] := h.symm.sub_right hy (Nat.le_add_left _ _)
    rw [Nat.add_sub_cancel] at he
    exact he

private theorem gap_unit {v w : ℕ} (h : v < w) (hv : v % 2 = 0) (hw : w % 2 = 1)
    (hh : ∀ q, q.Prime → q ∣ N → ¬ v ≡ w [MOD q]) : (w-v).Coprime (2*N) := by
  have h2 : (w-v).Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
  exact h2.mul_right (Nat.coprime_of_dvd (fun q hp hd hq =>
    hh q hp hq ((Nat.modEq_iff_dvd' h.le).mpr hd)))

private theorem even_neighbor (hc : c % 2 = 1) (s : Bool) :
    neighbor c s % 2 = 0 ∧ neighbor c s ≤ c+1 := by
  unfold neighbor
  split <;> omega


private def representatives (H K B : ℕ) : Labels
  | (_, .inl i) => H - Tree.root i
  | (_, .inr (.inl i)) => K - neighbor H i.2
  | (_, .inr (.inr i)) => B - neighbor K i.2

/-- All three heights can be chosen independently of the direction
and branch. Only their congruence classes will be used later. -/
theorem shared_classes (hn : N % 2 = 1) (ha : Shift (S.template b k ρ) N a)
    (ho : S.input₁ % 2 = 1) (hu : 3 ∣ a + S.input₁) :
    ∃ r, Classes S b k ρ N a r := by
  let H := 5*N
  have hH : H % 2 = 1 := by unfold H; omega
  have hH5 : 5 ≤ H := by unfold H; omega
  have hHN : N ∣ H := Nat.dvd_mul_left N 5
  obtain ⟨K,hK,hK2,hKp⟩ := common_center hn hu H
  let B := a + S.input₁ + 2*N*(K+2)
  have hBu : B ≡ a + S.input₁ [MOD 2*N] := Nat.add_mul_mod_self_left _ _ _
  have hB2 : B % 2 = 1 := by
    have he : B % 2 = (a + S.input₁) % 2 := hBu.of_dvd (Nat.dvd_mul_right 2 N)
    have := ha.1
    omega
  have hBK : K+1 < B := by
    have := Nat.le_mul_of_pos_left (K+2) (by omega : 0 < 2*N)
    unfold B
    omega
  have h2 := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hn)
  have hr (i : Bool) : Tree.root i < H ∧ Tree.root i % 2 = 0 ∧ (Tree.root i).Coprime N := by
    refine ⟨by have := (even_neighbor (c := 3) (by decide) i).2; unfold Tree.root; omega,
      (even_neighbor (c := 3) (by decide) i).1, ?_⟩
    cases i
    · exact h2
    · exact h2.mul_left h2
  have hs (i : Bool) : (neighbor H i).Coprime N := by
    apply Nat.coprime_of_dvd
    intro q hp hd hq
    have hh := hq.trans hHN
    apply hp.not_dvd_one
    unfold neighbor at hd
    split at hd
    · exact (Nat.dvd_add_iff_right hh).mpr hd
    · exact (Nat.dvd_sub_iff_right (by omega : 1 ≤ H) hh).mp hd
  have ht (i : Bool) : (neighbor K i).Coprime N :=
    Nat.coprime_of_dvd (fun q hp hd hq => (hKp q hp hq i).1 hd)
  have hb (i : Bool) : neighbor H i < K := (even_neighbor hH i).2.trans_lt hK
  have hd (i : Bool) : neighbor K i < B := (even_neighbor hK2 i).2.trans_lt hBK
  let r := representatives H K B
  have hpos_eq (s i : Bool) : hpos r s i = H :=
    Nat.add_sub_of_le (hr i).1.le
  have cpos_eq (s : Bool) (i : Mid) : cpos r s i = K := by
    rw [cpos,hpos_eq]
    exact Nat.add_sub_of_le (hb i.2).le
  refine ⟨r,ha,?_,?_,?_⟩
  · rintro ⟨s,i | i | i⟩
    · refine gap_unit (hr i).1 (hr i).2.1 hH ?_
      intro q hp hq he
      exact (hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hq (hr i).2.2.symm))
        ((he.dvd_iff (dvd_refl q)).mpr (hq.trans hHN))
    · refine gap_unit (hb i.2) (even_neighbor hH _).1 hK2 ?_
      intro q hp hq he
      have hv := reverse_neighbor (by omega : 0 < H) (by omega : 0 < K) he
      exact (hKp q hp hq (!i.2)).1 ((hv.dvd_iff (dvd_refl q)).mpr (hq.trans hHN))
    · refine gap_unit (hd i.2) (even_neighbor hK2 _).1 hB2 ?_
      intro q hp hq he
      exact (hKp q hp hq i.2).2 (he.trans (hBu.of_dvd (hq.trans (Nat.dvd_mul_left N 2))))
  · rintro ⟨s,i | i | i⟩
    · exact (hr i).2.2
    · change (neighbor (hpos r s i.1) i.2).Coprime N
      rw [hpos_eq]
      exact hs _
    · change (neighbor (cpos r s i.1) i.2).Coprime N
      rw [cpos_eq]
      exact ht _
  · intro s i
    change neighbor (cpos r s i.1) i.2 + (B - neighbor K i.2) ≡ a + S.input₁ [MOD 2*N]
    rw [cpos_eq, Nat.add_sub_of_le (hd i.2).le]
    exact hBu

end GN06.Segments.Gate.TreeBuild

namespace GN06.Segments.Gate.TreeBuild

open GN06.Obstruction

variable {b k L X₀ ρ : ℕ} {S : Segment}

/-- A uniform prime-in-progression input. Only the fixed lower
bound on the number of primes in the interval is needed. -/
def PrimeIntervals (L X₀ : ℕ) : Prop :=
  ∀ q X a : ℕ, 2 ≤ q → q^L ≤ X → X₀ ≤ X → a.Coprime q →
    ∃ P : Finset ℕ, 1568 < P.card ∧
      ∀ p ∈ P, p.Prime ∧ X < p ∧ p ≤ 2*X ∧ p ≡ a [MOD q]

theorem twice_old_le (S : Segment) (hz : 2 ≤ cut b k) :
    2 * Centers.modulus (S.oddSet b k) ≤ baseModulus S b k := by
  have h2 : 2 ∈ S.used (cut b k) := Finset.mem_union_left _
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩)
  have he : 2 * Centers.modulus (S.oddSet b k) = Centers.modulus (S.used (cut b k)) :=
    Finset.mul_prod_erase _ (fun p => p) h2
  rw [he,baseModulus]
  exact Nat.le_mul_of_pos_left _ (by decide : 0 < 4)

/-- The interval theorem can have any fixed exponent L, provided
that the packing parameter was chosen after L. -/
theorem interval_modulus (hb : 0 < b) (hL : 2520*L ≤ b)
    (hk : 6 ≤ k) (hz : 2 ≤ cut b k) (hs : S.Fits b k) :
    (2 * Centers.modulus (S.oddSet b k)) ^ L ≤ scale (advance k) := by
  have hc : cost k ≤ 20 * advance k := by
    have := big_advance hk
    unfold advance at *
    omega
  have he : 504 * cost k * L ≤ 4 * advance k * b := by
    apply (Nat.mul_le_mul_right L (Nat.mul_le_mul_left 504 hc)).trans
    rw [←Nat.mul_assoc 504, Nat.mul_comm (504*20), Nat.mul_assoc,
      Nat.mul_comm 4, Nat.mul_assoc (advance k) 4 b]
    apply Nat.mul_le_mul_left
    omega
  apply (Nat.pow_le_pow_iff_left hb.ne').mp
  rw [←pow_mul, Nat.mul_comm L b, pow_mul, scale, ←pow_mul 2]
  exact (Nat.pow_le_pow_left ((Nat.pow_le_pow_left (twice_old_le S hz) b).trans
    (modulus_bits hs (by omega) (by omega))) L).trans
      (by rw [←pow_mul]; exact Nat.pow_le_pow_right (by decide) he)

theorem old_odd (hs : S.Fits b k) :
    Centers.modulus (S.oddSet b k) % 2 = 1 := by
  have h : ¬ 2 ∣ Centers.modulus (S.oddSet b k) := by
    rw [hs.odd_dvd_iff Nat.prime_two, Segment.oddSet]
    exact Finset.notMem_erase _ _
  omega

/-- For the terminal step the old odd modulus itself suffices.
No prime outside this modulus enters the congruence conditions. -/
theorem old_classes (hs : S.Fits b k) (hz : 3 ≤ cut b k)
    (hr : S.Matches b k ρ) :
    ∃ a r, Classes S b k ρ (Centers.modulus (S.oddSet b k)) a r := by
  let N := Centers.modulus (S.oddSet b k)
  have hm := S.small_odd_mem Nat.prime_three (by decide) hz
  have h3 : 3 ∣ N := (hs.odd_dvd_iff Nat.prime_three).mpr hm
  have hn : N % 2 = 1 := old_odd hs
  let a := if ρ % 2 = 0 then ρ else ρ + N
  have ha : a % 2 = 0 := by unfold a; split <;> omega
  have he : a ≡ ρ [MOD N] := by
    unfold a
    split
    · exact Nat.ModEq.rfl
    · exact Nat.add_mod_right _ _
  have hl : Shift (S.template b k ρ) N a :=
    ⟨ha,he,fun _ _ _ _ _ _ hd hno => (hno hd).elim⟩
  obtain ⟨_,_,_,_,_,hcent,_,_,_,_,_,_,_,_,hv,_⟩ := hs
  obtain ⟨hc,ho⟩ := hcent S.input₁ (by simp)
  have h3a : 3 ∣ a := Nat.dvd_of_mod_eq_zero
    ((show a % 3 = ρ % 3 from he.of_dvd h3).trans ((hr 3 hm).trans hv))
  exact ⟨a, shared_classes hn hl ho (Nat.dvd_add h3a ((by decide : 3 ∣ 15).trans hc))⟩

theorem of_intervals (hi : PrimeIntervals L X₀) (hb : 0 < b) (hL : 2520*L ≤ b)
    (hk : 6 ≤ k) (hx : X₀ ≤ k) (hz : 239 ≤ cut b k) (hs : S.Fits b k) :
    ∃ (ρ N a : ℕ) (r : Labels), S.Matches b k ρ ∧
      N % 2 = 1 ∧ 3 ∣ N ∧ Centers.modulus (S.oddSet b k) ∣ N ∧
      N ≤ (baseModulus S b k)^7 ∧ Classes S b k ρ N a r ∧
      Supply N (scale (advance k)) r := by
  obtain ⟨ρ,_,hr⟩ := hs.odd_crt
  obtain ⟨a,r,hc⟩ := old_classes hs (by omega) hr
  let N := Centers.modulus (S.oddSet b k)
  have hn : N % 2 = 1 := old_odd hs
  have h3 : 3 ∣ N := (hs.odd_dvd_iff Nat.prime_three).mpr
    (S.small_odd_mem Nat.prime_three (by decide) (by omega))
  have hu : N ≤ (baseModulus S b k)^7 :=
    ((Nat.le_mul_of_pos_left N (by decide : 0 < 2)).trans
      (twice_old_le S (by omega : 2 ≤ cut b k))).trans (Nat.le_self_pow (by decide) _)
  have hI := interval_modulus hb hL hk (by omega) hs
  have hX : X₀ ≤ scale (advance k) :=
    hx.trans ((show k ≤ 4*advance k by have := big_advance hk; omega).trans
      Nat.lt_two_pow_self.le)
  exact ⟨ρ,N,a,r,hr,hn,h3,dvd_refl _,hu,hc,
    fun e => hi (2*N) _ (r e) (by omega) hI hX (hc.labels e)⟩

end GN06.Segments.Gate.TreeBuild
