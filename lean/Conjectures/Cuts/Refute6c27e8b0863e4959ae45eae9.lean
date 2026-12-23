import Mathlib
import Conjectures.TriangleLogSaving.Rg02

/- JD06. The key geometric step is that a large child (size at least
three) meets any other parent in at most one point. Otherwise the
separator constraints force two different children to share two points.
If two parents miss the same point, a large child of one of them supplies
two reverse separators. The forbidden four-clique forces these to use a
common parent, contradicting the preceding intersection bound.

Thus the 28 holes are distinct. They have zero parity labels by RG02.
Children hitting a hole have size two and lie in the zero class. Count
their incidences with holes, applying the linear dimension bound first
to the holes and then to the whole zero class. The two bounds together
allow only 40 incidences, whereas the degrees require 56. -/

noncomputable section
namespace JDSix
open Finset
abbrev PtSet := Finset ℕ
abbrev Signal := ℕ → ℝ
def lin (D U : PtSet) (w : Signal) := (∑ x ∈ D, w x) - 2 * ∑ x ∈ U, w x
def pos (D : PtSet) (w : Signal) :=
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
def robust (D : PtSet) (H : Finset PtSet) (A : PtSet → PtSet) :=
  ∀ e ∈ H, ∀ w v : Signal, pos D w → pos D v →
    (∀ s ∈ H.erase e, (lin D (A s) w)^2 = (lin D (A s) v)^2) →
      ∀ x ∈ D, w x = v x
variable {D U : PtSet} {H : Finset PtSet} {A : PtSet → PtSet}

lemma full_pos (hd : D.card = 171) {w : Signal} (h : ∀ x ∈ D, 0 < w x) :
    pos D w := by
  refine ⟨fun x hx => (h x hx).le, ?_⟩
  rw [filter_true_of_mem h,hd]
  decide

lemma lin_mix (D U : PtSet) (m d : Signal) (k : ℝ) :
    lin D U (fun x => k * m x + d x) = k * lin D U m + lin D U d := by
  simp only [lin,sum_add_distrib,← mul_sum]
  ring

lemma collide (hr : robust D H A) (hd : D.card = 171)
    {e : PtSet} (he : e ∈ H) {m d : Signal} (hm : ∀ x ∈ D, 0 < m x)
    (hneq : ∃ x ∈ D, d x ≠ 0)
    (hv : ∀ s ∈ H.erase e, lin D (A s) m = 0 ∨ lin D (A s) d = 0) :
    False := by
  obtain ⟨y,hy,hn⟩ := hneq
  obtain ⟨z,_,hz⟩ := exists_max_image D (fun x => |d x| / m x) ⟨y,hy⟩
  let k := |d z| / m z + 1
  have hp (x) (hx : x ∈ D) : |d x| < k * m x :=
    (div_lt_iff₀ (hm x hx)).mp ((hz x hx).trans_lt (lt_add_one _))
  have hp₁ : pos D (fun x => k * m x + d x) := by
    refine full_pos hd fun x hx => ?_
    linarith [(abs_lt.mp (hp x hx)).1]
  have hp₂ : pos D (fun x => k * m x + (-d x)) := by
    refine full_pos hd fun x hx => ?_
    linarith [(abs_lt.mp (hp x hx)).2]
  have h := hr e he _ _ hp₁ hp₂
  have hsq (s) (hs : s ∈ H.erase e) :
      lin D (A s) (fun x => k * m x + d x) ^ 2 =
      lin D (A s) (fun x => k * m x + -d x) ^ 2 := by
    rw [lin_mix,lin_mix D (A s) m (fun x => -d x)]
    have neg : lin D (A s) (fun x => -d x) = -lin D (A s) d := by
      simp only [lin,sum_neg_distrib]
      ring
    rw [neg]
    rcases hv s hs with h0 | h0 <;> rw [h0] <;> ring
  have heq := h hsq y hy
  exact hn (by linarith)

def extVec (D : PtSet) (z : ↥D → ℝ) (x : ℕ) : ℝ :=
  if h : x ∈ D then z ⟨x,h⟩ else 0

def raw (U : PtSet) (d : Signal) := ∑ x ∈ U, d x

def readMap (D : PtSet) (K : Finset PtSet) : (↥D → ℝ) →ₗ[ℝ] (↥K → ℝ) where
  toFun z i := raw i.val (extVec D z)
  map_add' z w := by
    ext i
    have E : extVec D (z+w) = fun x => extVec D z x + extVec D w x := by
      funext x
      by_cases h : x ∈ D <;> simp [extVec,h]
    simp only [E,raw,Pi.add_apply,sum_add_distrib]
  map_smul' c z := by
    ext i
    have E : extVec D (c • z) = fun x => c * extVec D z x := by
      funext x
      by_cases h : x ∈ D <;> simp [extVec,h]
    simp only [E,raw,Pi.smul_apply,smul_eq_mul, RingHom.id_apply, ← mul_sum]

lemma null_exists (hd : D.card = 171) (K : Finset PtSet) (hK : K.card ≤ 170) :
    ∃ d : Signal, (∃ x ∈ D, d x ≠ 0) ∧ ∀ s ∈ K, raw s d = 0 := by
  have hn : ¬ Function.Injective (readMap D K) := by
    intro hi
    have ht := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_coe,Fintype.card_coe] at ht
    omega
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨a,b,h,hab⟩ := hn
  refine ⟨extVec D (a-b), ?_, ?_⟩
  · by_contra! h0
    apply hab
    funext x
    have hh := h0 x.val x.property
    simpa only [extVec, dite_eq_left x.property, Subtype.coe_eta,Pi.sub_apply,sub_eq_zero] using hh
  · intro s hs
    have hh : readMap D K (a-b) = 0 := by rw [map_sub,h,sub_self]
    exact congrFun hh ⟨s,hs⟩

end JDSix
end

noncomputable section
namespace JDSix
open Finset
variable {P C Z D : PtSet} {r : ℕ → PtSet}

lemma zeroTotal (hd : ∀ x ∈ D, (P.filter fun p => x ∈ r p).card = 3)
    (hsub : ∀ p ∈ P, r p ⊆ D) {d : Signal} (hz : ∀ p ∈ P, raw (r p) d = 0) :
    raw D d = 0 := by
  have h : 3 * raw D d = 0 := calc
    _ = ∑ x ∈ D, ∑ p ∈ P, if x ∈ r p then d x else 0 := by
      unfold raw
      rw [mul_sum]
      refine sum_congr rfl fun x hx => ?_
      rw [← sum_filter, sum_const, hd x hx]
      simp [nsmul_eq_mul]
    _ = ∑ p ∈ P, ∑ x ∈ D, if x ∈ r p then d x else 0 := sum_comm
    _ = 0 := by
      refine sum_eq_zero fun p hp => ?_
      rw [← sum_filter, show D.filter (fun x => x ∈ r p) = r p from by
        ext x; simp only [mem_filter]; exact and_iff_right_of_imp (fun h => hsub p hp h)]
      exact hz p hp
  linarith

end JDSix
end

noncomputable section
namespace JDSix
open Finset
variable {P C Z D : PtSet} {r : ℕ → PtSet}
lemma generalized (dsize : D.card = 171) (csize : C.card = 153)
    (hd : ∀ x ∈ D, (P.filter fun p => x ∈ r p).card = 3)
    (hsub : ∀ p ∈ P, r p ⊆ D)
    (part : ∀ p ∈ P, ∃ L ⊆ C, (↑L : Set ℕ).PairwiseDisjoint r ∧
      L.biUnion r ⊆ r p ∧ r p \ L.biUnion r ⊆ Z)
    (hr : robust D ((P ∪ C).image r) id) :
    (C.filter fun i => r i ⊆ Z).card + 18 ≤ Z.card := by
  classical
  by_contra! many
  let S := C.filter (fun i => r i ⊆ Z)
  let K := Z.image (fun x => ({x} : PtSet)) ∪ (C \ S).image r
  have hs : S ⊆ C := filter_subset _ _
  have bound : K.card ≤ 170 := by
    have h := (card_union_le _ _).trans
      (Nat.add_le_add (card_image_le (s:=Z) (f:=fun x => ({x} : PtSet)))
        (card_image_le (s:=C \ S) (f:=r)))
    apply h.trans
    have := card_sdiff_add_card_eq_card hs
    change Z.card < S.card + 18 at many
    omega
  obtain ⟨d,ne,hk⟩ := null_exists dsize K bound
  have partZero {U : PtSet} (hu : U ⊆ Z) : raw U d = 0 := by
    refine sum_eq_zero fun x hx => ?_
    have e := hk {x} (mem_union_left _ (mem_image_of_mem (fun t => ({t} : PtSet)) (hu hx)))
    simpa only [raw,sum_singleton] using e
  have child (i) (hi : i ∈ C) : raw (r i) d = 0 := by
    by_cases h : i ∈ S
    · exact partZero (mem_filter.mp h).2
    exact hk _ (mem_union_right _ (mem_image_of_mem r (mem_sdiff.mpr ⟨hi,h⟩)))
  have parent (p) (hp : p ∈ P) : raw (r p) d = 0 := by
    obtain ⟨L,hl,dis,sub,rem⟩ := part p hp
    have u := partZero rem
    unfold raw at u
    rw [sum_sdiff_eq_sub sub, sum_biUnion dis,
      show (∑ i ∈ L, ∑ x ∈ r i, d x) = 0 from sum_eq_zero fun i hi => child i (hl hi), sub_zero] at u
    exact u
  have total := zeroTotal hd hsub parent
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < C.card by omega)
  apply collide hr dsize (mem_image_of_mem r (mem_union_right P hi))
      (m:=fun _ => 1) (fun _ _ => one_pos) ne
  intro U hu
  obtain ⟨j,hj,rfl⟩ := mem_image.mp (mem_of_mem_erase hu)
  have h : raw (r j) d = 0 := (mem_union.mp hj).elim (parent j) (child j)
  right
  change raw D d - 2 * raw (r j) d = 0
  rw [total,h];ring
end JDSix
end

noncomputable section
namespace JDSix
open Finset PhaseRows JG11
def D := range 171
def idx (p : ℕ) := (rowset.filter (fun q => q < p)).card
def label (i x : ℕ) : K := if x ∈ (RGTwo.stripe i).image idx then 1 else 0
def clear (U : Finset ℕ) := ∀ i, ∑ x ∈ U, label i x = 0
def Z := (RGTwo.Z.image JR11Code.q).image idx

lemma sizeZ : Z.card ≤ 48 :=
  card_image_le.trans (card_image_le.trans (show RGTwo.Z.card ≤ 48 by decide +kernel))
lemma sizeQ : rowset.card = 171 := by
  rw [← JR11Code.imageQ,card_image_of_injOn JR11Code.distinct]
  exact card_range _
lemma idxMono {p q : ℕ} (hp : p ∈ rowset) (h : p < q) : idx p < idx q := by
  apply card_lt_card
  refine ⟨fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, lt_trans (mem_filter.mp hx).2 h⟩,?_⟩
  exact fun e => (lt_irrefl p) (mem_filter.mp (e (mem_filter.mpr ⟨hp,h⟩))).2
lemma idxInj : Set.InjOn idx (↑rowset : Set ℕ) := by
  intro p hp q hq e
  rcases lt_trichotomy p q with h|h|h
  · exact ((idxMono hp h).ne e).elim
  · exact h
  · exact ((idxMono hq h).ne e.symm).elim
lemma idxOnto : rowset.image idx = D := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    apply mem_range.mpr
    rw [← sizeQ]
    exact card_lt_card ⟨filter_subset _ _,fun h => (lt_irrefl p) (mem_filter.mp (h hp)).2⟩
  rw [card_image_of_injOn idxInj,sizeQ,D,card_range]
lemma idxLabel {p : ℕ} (hp : p ∈ rowset) (i : ℕ) :
    label i (idx p) = if p ∈ RGTwo.stripe i then 1 else 0 := by
  have e : idx p ∈ (RGTwo.stripe i).image idx ↔ p ∈ RGTwo.stripe i := by
    refine ⟨fun h => ?_,mem_image_of_mem _⟩
    obtain ⟨q,hq,e⟩ := mem_image.mp h
    rwa [← idxInj (RGTwo.stripeSub i hq) hp e]
  simp only [label, e]
lemma singletonZ {x} (hx : x ∈ D) (h : clear {x}) : x ∈ Z := by
  rw [← idxOnto,← JR11Code.imageQ,image_image] at hx
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  have pq : JR11Code.q p ∈ rowset := JR11Code.imageQ ▸ mem_image_of_mem _ hp
  have c : RGTwo.code p = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    have hh := h i
    rw [sum_singleton,Function.comp_apply,idxLabel pq] at hh
    by_cases h1 : (RGTwo.code p).testBit i = true
    · have hy := mem_image_of_mem JR11Code.q (mem_filter.mpr ⟨hp,h1⟩ :
        p ∈ JR11Code.D.filter fun p => (RGTwo.code p).testBit i = true)
      rw [ite_eq_left (show JR11Code.q p ∈ RGTwo.stripe i from hy)] at hh
      exact (one_ne_zero hh).elim
    simp [h1]
  have z : p ∈ RGTwo.Z := mem_filter.mpr ⟨hp,c⟩
  rw [Function.comp_apply]
  exact mem_image_of_mem idx (mem_image_of_mem JR11Code.q z)
def cut (s : Finset ℕ) := rowset.filter fun p => Odd (∑ k ∈ s, bit p k)
lemma realizable {s U : Finset ℕ} (hs : s ⊆ range 169)
    (h : (cut s).image idx = U ∨ (cut s).image idx = D \ U) (hu : U ⊆ D) : clear U := by
  have sub : cut s ⊆ rowset := filter_subset _ _
  have aux (i : ℕ) (V : Finset ℕ) (hv : V ⊆ rowset) :
      ∑ x ∈ V.image idx, label i x = ((RGTwo.stripe i ∩ V).card : K) := by
    rw [sum_image (idxInj.mono hv)]
    trans ∑ x ∈ V, if x ∈ RGTwo.stripe i then (1:K) else 0
    · exact sum_congr rfl fun p hp => idxLabel (hv hp) i
    rw [sum_boole, show V.filter (fun p => p ∈ RGTwo.stripe i) = RGTwo.stripe i ∩ V
      from by ext; simp [and_comm]]
  intro i
  have hz := aux i (cut s) sub
  rw [RGTwo.nullCut (u:=cut s) hs (Or.inl rfl) i] at hz
  rcases h with h|h
  · rwa [h] at hz
  have e := aux i rowset (Subset.rfl)
  rw [idxOnto,inter_eq_left.mpr (RGTwo.stripeSub i)] at e
  have ev := (RGTwo.stripeEven i)
  rw [even_iff_two_dvd] at ev
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr ev] at e
  rw [h,sum_sdiff_eq_sub hu,e,zero_sub] at hz
  exact neg_eq_zero.mp hz
end JDSix
end

noncomputable section
namespace JDSix
open Finset
lemma holes_clear {r : ℕ → PtSet} {p : ℕ} {L : PtSet} (hp : clear (r p)) (hd : r p ⊆ D)
    (hs : L.biUnion r ⊆ r p) (dis : (↑L : Set ℕ).PairwiseDisjoint r)
    (hc : ∀ i∈L, clear (r i)) (single : (r p \ L.biUnion r).card = 1) :
    r p \ L.biUnion r ⊆ Z := by
  obtain ⟨x,hx⟩ := card_eq_one.mp single
  have h : clear (r p \ L.biUnion r) := by
    intro k
    rw [sum_sdiff_eq_sub hs,hp k,sum_biUnion dis,
      sum_eq_zero (s:=L) (fun i hi => hc i hi k),sub_zero]
  have sub : r p \ L.biUnion r ⊆ D := sdiff_subset.trans hd
  rw [hx] at h sub ⊢
  exact singleton_subset_iff.mpr (singletonZ (singleton_subset_iff.mp sub) h)
def P := range 28
def C := Ico 28 181
def I := range 181

lemma signFormula {U : PtSet} (h : U ⊆ D) (w : Signal) :
    (∑ x ∈ D, if x ∈ U then -w x else w x) = lin D U w := by
  have h' : D.filter (fun x => x ∈ U) = U := by
    ext x; exact ⟨fun a => (mem_filter.mp a).2,fun a => mem_filter.mpr ⟨h a,a⟩⟩
  unfold lin
  conv_rhs => rw [← h',sum_filter,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  split <;> ring

end JDSix
end

noncomputable section
namespace JDSix
open Finset
variable {D U : PtSet} {H : Finset PtSet} {A : PtSet → PtSet}
def separates (U : PtSet) (a b c : ℕ) :=
  (a ∈ U ∧ b ∉ U ∧ c ∉ U) ∨ (a ∉ U ∧ b ∈ U ∧ c ∈ U)

def signal (a b c : ℕ) (r s : ℝ) : Signal := fun i =>
  (if i = a then r else 0) + (if i = b then s else 0) + (if i = c then 2 else 0)

lemma signal_good {a b c : ℕ} (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    pos D (signal a b c r s) := by
  constructor
  · intro i _
    unfold signal
    split_ifs <;> positivity
  · have hu : ({a,b,c} : PtSet) ⊆ D.filter (fun x => 0 < signal a b c r s x) := by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rw [mem_filter]
      rcases hi with rfl|rfl|rfl <;>
        simp [signal,ha,hb,hc,ab,ac,bc,Ne.symm ab,Ne.symm ac,Ne.symm bc,hr,hs]
    have hz : ({a,b,c} : PtSet).card = 3 := by simp [ab,ac,bc]
    exact hz.ge.trans (card_le_card hu)

lemma needs_sep (hr : robust D H A) {a b c : ℕ} (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) {e : PtSet} (he : e ∈ H) :
    ∃ s ∈ H.erase e, separates (A s) a b c := by
  by_contra! h
  have g1 := signal_good ha hb hc ab ac bc (r:=3) (s:=3) (by norm_num) (by norm_num)
  have g2 := signal_good ha hb hc ab ac bc (r:=1) (s:=5) (by norm_num) (by norm_num)
  have equal (s) (hs : s ∈ H.erase e) :
      lin D (A s) (signal a b c 3 3)^2 = lin D (A s) (signal a b c 1 5)^2 := by
    have hn := h s hs
    by_cases x : a ∈ A s <;> by_cases y : b ∈ A s <;> by_cases z : c ∈ A s <;>
      simp [separates,x,y,z] at hn
    all_goals norm_num [lin,signal,sum_add_distrib,x,y,z,ha,hb,hc]
  have hm := hr e he _ _ g1 g2 equal a ha
  norm_num [signal,ab,ac] at hm
end JDSix
end

noncomputable section
namespace JDSix
open Finset
def kids (p : ℕ) := C.filter (fun i => i % 28 = p)

structure Design where
  r : ℕ → PtSet
  sub : ∀ i ∈ I, r i ⊆ D
  hd : ∀ x ∈ D, (P.filter fun i => x ∈ r i).card = 3
  ch : ∀ i ∈ C, r i ⊆ r (i % 28) ∧ (if i < 3*28 then (r i).card = 2 else 3 ≤ (r i).card ∧ (r i).card ≤ 5)
  dis : ∀ i∈C,∀ j∈C,i ≠ j → i % 28 = j % 28 → Disjoint (r i) (r j)
  hole : ∀ p∈P, (r p \ ((kids p).biUnion r)).card = 1
  kfree : ∀ W ∈ P.powersetCard 4, ∃ i ∈ W, ∃ j ∈ W, i ≠ j ∧ Disjoint (r i) (r j)
  clearRow : ∀ i∈I, clear (r i)
  ok : robust D (I.image r) id

lemma pi : P ⊆ I := fun i h => mem_range.mpr (lt_trans (mem_range.mp h) (by decide))
lemma ci : C ⊆ I := fun _i h => mem_range.mpr (mem_Ico.mp h).2
lemma ki {p : ℕ} : kids p ⊆ C := filter_subset _ _
lemma pc {i : ℕ} (_h : i ∈ C) : i % 28 ∈ P := mem_range.mpr (Nat.mod_lt _ (by decide))
lemma ck {i : ℕ} (h : i ∈ C) : i ∈ kids (i % 28) := mem_filter.mpr ⟨h,rfl⟩
lemma twoPick {S : PtSet} (a : ℕ) (h : 2 ≤ S.card) : ∃ b∈S, a ≠ b := by
  by_contra! g
  have e : S ⊆ {a} := fun b hb => mem_singleton.mpr (g b hb).symm
  have := card_le_card e
  rw [card_singleton] at this
  omega
lemma outside {S T : PtSet} (h : T.card < S.card) : ∃ x∈S, x ∉ T := by
  by_contra! hn
  exact (not_le_of_gt h) (card_le_card (show S ⊆ T from hn))
namespace Design
variable (F : Design) {p q t i j a b c : ℕ}
def miss (p a : ℕ) := a ∈ F.r p ∧ ∀ i∈kids p, a ∉ F.r i
def hits (p a b : ℕ) := ∀ i∈kids p, a ∈ F.r i → b ∈ F.r i
def together (p a b : ℕ) := ∃ i∈kids p, a ∈ F.r i ∧ b ∈ F.r i
lemma childSub (hi : i ∈ kids p) : F.r i ⊆ F.r p := by
  rw [← (mem_filter.mp hi).2]; exact (F.ch i (ki hi)).1
lemma sizes (hi : i ∈ C) : 2 ≤ (F.r i).card ∧ (F.r i).card ≤ 5 := by
  have h := (F.ch i hi).2
  split at h <;> omega
lemma uniq (hi : i ∈ kids p) (hj : j ∈ kids p) (ha : a ∈ F.r i) (hb : a ∈ F.r j) : i = j := by
  by_contra n
  exact disjoint_left.mp (F.dis i (ki hi) j (ki hj) n
    ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)) ha hb
lemma linked (hi : i ∈ kids p) (ha : a ∈ F.r i) (hb : b ∈ F.r i) : F.hits p a b := by
  intro j hj hj'
  rwa [F.uniq hj hi hj' ha]
lemma misses (ha : F.miss p a) (b : ℕ) : F.hits p a b :=
  fun i hi h => (ha.2 i hi h).elim
lemma disjointKids (p : ℕ) : (↑(kids p) : Set ℕ).PairwiseDisjoint F.r :=
  fun i hi j hj n => F.dis i (ki hi) j (ki hj) n ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
lemma unionSub (p : ℕ) : (kids p).biUnion F.r ⊆ F.r p := by
  intro x hx
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
  exact F.childSub hi hx
lemma big (hp : p ∈ P) : 14 ≤ (F.r p).card := by
  have pp : p < 28 := mem_range.mp hp
  have pair : ({p+28,p+56,p+84,p+112,p+140} : PtSet) ⊆ kids p := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    simp only [kids,C,mem_filter,mem_Ico]
    omega
  have h1 := card_le_card (biUnion_subset_biUnion_of_subset_left F.r pair)
  rw [card_biUnion (fun _i hi _j hj n => F.disjointKids p (pair hi) (pair hj) n)] at h1
  have aux (i) (hi : i ∈ ({p+28,p+56,p+84,p+112,p+140} : PtSet)) :
      (if i < 84 then 2 else 3) ≤ (F.r i).card := by
    have z := (F.ch i (ki (pair hi))).2
    split at z <;> split <;> omega
  have bound := (sum_le_sum aux).trans h1
  simp [show p + 28 < 84 by omega, show p + 56 < 84 by omega,
    show ¬p + 84 < 84 by omega,show ¬p + 112 < 84 by omega,show ¬p + 140 < 84 by omega] at bound
  have e := card_sdiff_add_card_eq_card (F.unionSub p)
  rw [F.hole p hp] at e
  omega
lemma shield (p a : ℕ) : ∃ S : PtSet, S.card ≤ 5 ∧ ∀ i∈kids p, a ∈ F.r i → F.r i ⊆ S := by
  by_cases h : ∃ i∈kids p, a ∈ F.r i
  · obtain ⟨i,hi,ha⟩ := h
    refine ⟨F.r i,(F.sizes (ki hi)).2,fun j hj h' => ?_⟩
    rw [F.uniq hj hi h' ha]
  push Not at h
  exact ⟨∅,by simp,fun i hi h' => (h i hi h').elim⟩
end Design
end JDSix
end

noncomputable section
namespace JDSix.Design
open Finset
variable (F : Design) {p q t s a b c i j : ℕ}
structure Hub (F : Design) (a p q t : ℕ) : Prop where
  pm : p ∈ P
  qm : q ∈ P
  tm : t ∈ P
  pq : p ≠ q
  pt : p ≠ t
  qt : q ≠ t
  ap : a ∈ F.r p
  aq : a ∈ F.r q
  at' : a ∈ F.r t
lemma third (hp : p ∈ P) (hq : q ∈ P) (pq : p ≠ q) (ap : a ∈ F.r p) (aq : a ∈ F.r q) :
    ∃ t, Hub F a p q t := by
  have h := F.hd a (F.sub p (pi hp) ap)
  have l : ({p,q} : PtSet).card < (P.filter fun i => a ∈ F.r i).card := by
    rw [h];simp [pq]
  obtain ⟨t,ht,n⟩ := outside l
  simp only [mem_insert,mem_singleton,not_or] at n
  exact ⟨t,hp,hq,(mem_filter.mp ht).1,pq,Ne.symm n.1,Ne.symm n.2,ap,aq,(mem_filter.mp ht).2⟩
lemma fourth (hp : p ∈ P) (hq : q ∈ P) (ht : t ∈ P) (hs : s ∈ P)
    (pq : p ≠ q) (pt : p ≠ t) (qt : q ≠ t)
    (hpq : ¬ Disjoint (F.r p) (F.r q)) (hpt : ¬ Disjoint (F.r p) (F.r t))
    (hqt : ¬ Disjoint (F.r q) (F.r t)) (hps : ¬ Disjoint (F.r p) (F.r s))
    (hqs : ¬ Disjoint (F.r q) (F.r s)) (hts : ¬ Disjoint (F.r t) (F.r s)) :
    s = p ∨ s = q ∨ s = t := by
  by_contra! n
  have mem : ({p,q,t,s} : PtSet) ∈ P.powersetCard 4 := by
    rw [mem_powersetCard]
    refine ⟨?_,?_⟩
    · intro i hi; simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl|rfl|rfl <;> assumption
    simp [pq,pt,qt,n.1.symm,n.2.1.symm,n.2.2.symm]
  obtain ⟨u,hu,v,hv,ne,dis⟩ := F.kfree _ mem
  have d' := dis.symm
  simp only [mem_insert,mem_singleton] at hu hv
  rcases hu with rfl|rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl|rfl <;> contradiction
lemma meet {A B : PtSet} (ha : a ∈ A) (hb : a ∈ B) : ¬ Disjoint A B :=
  fun h => disjoint_left.mp h ha hb
variable {F}
lemma Hub.flip (h : Hub F a p q t) : Hub F a q p t :=
  ⟨h.qm,h.pm,h.tm,h.pq.symm,h.qt,h.pt,h.aq,h.ap,h.at'⟩
lemma Hub.turn (h : Hub F a p q t) : Hub F a q t p :=
  ⟨h.qm,h.tm,h.pm,h.qt,h.pq.symm,h.pt.symm,h.aq,h.at',h.ap⟩
lemma Hub.limit (h : Hub F a p q t) (hs : s ∈ P) (m : a ∈ F.r s) :
    s = p ∨ s = q ∨ s = t :=
  F.fourth h.pm h.qm h.tm hs h.pq h.pt h.qt (meet h.ap h.aq) (meet h.ap h.at')
    (meet h.aq h.at') (meet h.ap m) (meet h.aq m) (meet h.at' m)
lemma Hub.close (h : Hub F a p q t) (hs : s ∈ P) (bp : b ∈ F.r p) (bq : b ∈ F.r q)
    (ct : c ∈ F.r t) (bs : b ∈ F.r s) (cs : c ∈ F.r s) : s = p ∨ s = q ∨ s = t :=
  F.fourth h.pm h.qm h.tm hs h.pq h.pt h.qt (meet h.ap h.aq) (meet h.ap h.at')
    (meet h.aq h.at') (meet bp bs) (meet bq bs) (meet ct cs)
end JDSix.Design
end

noncomputable section
namespace JDSix.Design
open Finset
variable {F : Design} {p q t s a b c i j : ℕ}
lemma parts (hi : i ∈ I) : i ∈ P ∨ i ∈ C := by
  have h : i < 181 := mem_range.mp hi
  by_cases u : i < 28
  · exact Or.inl (mem_range.mpr u)
  exact Or.inr (mem_Ico.mpr ⟨Nat.le_of_not_gt u,h⟩)
lemma Hub.back (h : Hub F a p q t) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (bp : b ∈ F.r p) (ct : c ∈ F.r t)
    (ph : F.hits p a b) (th : F.hits t a c) (qcase : b ∈ F.r q ∨ F.miss q a) :
    ∃ i∈I, a ∉ F.r i ∧ b ∈ F.r i ∧ c ∈ F.r i := by
  have ex : ∃ e ∈ I.image F.r, ∀ i∈I, a ∈ F.r i → b ∉ F.r i → c ∉ F.r i → F.r i = e := by
    have g : ∃ e ∈ I.image F.r,
        (b ∉ F.r q → F.r q = e) ∧ (∀ i ∈ kids q, a ∈ F.r i → F.r i = e) := by
      by_cases m : ∃ i∈kids q, a ∈ F.r i
      · obtain ⟨i,hi,ha⟩ := m
        refine ⟨F.r i,mem_image_of_mem _ (ci (ki hi)),fun n => ?_,fun j hj h' => congrArg F.r (F.uniq hj hi h' ha)⟩
        exact (qcase.elim n (fun u => u.2 i hi ha)).elim
      push Not at m
      exact ⟨F.r q,mem_image_of_mem _ (pi h.qm),fun _ => rfl,fun j hj hj' => (m j hj hj').elim⟩
    obtain ⟨e,he,h1,h2⟩ := g
    refine ⟨e,he,?_⟩
    intro i hi ai bi ci'
    rcases parts hi with hp|hc
    · rcases h.limit hp ai with rfl|rfl|rfl
      · exact (bi bp).elim
      · exact h1 bi
      · exact (ci' ct).elim
    have hi' := ck hc
    rcases h.limit (pc hc) (F.childSub hi' ai) with l|l|l <;> rw [l] at hi'
    · exact (bi (ph i hi' ai)).elim
    · exact h2 i hi' ai
    · exact (ci' (th i hi' ai)).elim
  obtain ⟨e,he,uniq⟩ := ex
  obtain ⟨U,hU,g⟩ := needs_sep F.ok (F.sub p (pi h.pm) h.ap)
    (F.sub p (pi h.pm) bp) (F.sub t (pi h.tm) ct) ab ac bc he
  obtain ⟨n,m⟩ := mem_erase.mp hU
  obtain ⟨i,hi,rfl⟩ := mem_image.mp m
  rcases g with ⟨a1,b1,c1⟩|l
  · exact (n (uniq i hi a1 b1 c1)).elim
  exact ⟨i,hi,l⟩

def Both (F : Design) (p a b c : ℕ) : Prop :=
  ∃ i ∈ kids p, a ∉ F.r i ∧ b ∈ F.r i ∧ c ∈ F.r i
lemma blocked (hit : F.hits p b a) : ¬ Both F p a b c := by
  rintro ⟨i,hi,n,u,_⟩
  exact n (hit i hi u)
lemma blocked' (hit : F.hits p c a) : ¬ Both F p a b c := by
  rintro ⟨i,hi,n,_,u⟩
  exact n (hit i hi u)
lemma Hub.force (h : Hub F a p q t) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (bp : b ∈ F.r p) (bq : b ∈ F.r q) (ct : c ∈ F.r t)
    (ph : F.hits p a b) (th : F.hits t a c) :
    Both F p a b c ∨ Both F q a b c ∨ Both F t a b c := by
  obtain ⟨i,hi,na,bi,ci'⟩ := h.back ab ac bc bp ct ph th (Or.inl bq)
  rcases parts hi with hp|hc
  · rcases h.close hp bp bq ct bi ci' with l|l|l
    · exact (na (l.symm ▸ h.ap)).elim
    · exact (na (l.symm ▸ h.aq)).elim
    · exact (na (l.symm ▸ h.at')).elim
  have hi' := ck hc
  rcases h.close (pc hc) bp bq ct (F.childSub hi' bi) (F.childSub hi' ci') with l|l|l <;> rw [l] at hi'
  · exact Or.inl ⟨i,hi',na,bi,ci'⟩
  · exact Or.inr (Or.inl ⟨i,hi',na,bi,ci'⟩)
  · exact Or.inr (Or.inr ⟨i,hi',na,bi,ci'⟩)
end JDSix.Design
end

noncomputable section
namespace JDSix.Design
open Finset
variable {F : Design} {p q t s a b c i j : ℕ}
lemma Hub.noMiss (h : Hub F a p q t) (ab : a ≠ b) (hi : i ∈ kids p)
    (ai : a ∈ F.r i) (bi : b ∈ F.r i) (bq : b ∈ F.r q) : ¬ F.miss t a := by
  intro m
  obtain ⟨S,bs,hS⟩ := F.shield q b
  obtain ⟨T,bt,hT⟩ := F.shield t b
  have u := card_union_le S T
  have v := card_insert_le a (S ∪ T)
  have w := card_insert_le b (insert a (S ∪ T))
  have big := F.big h.tm
  obtain ⟨c,ct,n⟩ := outside (show (insert b (insert a (S ∪ T))).card < (F.r t).card by omega)
  simp only [mem_insert,mem_union,not_or] at n
  rcases h.force ab (Ne.symm n.2.1) (Ne.symm n.1) (F.childSub hi bi) bq ct
      (F.linked hi ai bi) (F.misses m c) with e|⟨j,hj,_,bj,cj⟩|⟨j,hj,_,bj,cj⟩
  · exact blocked (F.linked hi bi ai) e
  · exact n.2.2.1 (hS j hj bj cj)
  · exact n.2.2.2 (hT j hj bj cj)
lemma Hub.noOutside (h : Hub F a p q t) (ab : a ≠ b) (hi : i ∈ kids p)
    (ai : a ∈ F.r i) (bi : b ∈ F.r i) (bq : b ∈ F.r q) :
    F.r i ⊆ F.r q := by
  intro x xi
  by_contra nx
  have ax : a ≠ x := by rintro rfl; exact nx h.aq
  have flip : Hub F a t q p := h.turn.flip
  have aux (j) (hj : j ∈ kids t) (aj : a ∈ F.r j)
      (y) (ay : a ≠ y) (yj : y ∈ F.r j) (yq : y ∈ F.r q) : False := by
    have yx : y ≠ x := by rintro rfl; exact nx yq
    rcases flip.force ay ax yx (F.childSub hj yj) yq (F.childSub hi xi)
        (F.linked hj aj yj) (F.linked hi ai xi) with e|⟨k,hk,_,_,xk⟩|e
    · exact blocked (F.linked hj yj aj) e
    · exact nx (F.childSub hk xk)
    · exact blocked' (F.linked hi xi ai) e
  have m := h.noMiss ab hi ai bi bq
  unfold miss at m
  obtain ⟨j,hj,aj⟩ : ∃ j∈kids t, a ∈ F.r j := by
    by_contra! g
    exact m ⟨h.at',g⟩
  obtain ⟨c,cj,ac⟩ := twoPick a (F.sizes (ki hj)).1
  have bc : b ≠ c := by rintro rfl; exact aux j hj aj b ab cj bq
  rcases h.force ab ac bc (F.childSub hi bi) bq (F.childSub hj cj)
      (F.linked hi ai bi) (F.linked hj aj cj) with e|⟨k,hk,_,_,ck'⟩|e
  · exact blocked (F.linked hi bi ai) e
  · exact aux j hj aj c ac cj (F.childSub hk ck')
  · exact blocked' (F.linked hj cj aj) e
end JDSix.Design
end

noncomputable section
namespace JDSix.Design
open Finset
variable {F : Design} {p q t s a b c i j : ℕ}
lemma Hub.witness (h : Hub F a p q t) (m : F.miss q a) (hi : i ∈ kids p)
    (ai : a ∈ F.r i) (bi : b ∈ F.r i) (ab : a ≠ b)
    (ct : c ∈ F.r t) (ac : a ≠ c) (tc : F.hits t a c) :
    ∃ s∈P, p ≠ s ∧ t ≠ s ∧ b ∈ F.r s ∧ c ∈ F.r s ∧
      (s = q → Both F q a b c ∧ c ∉ F.r p) := by
  have h' : Hub F a p t q := h.turn.turn.flip
  have nb : b ∉ F.r t := fun z => h'.noMiss ab hi ai bi z m
  have neq : b ≠ c := by rintro rfl;exact nb ct
  obtain ⟨j,hj,n,u,v⟩ := h.back ab ac neq (F.childSub hi bi) ct
    (F.linked hi ai bi) tc (Or.inr m)
  rcases parts hj with jp|jc
  · refine ⟨j,jp,?_,?_,u,v,?_⟩
    · rintro rfl;exact n h.ap
    · rintro rfl;exact n h.at'
    · rintro rfl;exact (n h.aq).elim
  have k := ck jc
  refine ⟨j % 28,pc jc,?_,?_,F.childSub k u,F.childSub k v,?_⟩
  · intro eq
    rw [← eq] at k
    exact n (F.linked hi bi ai j k u)
  · intro eq
    rw [← eq] at k
    exact nb (F.childSub k u)
  intro eq
  rw [eq] at k
  refine ⟨⟨j,k,n,u,v⟩,?_⟩
  have bq := F.childSub k u
  have nt := h.noMiss ab hi ai bi bq
  obtain ⟨l,hl,al⟩ : ∃ l∈kids t, a ∈ F.r l := by
    by_contra! g
    exact nt ⟨h.at',g⟩
  intro cp
  exact h.turn.turn.noMiss ac hl al (tc l hl al) cp m

lemma Hub.onlyOne (h : Hub F a p q t) (m : F.miss q a)
    (hi : i ∈ kids p) (ai : a ∈ F.r i) {b' : ℕ}
    (bi : b ∈ F.r i) (ab : a ≠ b) (bi' : b' ∈ F.r i) (ab' : a ≠ b') : b = b' := by
  by_contra n
  obtain ⟨c,ct,ac,tc⟩ : ∃ c ∈ F.r t, a ≠ c ∧ F.hits t a c := by
    by_cases u : ∃ l∈kids t, a ∈ F.r l
    · obtain ⟨l,hl,al⟩ := u
      obtain ⟨c,cl,ac⟩ := twoPick a (F.sizes (ki hl)).1
      exact ⟨c,F.childSub hl cl,ac,F.linked hl al cl⟩
    push Not at u
    obtain ⟨c,ct,ac⟩ := twoPick a (le_trans (by decide : 2 ≤ 14) (F.big h.tm))
    exact ⟨c,ct,ac,F.misses ⟨h.at',u⟩ c⟩
  obtain ⟨s,hs,ps,ts,bs,cs,k⟩ := h.witness m hi ai bi ab ct ac tc
  obtain ⟨s',hs',ps',ts',bs',cs',k'⟩ := h.witness m hi ai bi' ab' ct ac tc
  have eq : s' = s :=
    ((F.fourth h.pm h.tm hs hs' h.pt ps ts (meet h.ap h.at') (meet (F.childSub hi bi) bs)
      (meet ct cs) (meet (F.childSub hi bi') bs') (meet ct cs') (meet cs cs')).resolve_left
        ps'.symm).resolve_left ts'.symm
  subst s'
  obtain ⟨t',g⟩ := F.third h.pm hs ps (F.childSub hi bi) bs
  have as' : a ∈ F.r s := g.noOutside n hi bi bi' bs' ai
  have sq : s = q := ((h.limit hs as').resolve_left ps.symm).resolve_right ts.symm
  obtain ⟨⟨j,hj,_,bj,cj⟩,cp⟩ := k sq
  obtain ⟨⟨l,hl,_,bl,cl⟩,_⟩ := k' sq
  have eq' := F.uniq hj hl cj cl
  subst l
  obtain ⟨u,g'⟩ := F.third h.qm h.pm h.pq.symm (F.childSub hj bj) (F.childSub hi bi)
  exact cp (g'.noOutside n hj bj bl (F.childSub hi bi') cj)

lemma Hub.pair (h : Hub F a p q t) (m : F.miss q a)
    (hi : i ∈ kids p) (ai : a ∈ F.r i) : (F.r i).card = 2 := by
  obtain ⟨b,bi,ab⟩ := twoPick a (F.sizes (ki hi)).1
  have eq : F.r i = {a,b} := by
    ext x
    simp only [mem_insert,mem_singleton]
    constructor
    · intro xi
      by_cases ax : a = x
      · exact Or.inl ax.symm
      exact Or.inr (h.onlyOne m hi ai xi ax bi ab)
    rintro (rfl|rfl) <;> assumption
  rw [eq];simp [ab]
end JDSix.Design
end

noncomputable section
namespace JDSix.Design
open Finset
variable (F : Design)
def rest (p : ℕ) := F.r p \ (kids p).biUnion F.r
def H := P.biUnion F.rest
lemma restSub (p : ℕ) (hp : p ∈ P) : F.rest p ⊆ F.H := fun _ h => mem_biUnion.mpr ⟨p,hp,h⟩
lemma Hsub : F.H ⊆ D := by
  intro x hx
  obtain ⟨p,hp,hx⟩ := mem_biUnion.mp hx
  exact F.sub p (pi hp) (mem_sdiff.mp hx).1
lemma HZ : F.H ⊆ Z := by
  intro x hx
  obtain ⟨p,hp,hx⟩ := mem_biUnion.mp hx
  exact holes_clear (F.clearRow p (pi hp)) (F.sub p (pi hp)) (F.unionSub p)
    (F.disjointKids p) (fun i hi => F.clearRow i (ci (ki hi))) (F.hole p hp) hx
lemma Hpair {i x : ℕ} (hi : i ∈ C) (hx : x ∈ F.H) (xi : x ∈ F.r i) :
    (F.r i).card = 2 ∧ F.r i ⊆ Z := by
  obtain ⟨q,hq,u⟩ := mem_biUnion.mp hx
  obtain ⟨xq,n⟩ := mem_sdiff.mp u
  have m : F.miss q x := ⟨xq,fun j hj xj => n (mem_biUnion.mpr ⟨j,hj,xj⟩)⟩
  have pq : i % 28 ≠ q := by
    intro he
    exact m.2 i (mem_filter.mpr ⟨hi,he⟩) xi
  obtain ⟨t,h⟩ := F.third (pc hi) hq pq (F.childSub (ck hi) xi) xq
  have sz := h.pair m (ck hi) xi
  refine ⟨sz,?_⟩
  have hx' : clear {x} := by
    obtain ⟨y,e⟩ := card_eq_one.mp (F.hole q hq)
    have hxy : x = y := mem_singleton.mp (e ▸ (show x ∈ F.r q \ (kids q).biUnion F.r from u))
    rw [hxy,← e]
    intro k
    rw [sum_sdiff_eq_sub (F.unionSub q),F.clearRow q (pi hq) k,sum_biUnion (F.disjointKids q),
      sum_eq_zero (s:=kids q) (fun j hj => F.clearRow j (ci (ki hj)) k),sub_zero]
  have one : ((F.r i) \ {x}).card = 1 := by
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr xi),sz,card_singleton]
  have small : F.r i \ {x} ⊆ Z := by
    obtain ⟨y,e⟩ := card_eq_one.mp one
    have uy : {y} ⊆ D := by rw [← e]; exact sdiff_subset.trans (F.sub i (ci hi))
    have hy : clear {y} := by
      rw [← e]
      intro k
      rw [sum_sdiff_eq_sub (singleton_subset_iff.mpr xi),F.clearRow i (ci hi) k,hx' k,sub_zero]
    rw [e]
    exact singleton_subset_iff.mpr (singletonZ (singleton_subset_iff.mp uy) hy)
  intro y yi
  by_cases e : y = x
  · rw [e];exact F.HZ (F.restSub q hq u)
  exact small (mem_sdiff.mpr ⟨yi,fun z => e (mem_singleton.mp z)⟩)
lemma cap {T : PtSet} (ht : F.H ⊆ T) :
    (C.filter fun i => F.r i ⊆ T).card + 18 ≤ T.card := by
  have eq : P ∪ C = I := by ext i; simp only [P,C,I,mem_range,mem_union,mem_Ico];omega
  exact generalized (P:=P) (by rw [D,card_range]) (by rw [C,Nat.card_Ico])
    F.hd (fun p hp => F.sub p (pi hp))
    (fun p hp => ⟨kids p,ki,F.disjointKids p,F.unionSub p,(F.restSub p hp).trans ht⟩)
    (by rw [eq];exact F.ok)

lemma countEq : (∑ i∈C, ((F.r i) ∩ F.H).card) + 28 = 3 * F.H.card := by
  have a : ∑ p ∈ P, ((F.r p) ∩ F.H).card = 3 * F.H.card := by
    calc
      _ = ∑ p∈P, ∑ x ∈ F.H, if x ∈ F.r p then 1 else 0 := by
        apply sum_congr rfl
        intro p _
        rw [sum_boole,Nat.cast_id,show F.H.filter (fun x => x ∈ F.r p) = F.r p ∩ F.H from by ext; simp [and_comm]]
      _ = _ := by
        rw [sum_comm]
        simp only [sum_boole,Nat.cast_id]
        rw [sum_congr (s₂:=F.H) (g:=fun _ => 3) rfl (fun x hx => F.hd x (F.Hsub hx))]
        simp [mul_comm]
  have b (p) (hp : p ∈ P) :
      ((F.r p) ∩ F.H).card = (∑ i∈kids p, ((F.r i) ∩ F.H).card) + 1 := by
    have e : ((F.r p) ∩ F.H) \ (kids p).biUnion (fun i => F.r i ∩ F.H) = F.rest p := by
      ext x
      have h := @F.restSub p hp x
      simp only [rest,mem_sdiff,mem_inter,mem_biUnion] at h ⊢
      grind
    have u : (kids p).biUnion (fun i => F.r i ∩ F.H) ⊆ F.r p ∩ F.H := by
      intro x hx
      obtain ⟨i,hi,g⟩ := mem_biUnion.mp hx
      exact mem_inter.mpr ⟨F.childSub hi (mem_inter.mp g).1,(mem_inter.mp g).2⟩
    have v := card_sdiff_add_card_eq_card u
    rw [e,show (F.rest p).card = 1 from F.hole p hp,card_biUnion
      (fun i hi j hj n => Disjoint.mono inter_subset_left inter_subset_left (F.disjointKids p hi hj n)),add_comm] at v
    exact v.symm
  rw [← a,sum_congr rfl b,sum_add_distrib]
  have sumAll : (∑ p∈P, ∑ i∈kids p, ((F.r i) ∩ F.H).card) =
      ∑ i∈C, ((F.r i) ∩ F.H).card := by
    unfold kids
    simp only [sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun i hi => by simp [pc hi]
  rw [sumAll]
  simp [P]
end JDSix.Design
end

noncomputable section
namespace JDSix.Design
open Finset
variable {F : Design} {p q t i j k a b : ℕ}

lemma Hub.threeSame (h : Hub F a p q t) (ab : a ≠ b)
    (hi : i ∈ kids p) (hj : j ∈ kids q) (hk : k ∈ kids t)
    (ai : a ∈ F.r i) (aj : a ∈ F.r j) (ak : a ∈ F.r k)
    (bi : b ∈ F.r i) (bj : b ∈ F.r j) (bk : b ∈ F.r k) : False := by
  have bp := F.childSub hi bi
  have bq := F.childSub hj bj
  have bt := F.childSub hk bk
  have g : Hub F b p q t := ⟨h.pm,h.qm,h.tm,h.pq,h.pt,h.qt,bp,bq,bt⟩
  have aux {x y : ℕ} (u : Hub F x p q t)
      (xi : x ∈ F.r i) (xj : x ∈ F.r j) (xk : x ∈ F.r k)
      (yi : y ∈ F.r i) (yj : y ∈ F.r j) (yk : y ∈ F.r k)
      (l) (hl : l ∈ I) (xl : x ∈ F.r l) : y ∈ F.r l := by
    rcases parts hl with pl|cl
    · rcases u.limit pl xl with rfl|rfl|rfl
      · exact F.childSub hi yi
      · exact F.childSub hj yj
      · exact F.childSub hk yk
    have hl' := ck cl
    rcases u.limit (pc cl) (F.childSub hl' xl) with e|e|e <;> rw [e] at hl'
    · exact F.linked hi xi yi l hl' xl
    · exact F.linked hj xj yj l hl' xl
    · exact F.linked hk xk yk l hl' xl
  obtain ⟨c,hc,hc'⟩ := outside (show ({a,b} : PtSet).card < D.card by simp [D,ab])
  simp only [mem_insert,mem_singleton,not_or] at hc'
  obtain ⟨s,hs,se⟩ := needs_sep F.ok (F.sub p (pi h.pm) h.ap) (F.sub p (pi h.pm) bp)
    hc ab (Ne.symm hc'.1) (Ne.symm hc'.2) (mem_image_of_mem F.r (pi h.pm))
  obtain ⟨l,hl,rfl⟩ := mem_image.mp (mem_of_mem_erase hs)
  exact se.elim (fun v => v.2.1 (aux h ai aj ak bi bj bk l hl v.1))
    (fun v => v.1 (aux g bi bj bk ai aj ak l hl v.2.1))

lemma Hub.uniqueCommon (h : Hub F a p q t)
    (hi : i ∈ kids p) (hj : j ∈ kids q) (hk : k ∈ kids t)
    (ai : a ∈ F.r i) (aj : a ∈ F.r j) (ak : a ∈ F.r k)
    (bi : b ∈ F.r i) (bj : b ∈ F.r j) : a = b := by
  by_contra ab
  have nb := h.threeSame ab hi hj hk ai aj ak bi bj
  obtain ⟨c,ck,ac⟩ := twoPick a (F.sizes (ki hk)).1
  have bc : b ≠ c := fun e => nb (e.symm ▸ ck)
  rcases h.force ab ac bc (F.childSub hi bi) (F.childSub hj bj)
    (F.childSub hk ck) (F.linked hi ai bi) (F.linked hk ak ck) with hp|hq|ht
  · exact blocked (F.linked hi bi ai) hp
  · exact blocked (F.linked hj bj aj) hq
  · exact blocked' (F.linked hk ck ak) ht
end JDSix.Design
end

noncomputable section
namespace JDSix.Design
open Finset
variable {F : Design} {p q t a b c i j k : ℕ}
lemma Hub.noDouble (h : Hub F a p q t) (ab : a ≠ b)
    (hi : i ∈ kids p) (hj : j ∈ kids q)
    (ai : a ∈ F.r i) (aj : a ∈ F.r j)
    (bi : b ∈ F.r i) (bj : b ∈ F.r j) : False := by
  have m := h.noMiss ab hi ai bi (F.childSub hj bj)
  obtain ⟨k,hk,ak⟩ : ∃ k ∈ kids t, a ∈ F.r k := by
    by_contra! g
    exact m ⟨h.at',g⟩
  exact ab (h.uniqueCommon hi hj hk ai aj ak bi bj)

lemma Hub.link (h : Hub F a p q t) (ab : a ≠ b)
    (hi : i ∈ kids p) (ai : a ∈ F.r i) (bi : b ∈ F.r i) (bq : b ∈ F.r q)
    (hk : k ∈ kids t) (ak : a ∈ F.r k) (ck : c ∈ F.r k) (ac : a ≠ c) :
    ∃ j ∈ kids q, b ∈ F.r j ∧ c ∈ F.r j := by
  have bc : b ≠ c := by
    rintro rfl
    exact h.turn.turn.noDouble ab hk hi ak ai ck bi
  rcases h.force ab ac bc (F.childSub hi bi) bq (F.childSub hk ck)
      (F.linked hi ai bi) (F.linked hk ak ck) with e|⟨l,hl,_,bl,cl⟩|e
  · exact (blocked (F.linked hi bi ai) e).elim
  · exact ⟨l,hl,bl,cl⟩
  · exact (blocked' (F.linked hk ck ak) e).elim

lemma thin (F : Design) (hp : p ∈ P) (hq : q ∈ P) (pq : p ≠ q)
    (hi : i ∈ kids p) (big : 3 ≤ (F.r i).card) :
    (F.r i ∩ F.r q).card ≤ 1 := by
  by_contra! gt
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (F.r i ∩ F.r q).card by omega)
  obtain ⟨b,hb,ab⟩ := twoPick a gt
  obtain ⟨ai,aq⟩ := mem_inter.mp ha
  obtain ⟨bi,bq⟩ := mem_inter.mp hb
  obtain ⟨t,h⟩ := F.third hp hq pq (F.childSub hi ai) aq
  have m := h.noMiss ab hi ai bi bq
  obtain ⟨k,hk,ak⟩ : ∃ k ∈ kids t, a ∈ F.r k := by
    by_contra! g; exact m ⟨h.at',g⟩
  obtain ⟨d,dk,ad⟩ := twoPick a (F.sizes (ki hk)).1
  obtain ⟨c,ci',cn⟩ := outside (show ({a,b} : PtSet).card < (F.r i).card by
    rw [show ({a,b} : PtSet).card = 2 by simp [ab]];omega)
  simp only [mem_insert,mem_singleton,not_or] at cn
  have cq := h.noOutside ab hi ai bi bq ci'
  obtain ⟨j,hj,bj,dj⟩ := h.link ab hi ai bi bq hk ak dk ad
  obtain ⟨l,hl,cl,dl⟩ := h.link (Ne.symm cn.1) hi ai ci' cq hk ak dk ad
  have eq := F.uniq hj hl dj dl
  subst l
  obtain ⟨_,g⟩ := F.third hp hq pq (F.childSub hi bi) bq
  exact g.noDouble (Ne.symm cn.2) hi hj bi bj ci' cl

lemma broad (F : Design) (hp : p ∈ P) :
    ∃ i ∈ kids p, 3 ≤ (F.r i).card := by
  have h : p < 28 := mem_range.mp hp
  have hm : p+84 ∈ kids p := by simp only [kids,C,mem_filter,mem_Ico];omega
  refine ⟨_,hm,?_⟩
  have := (F.ch _ (ki hm)).2
  split at this <;> omega
end JDSix.Design
end

noncomputable section
namespace JDSix.Design
open Finset
variable {F : Design} {p q t a b c i j k : ℕ}
lemma avoidParent (F : Design) (hp : p ∈ P) (hq : q ∈ P) (pq : p ≠ q) :
    ∃ i ∈ kids p, 3 ≤ (F.r i).card ∧ 2 ≤ (F.r i \ F.r q).card := by
  obtain ⟨l,hl,big⟩ := F.broad hp
  have h := F.thin hp hq pq hl big
  have u := card_sdiff_add_card_eq_card (show F.r l ∩ F.r q ⊆ F.r l from inter_subset_left)
  rw [show F.r l \ (F.r l ∩ F.r q) = F.r l \ F.r q by ext;simp] at u
  exact ⟨_,hl,big,by omega⟩

lemma Hub.findLeft (h : Hub F a p q t) (mq : F.miss q a) :
    ∃ b ∈ F.r p, a ≠ b ∧ b ∉ F.r t ∧ F.hits p a b := by
  by_cases ex : ∃ i ∈ kids p, a ∈ F.r i
  · obtain ⟨l,hl,al⟩ := ex
    obtain ⟨y,yl,ay⟩ := twoPick a (F.sizes (ki hl)).1
    refine ⟨y,F.childSub hl yl,ay,?_,F.linked hl al yl⟩
    intro yt
    exact h.turn.turn.flip.noMiss ay hl al yl yt mq
  push Not at ex
  obtain ⟨l,hl,_,sz⟩ := F.avoidParent h.pm h.tm h.pt
  obtain ⟨y,hy,ay⟩ := twoPick a sz
  exact ⟨y,F.childSub hl (mem_sdiff.mp hy).1,ay,(mem_sdiff.mp hy).2,F.misses ⟨h.ap,ex⟩ y⟩
lemma Hub.distinctGaps (h : Hub F a p q t) (mq : F.miss q a) (mt : F.miss t a) : False := by
  obtain ⟨y,yp,ay,nyt,hit⟩ := h.findLeft mq
  have pick (z) (zt : z ∈ F.r t) (nzp : z ∉ F.r p) :
      ∃ s ∈ P, p ≠ s ∧ t ≠ s ∧ y ∈ F.r s ∧ z ∈ F.r s := by
    have az : a ≠ z := fun e => nzp (e ▸ h.ap)
    have yz : y ≠ z := fun e => nzp (e ▸ yp)
    obtain ⟨i,hi,_,yi,zi⟩ := h.back ay az yz yp zt hit (F.misses mt z) (Or.inr mq)
    obtain ⟨s,hs,ys,zs⟩ : ∃ s ∈ P, y ∈ F.r s ∧ z ∈ F.r s := by
      rcases parts hi with u|u
      · exact ⟨i,u,yi,zi⟩
      exact ⟨_,pc u,F.childSub (ck u) yi,F.childSub (ck u) zi⟩
    exact ⟨s,hs,fun e => nzp (e.symm ▸ zs),fun e => nyt (e.symm ▸ ys),ys,zs⟩
  obtain ⟨l,hl,big,sz⟩ := F.avoidParent h.tm h.pm h.pt.symm
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (F.r l \ F.r p).card by omega)
  obtain ⟨d,hd,cd⟩ := twoPick c sz
  obtain ⟨cl,ncp⟩ := mem_sdiff.mp hc
  obtain ⟨dl,ndp⟩ := mem_sdiff.mp hd
  have ct := F.childSub hl cl
  have dt := F.childSub hl dl
  obtain ⟨s,hs,ps,ts,ys,cs⟩ := pick c ct ncp
  obtain ⟨w,hw,pw,tw,yw,dw⟩ := pick d dt ndp
  have eq : w = s :=
    ((F.fourth h.pm h.tm hs hw h.pt ps ts (meet h.ap h.at') (meet yp ys)
      (meet ct cs) (meet yp yw) (meet dt dw) (meet ys yw)).resolve_left
        pw.symm).resolve_left tw.symm
  subst w
  have le := F.thin h.tm hs ts hl big
  have sub : ({c,d} : PtSet) ⊆ F.r l ∩ F.r s := by
    simp [insert_subset_iff,cl,dl,cs,dw]
  have := (card_le_card sub).trans le
  simp [cd] at this

lemma allHoles (F : Design) : F.H.card = 28 := by
  have pair : (↑P : Set ℕ).PairwiseDisjoint F.rest := by
    intro q hq t ht n
    apply disjoint_left.mpr
    intro x xq xt
    have missAt (u) (m : x ∈ F.rest u) : F.miss u x := by
      obtain ⟨xu,nu⟩ := mem_sdiff.mp m
      exact ⟨xu,fun i hi xi => nu (mem_biUnion.mpr ⟨i,hi,xi⟩)⟩
    have mq := missAt q xq
    have mt := missAt t xt
    obtain ⟨p,h⟩ := F.third hq ht n mq.1 mt.1
    exact h.turn.turn.distinctGaps mq mt
  unfold H
  rw [card_biUnion pair]
  calc
    _ = ∑ _p ∈ P, 1 := sum_congr rfl fun p hp => F.hole p hp
    _ = 28 := by simp [P]
end JDSix.Design
end

noncomputable section
namespace JDSix.Design
open Finset
lemma finish (F : Design) : False := by
  classical
  have step (i) (hi : i ∈ C) : (F.r i ∩ F.H).card ≤
      (if F.r i ⊆ Z then 1 else 0) + (if F.r i ⊆ F.H then 1 else 0) := by
    by_cases e : (F.r i ∩ F.H).Nonempty
    · obtain ⟨x,hx⟩ := e
      obtain ⟨xi,xh⟩ := mem_inter.mp hx
      obtain ⟨sz,z⟩ := F.Hpair hi xh xi
      rw [ite_eq_left z]
      by_cases u : F.r i ⊆ F.H
      · rw [ite_eq_left u,inter_eq_left.mpr u,sz]
      have t : F.r i ∩ F.H ⊂ F.r i := by
        refine ⟨inter_subset_left,fun k => u ?_⟩
        exact k.trans inter_subset_right
      have l := card_lt_card t
      rw [ite_eq_right u];omega
    rw [not_nonempty_iff_eq_empty.mp e,card_empty];exact Nat.zero_le _
  have u := sum_le_sum step
  rw [sum_add_distrib,sum_boole,sum_boole,Nat.cast_id,Nat.cast_id] at u
  have h := F.cap (T:=F.H) (fun _ hx => hx)
  have z := F.cap F.HZ
  have e := F.countEq
  have t := sizeZ
  have ha := F.allHoles
  omega
end JDSix.Design
end

theorem Conjectures.Cuts.Refute6c27e8b0863e4959ae45eae9 : ¬ (open scoped Classical in
let rows := fun N : ℕ => (Finset.range N).filter fun q =>
  N < 2*q ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (N-q) ∧ Odd (N-q)
let nonres := fun q p : ℕ => ¬ ∃ x : ℕ, x < q ∧ (x*x) % q = p % q
let bit := fun q j : ℕ => if nonres q (Nat.nth Nat.Prime j) then (1:ℕ) else 0
let Q := rows 16814
let cut := fun V : Finset ℕ => Q.filter fun q => Odd (∑ j ∈ V, bit q j)
let D := Finset.range 171
let idx := fun q : ℕ => (Q.filter fun x => x < q).card
let realCut := fun V : Finset ℕ => (cut V).image idx
let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let robust := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ E ∈ H, ∀ w v : ℕ → ℝ, good D w → good D v →
    (∀ U ∈ H.erase E, sq D U w = sq D U v) → ∀ i ∈ D, w i = v i
let I := Finset.range 181
let frame := fun (m : ℕ) (r : ℕ → Finset ℕ) =>
  let P := Finset.range m
  let C := Finset.Ico m 181
  (∀ i ∈ I, r i ⊆ D) ∧ (I.image r).card = 181 ∧
  (∀ x ∈ D, (P.filter fun i => x ∈ r i).card = 3) ∧
  (∀ i ∈ C, r i ⊆ r (i % m) ∧ (if i < 3*m then (r i).card = 2
    else 3 ≤ (r i).card ∧ (r i).card ≤ 5)) ∧
  (∀ i ∈ C, ∀ j ∈ C, i ≠ j → i % m = j % m → Disjoint (r i) (r j)) ∧
  (∀ p ∈ P, (r p \ ((C.filter fun i => i % m = p).biUnion r)).card = 1)
∃ r : ℕ → Finset ℕ, frame 28 r ∧
  (∀ W ∈ (Finset.range 28).powersetCard 4, ∃ i ∈ W, ∃ j ∈ W, i ≠ j ∧ Disjoint (r i) (r j)) ∧
  (∀ i ∈ I, ∃ V ∈ (Finset.range 169).powerset, realCut V = r i ∨ realCut V = D \ r i) ∧
  robust D (I.image r)) := by
  classical
  rintro ⟨r,⟨sub,_,hd,ch,dis,hole⟩,free,real,hr⟩
  refine JDSix.Design.finish ⟨r,sub,hd,ch,dis,hole,free,?_,?_⟩
  · intro i hi
    obtain ⟨s,hs,m⟩ := real i hi
    refine JDSix.realizable (Finset.mem_powerset.mp hs) ?_ (sub i hi)
    simp only [ite_not,JDSix.cut,JDSix.D,PhaseRows.bit,PhaseRows.rowset] at m ⊢
    exact m
  · intro e he w v hw hv h
    apply hr e he w v hw hv
    intro s hs
    obtain ⟨i,hi,hsi⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hs).2
    have sd : s ⊆ JDSix.D := hsi ▸ sub i hi
    have hh : JDSix.lin JDSix.D s w ^ 2 = JDSix.lin JDSix.D s v ^ 2 := h s hs
    rw [← JDSix.signFormula sd,← JDSix.signFormula sd] at hh
    exact hh
