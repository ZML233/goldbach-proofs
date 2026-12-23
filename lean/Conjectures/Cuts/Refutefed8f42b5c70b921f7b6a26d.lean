import Mathlib
import Conjectures.TriangleLogSaving.Rg02

/- JD07. Replace each parent by its set of missed points, leaving the children
unchanged. For any at most four indices, the resulting sets must cover at
least as many points as there are indices. Otherwise use three balanced
children and erase a fourth. The remaining homogeneous equations have a
nonzero solution, and a small perturbation produces two indistinguishable
positive signals. To balance the three children we first show that each has
a private point by using the separator condition and the forbidden clique.

For each singleton gap take every piece touching its point. The local bound
makes the resulting clusters disjoint and gives each at least three points.
All their labels vanish under both parity checks of RG02, including when
the prescribed cuts are complements. This needs at least 51 of the 48
available points. -/

noncomputable section
namespace JNine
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
end JNine
end

noncomputable section
namespace JDSeven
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

end JDSeven
end

noncomputable section
namespace JDSeven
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

end JDSeven
end
noncomputable section
namespace JDSeven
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
end JDSeven
end

noncomputable section
namespace JDSeven
open Finset
def P := range 28
def C := Ico 28 175
def I := range 175
def D := range 171
structure Design where
  r : ℕ → PtSet
  host : ℕ → ℕ
  sub : ∀ i ∈ I, r i ⊆ D
  hd : ∀ x ∈ D, (P.filter fun i => x ∈ r i).card = 3
  ch : ∀ i ∈ C, r i ⊆ r (host i) ∧ 2 ≤ (r i).card ∧ (r i).card ≤ 7
  pc' : ∀ i ∈ C, host i ∈ P
  dis : ∀ i∈C,∀ j∈C,i ≠ j → host i = host j → Disjoint (r i) (r j)
  bound : ∀ p∈P, (r p).card ≤ 26
  kfree : ∀ W ∈ P.powersetCard 4, ∃ i ∈ W, ∃ j ∈ W, i ≠ j ∧ Disjoint (r i) (r j)
  ok : robust D (I.image r) id

lemma pi : P ⊆ I := fun i h => mem_range.mpr (lt_trans (mem_range.mp h) (by decide))
lemma ci : C ⊆ I := fun _i h => mem_range.mpr (mem_Ico.mp h).2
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
def kids (F : Design) (p : ℕ) := C.filter (fun i => F.host i = p)
variable (F : Design)
lemma ki {p : ℕ} : F.kids p ⊆ C := filter_subset _ _
lemma pc {i : ℕ} (hi : i ∈ C) : F.host i ∈ P := F.pc' _ hi
lemma ck {i : ℕ} (hi : i ∈ C) : i ∈ F.kids (F.host i) := mem_filter.mpr ⟨hi,rfl⟩
variable {p q t i j a b c : ℕ}
def miss (p a : ℕ) := a ∈ F.r p ∧ ∀ i∈F.kids p, a ∉ F.r i
def hits (p a b : ℕ) := ∀ i∈F.kids p, a ∈ F.r i → b ∈ F.r i
def together (p a b : ℕ) := ∃ i∈F.kids p, a ∈ F.r i ∧ b ∈ F.r i
lemma childSub (hi : i ∈ F.kids p) : F.r i ⊆ F.r p := by
  rw [← (mem_filter.mp hi).2]; exact (F.ch i (F.ki hi)).1

lemma sizes (hi : i ∈ C) : 2 ≤ (F.r i).card ∧ (F.r i).card ≤ 7 :=
  (F.ch i hi).2
end Design
namespace Design
variable (F : Design) {p q t i j a b c : ℕ}
lemma uniq (hi : i ∈ F.kids p) (hj : j ∈ F.kids p) (ha : a ∈ F.r i) (hb : a ∈ F.r j) : i = j := by
  by_contra n
  exact disjoint_left.mp (F.dis i (F.ki hi) j (F.ki hj) n
    ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)) ha hb
lemma linked (hi : i ∈ F.kids p) (ha : a ∈ F.r i) (hb : b ∈ F.r i) : F.hits p a b := by
  intro j hj hj'
  rwa [F.uniq hj hi hj' ha]
lemma misses (ha : F.miss p a) (b : ℕ) : F.hits p a b :=
  fun i hi h => (ha.2 i hi h).elim
lemma disjointKids (p : ℕ) : (↑(F.kids p) : Set ℕ).PairwiseDisjoint F.r :=
  fun i hi j hj n => F.dis i (F.ki hi) j (F.ki hj) n ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
lemma unionSub (p : ℕ) : (F.kids p).biUnion F.r ⊆ F.r p := by
  intro x hx
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
  exact F.childSub hi hx

end Design
end JDSeven
end
noncomputable section
namespace JDSeven.Design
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
end JDSeven.Design
end

noncomputable section
namespace JDSeven.Design
open Finset
variable {F : Design} {p q t s a b c i j : ℕ}
lemma parts (hi : i ∈ I) : i ∈ P ∨ i ∈ C := by
  have h : i < 175 := mem_range.mp hi
  by_cases u : i < 28
  · exact Or.inl (mem_range.mpr u)
  exact Or.inr (mem_Ico.mpr ⟨Nat.le_of_not_gt u,h⟩)
lemma Hub.back (h : Hub F a p q t) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (bp : b ∈ F.r p) (ct : c ∈ F.r t)
    (ph : F.hits p a b) (th : F.hits t a c) (qcase : b ∈ F.r q ∨ F.miss q a) :
    ∃ i∈I, a ∉ F.r i ∧ b ∈ F.r i ∧ c ∈ F.r i := by
  have ex : ∃ e ∈ I.image F.r, ∀ i∈I, a ∈ F.r i → b ∉ F.r i → c ∉ F.r i → F.r i = e := by
    have g : ∃ e ∈ I.image F.r,
        (b ∉ F.r q → F.r q = e) ∧ (∀ i ∈ F.kids q, a ∈ F.r i → F.r i = e) := by
      by_cases m : ∃ i∈F.kids q, a ∈ F.r i
      · obtain ⟨i,hi,ha⟩ := m
        refine ⟨F.r i,mem_image_of_mem _ (ci (F.ki hi)),fun n => ?_,fun j hj h' => congrArg F.r (F.uniq hj hi h' ha)⟩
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
    have hi' := F.ck hc
    rcases h.limit (F.pc hc) (F.childSub hi' ai) with l|l|l <;> rw [l] at hi'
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
  ∃ i ∈ F.kids p, a ∉ F.r i ∧ b ∈ F.r i ∧ c ∈ F.r i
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
  have hi' := F.ck hc
  rcases h.close (F.pc hc) bp bq ct (F.childSub hi' bi) (F.childSub hi' ci') with l|l|l <;> rw [l] at hi'
  · exact Or.inl ⟨i,hi',na,bi,ci'⟩
  · exact Or.inr (Or.inl ⟨i,hi',na,bi,ci'⟩)
  · exact Or.inr (Or.inr ⟨i,hi',na,bi,ci'⟩)
end JDSeven.Design
end

noncomputable section
namespace JDSeven.Design
open Finset
variable {F : Design} {p q t i j k a b : ℕ}

lemma Hub.threeSame (h : Hub F a p q t) (ab : a ≠ b)
    (hi : i ∈ F.kids p) (hj : j ∈ F.kids q) (hk : k ∈ F.kids t)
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
    have hl' := F.ck cl
    rcases u.limit (F.pc cl) (F.childSub hl' xl) with e|e|e <;> rw [e] at hl'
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
    (hi : i ∈ F.kids p) (hj : j ∈ F.kids q) (hk : k ∈ F.kids t)
    (ai : a ∈ F.r i) (aj : a ∈ F.r j) (ak : a ∈ F.r k)
    (bi : b ∈ F.r i) (bj : b ∈ F.r j) : a = b := by
  by_contra ab
  have nb := h.threeSame ab hi hj hk ai aj ak bi bj
  obtain ⟨c,ck,ac⟩ := twoPick a (F.sizes (F.ki hk)).1
  have bc : b ≠ c := fun e => nb (e.symm ▸ ck)
  rcases h.force ab ac bc (F.childSub hi bi) (F.childSub hj bj)
    (F.childSub hk ck) (F.linked hi ai bi) (F.linked hk ak ck) with hp|hq|ht
  · exact blocked (F.linked hi bi ai) hp
  · exact blocked (F.linked hj bj aj) hq
  · exact blocked' (F.linked hk ck ak) ht
end JDSeven.Design
end

noncomputable section
namespace JDSeven.Design
open Finset
variable {F : Design} {p q t a u v l o : ℕ}

theorem Hub.balance (h : Hub F a u v l)
    (hi : p ∈ F.kids u) (hj : q ∈ F.kids v) (hk : t ∈ F.kids l)
    (ap : a ∈ F.r p) (aq : a ∈ F.r q) (at' : a ∈ F.r t)
    (od : o ∈ D) (op : o ∉ F.r p) (oq : o ∉ F.r q) (ot : o ∉ F.r t) :
    ∃ m : Signal, (∀ x ∈ D, 0 < m x) ∧
      lin D (F.r p) m = 0 ∧ lin D (F.r q) m = 0 ∧ lin D (F.r t) m = 0 := by
  have pm := F.ki hi
  have qm := F.ki hj
  have tm := F.ki hk
  obtain ⟨b,bp,ab⟩ := twoPick a (F.sizes pm).1
  obtain ⟨c,cq,ac⟩ := twoPick a (F.sizes qm).1
  obtain ⟨d,dt,ad'⟩ := twoPick a (F.sizes tm).1
  have bq : b ∉ F.r q := fun y => ab (h.uniqueCommon hi hj hk ap aq at' bp y)
  have bt : b ∉ F.r t := fun y => ab (h.turn.turn.uniqueCommon hk hi hj at' ap aq y bp)
  have cp : c ∉ F.r p := fun y => ac (h.uniqueCommon hi hj hk ap aq at' y cq)
  have ct : c ∉ F.r t := fun y => ac (h.turn.uniqueCommon hj hk hi aq at' ap cq y)
  have dp : d ∉ F.r p := fun y => ad' (h.turn.turn.uniqueCommon hk hi hj at' ap aq dt y)
  have dq : d ∉ F.r q := fun y => ad' (h.turn.uniqueCommon hj hk hi aq at' ap y dt)
  have bd := F.sub p (ci pm) bp
  have cd := F.sub q (ci qm) cq
  have dd := F.sub t (ci tm) dt
  have ad := F.sub t (ci tm) at'
  let w := fun i => (D.card : ℝ) - (F.r i).card
  let z := D.card + w p + w q + w t
  let m : Signal := fun j => 1 + (if j = b then w p else 0) + (if j = c then w q else 0) +
    (if j = d then w t else 0) + (if j = o then (2:ℝ) * D.card else 0) + (if j = a then z else 0)
  have pos (i) (hi : i ∈ C) : 0 ≤ w i :=
    sub_nonneg.mpr (by exact_mod_cast card_le_card (F.sub i (ci hi)))
  have wp := pos p pm
  have wq := pos q qm
  have wt := pos t tm
  have wz : 0 ≤ z := by unfold z;positivity
  refine ⟨m,fun j _ => ?_,?_,?_,?_⟩
  · dsimp only [m]
    positivity
  all_goals
    simp only [lin,m,sum_add_distrib,sum_ite_eq',sum_const,nsmul_eq_mul,mul_one,
      ad,bd,cd,dd,od,ap,aq,at',bp,bq,bt,cp,cq,ct,dp,dq,dt,op,oq,ot,ite_true,ite_false]
    dsimp [z,w]
    ring

end JDSeven.Design
end

noncomputable section
namespace JDSeven.Design
open Finset
variable (F : Design)
def gap (p : ℕ) := F.r p \ (F.kids p).biUnion F.r
def holes := P.biUnion F.gap
def piece (i : ℕ) := if i ∈ P then F.gap i else F.r i
def root (i : ℕ) := if i ∈ P then i else F.host i
def singles := P.filter fun p => (F.gap p).card = 1
structure Rules : Prop where
  gs : ∀ p ∈ P, 1 ≤ (F.gap p).card ∧ (F.gap p).card ≤ 2
  ds : (P.filter fun p => (F.gap p).card = 2).card ≤ 11
  pairs : ∀ i ∈ C, ¬ Disjoint (F.r i) F.holes → (F.r i).card = 2

variable {F} {a p i j : ℕ}
lemma notP (hi : i ∈ C) : i ∉ P := by
  simp only [C,P,mem_Ico,mem_range] at *;omega
lemma Rules.many (g : F.Rules) : 17 ≤ F.singles.card := by
  have hu : P ⊆ F.singles ∪ (P.filter fun p => (F.gap p).card = 2) := by
    intro p hp
    have h := g.gs p hp
    change p ∈ (P.filter fun i => (F.gap i).card = 1) ∪ _
    simp only [mem_union,mem_filter,hp,true_and]
    omega
  have h := (card_le_card hu).trans (card_union_le _ _)
  rw [show P.card = 28 by simp [P]] at h
  have := g.ds
  omega
lemma Rules.few (g : F.Rules) : F.holes.card ≤ 39 := by
  calc
    _ ≤ ∑ p ∈ P, (F.gap p).card := card_biUnion_le
    _ ≤ ∑ p ∈ P, (1 + if (F.gap p).card = 2 then 1 else 0 : ℕ) := by
      refine sum_le_sum fun p hp => ?_
      have := g.gs p hp
      split <;> omega
    _ ≤ 39 := by
      rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,sum_boole,show P.card = 28 by simp [P]]
      have := g.ds
      simpa only [Nat.cast_id, Nat.add_le_add_iff_left] using (show 28 + (P.filter fun p => (F.gap p).card = 2).card ≤ 39 by omega)

lemma hubAt (F : Design) (hp : p ∈ P) (ap : a ∈ F.r p) : ∃ q t, Hub F a p q t := by
  have h := F.hd a (F.sub p (pi hp) ap)
  obtain ⟨q,hq,pq⟩ := twoPick p (show 2 ≤ (P.filter fun i => a ∈ F.r i).card by omega)
  exact ⟨q,F.third hp (mem_filter.mp hq).1 pq ap (mem_filter.mp hq).2⟩
lemma parentAt (F : Design) (ha : a ∈ D) : ∃ p∈P, a ∈ F.r p := by
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (P.filter fun i => a ∈ F.r i).card by rw [F.hd a ha];decide)
  exact ⟨p,mem_filter.mp hp⟩
lemma kidAt (F : Design) (hp : p ∈ P) (ap : a ∈ F.r p) (ha : a ∉ F.holes) :
    ∃ i ∈ F.kids p, a ∈ F.r i := by
  by_contra no
  exact ha (mem_biUnion.mpr ⟨p,hp,mem_sdiff.mpr ⟨ap,fun e => no (mem_biUnion.mp e)⟩⟩)
lemma hostOf (h : i ∈ F.kids p) : F.host i = p := (mem_filter.mp h).2
lemma distinctKid {q : ℕ} (h : i ∈ F.kids p) (h' : j ∈ F.kids q) (ne : p ≠ q) : i ≠ j := by
  rintro rfl
  exact ne ((hostOf h).symm.trans (hostOf h'))

lemma Rules.room (g : F.Rules) {B T : PtSet} (hi : B ⊆ I)
    (hb : B.card ≤ 4) (ht : T.card ≤ 21) :
    ∃ x ∈ D, x ∉ T ∧ x ∉ F.holes ∧ ∀ i ∈ B, x ∉ F.r i := by
  have v : (B.biUnion F.r).card ≤ 104 := calc
    _ ≤ ∑ i ∈ B, (F.r i).card := card_biUnion_le
    _ ≤ ∑ _ ∈ B, 26 := by
      apply sum_le_sum
      intro i h
      rcases parts (hi h) with l|l
      · exact F.bound _ l
      · exact (F.sizes l).2.trans (by decide)
    _ ≤ 104 := by simp only [sum_const,smul_eq_mul];omega
  obtain ⟨x,hx,n⟩ := outside (show (T ∪ (F.holes ∪ B.biUnion F.r)).card < D.card by
    have := g.few
    have u := card_union_le F.holes (B.biUnion F.r)
    have w := card_union_le T (F.holes ∪ B.biUnion F.r)
    rw [show D.card = 171 by simp [D]]
    omega)
  simp only [mem_union,mem_biUnion,not_or,not_exists,not_and] at n
  exact ⟨x,hx,n⟩
end JDSeven.Design
end

noncomputable section
namespace JDSeven.Design
open Finset
variable {F : Design} {B T : PtSet}

lemma Rules.extra (g : F.Rules) (hi : B ⊆ I) (hb : B.card ≤ 4) :
    ∃ L : PtSet, ∃ e ∈ C, ∃ m : Signal, L.card = 4 ∧ (∀ x ∈ D, 0 < m x) ∧
    ∀ l ∈ L, l ∈ C ∧ l ∉ B ∧ F.host l ∉ B ∧ (l = e ∨ lin D (F.r l) m = 0) := by
  obtain ⟨a,ha,_,na,ab⟩ := g.room hi hb (T:=∅) (by simp)
  obtain ⟨p,hp,ap⟩ := F.parentAt ha
  obtain ⟨q,t,h⟩ := F.hubAt hp ap
  obtain ⟨i,ki,ai⟩ := F.kidAt hp ap na
  obtain ⟨j,kj,aj⟩ := F.kidAt h.qm h.aq na
  obtain ⟨k,kk,ak⟩ := F.kidAt h.tm h.at' na
  have tiny : (F.r i ∪ F.r j ∪ F.r k).card ≤ 21 := by
    have i7 := (F.sizes (F.ki ki)).2
    have j7 := (F.sizes (F.ki kj)).2
    have k7 := (F.sizes (F.ki kk)).2
    have h1 := card_union_le (F.r i) (F.r j)
    have h2 := card_union_le (F.r i ∪ F.r j) (F.r k)
    omega
  obtain ⟨o,od,no',no,ob⟩ := g.room hi hb tiny
  simp only [mem_union,not_or] at no'
  obtain ⟨u,hu,ou⟩ := F.parentAt od
  obtain ⟨e,ke,oe⟩ := F.kidAt hu ou no
  obtain ⟨m,hm,mi,mj,mk⟩ := h.balance ki kj kk ai aj ak od no'.1.1 no'.1.2 no'.2
  have ij := distinctKid ki kj h.pq
  have ik := distinctKid ki kk h.pt
  have jk := distinctKid kj kk h.qt
  have ie : i ≠ e := fun w => no'.1.1 (w.symm ▸ oe)
  have je : j ≠ e := fun w => no'.1.2 (w.symm ▸ oe)
  have le' : k ≠ e := fun w => no'.2 (w.symm ▸ oe)
  refine ⟨{i,j,k,e},e,F.ki ke,m,by simp [ij,ik,jk,ie,je,le'],hm,?_⟩
  intro l hl
  simp only [mem_insert,mem_singleton] at hl
  rcases hl with rfl|rfl|rfl|rfl
  · exact ⟨F.ki ki,fun b => ab _ b ai,fun b => ab _ b ((F.ch _ (F.ki ki)).1 ai),.inr mi⟩
  · exact ⟨F.ki kj,fun b => ab _ b aj,fun b => ab _ b ((F.ch _ (F.ki kj)).1 aj),.inr mj⟩
  · exact ⟨F.ki kk,fun b => ab _ b ak,fun b => ab _ b ((F.ch _ (F.ki kk)).1 ak),.inr mk⟩
  · exact ⟨F.ki ke,fun b => ob _ b oe,fun b => ob _ b ((F.ch _ (F.ki ke)).1 oe),.inl rfl⟩

end JDSeven.Design
end

noncomputable section
namespace JDSeven.Design
open Finset
variable {F : Design} {B T : PtSet}

lemma Rules.sparse (g : F.Rules) (hi : B ⊆ I) (hb : B.card ≤ 4)
    (cover : ∀ i ∈ B, F.piece i ⊆ T) : B.card ≤ T.card := by
  classical
  by_contra! bad
  obtain ⟨L,e,he,m,sizeL,hm,good⟩ := g.extra hi hb
  have ds : Disjoint B L := disjoint_left.mpr fun _ b l => (good _ l).2.1 b
  have sub : B ∪ L ⊆ I := union_subset hi (fun _ l => ci (good _ l).1)
  let K := T.image (fun x => ({x} : PtSet)) ∪ (I \ (B ∪ L)).image F.r
  have bound : K.card ≤ 170 := by
    have h := (card_union_le _ _).trans
      (Nat.add_le_add (card_image_le (s:=T) (f:=fun x => ({x} : PtSet)))
        (card_image_le (s:=I \ (B ∪ L)) (f:=F.r)))
    apply h.trans
    have w := card_sdiff_add_card_eq_card sub
    rw [card_union_of_disjoint ds,sizeL,show I.card = 175 by simp [I]] at w
    omega
  have sd : D.card = 171 := by simp [D]
  obtain ⟨d,ne,hk⟩ := null_exists sd K bound
  have partZero {U : PtSet} (hu : U ⊆ T) : raw U d = 0 := by
    refine sum_eq_zero fun x hx => ?_
    have w := hk {x} (mem_union_left _ (mem_image_of_mem (fun t => ({t} : PtSet)) (hu hx)))
    simpa only [raw,sum_singleton] using w
  have keep (i) (h : i ∈ I) (nb : i ∉ B) (nl : i ∉ L) : raw (F.r i) d = 0 :=
    hk _ (mem_union_right _ (mem_image_of_mem F.r (mem_sdiff.mpr ⟨h, by simp [nb,nl]⟩)))
  have child (i) (hc : i ∈ C) (nl : i ∉ L) : raw (F.r i) d = 0 := by
    by_cases b : i ∈ B
    · apply partZero
      simpa only [piece,ite_eq_right (notP hc)] using cover i b
    exact keep i (ci hc) b nl
  have parent (p) (hp : p ∈ P) : raw (F.r p) d = 0 := by
    by_cases b : p ∈ B
    · have v : F.gap p ⊆ T := by simpa only [piece,ite_eq_left hp] using cover p b
      have w := partZero v
      have k (i) (ki : i ∈ F.kids p) : raw (F.r i) d = 0 :=
        child i (F.ki ki) (fun l => (good _ l).2.2.1 ((hostOf ki).symm ▸ b))
      unfold raw gap at w
      rw [sum_sdiff_eq_sub (F.unionSub p), sum_biUnion (F.disjointKids p),
        show (∑ i ∈ F.kids p, ∑ x ∈ F.r i, d x) = 0 from sum_eq_zero k, sub_zero] at w
      exact w
    exact keep p (pi hp) b (fun l => notP (good _ l).1 hp)
  have total := zeroTotal F.hd (fun p h => F.sub p (pi h)) parent
  apply collide F.ok sd (mem_image_of_mem F.r (ci he)) hm ne
  intro U hu
  obtain ⟨j,hj,rfl⟩ := mem_image.mp (mem_of_mem_erase hu)
  by_cases l : j ∈ L
  · rcases (good _ l).2.2.2 with h|h
    · exact ((mem_erase.mp hu).1 (congrArg F.r h)).elim
    exact .inl h
  have w : raw (F.r j) d = 0 := (parts hj).elim (parent j) (fun h => child j h l)
  right
  change raw D d - 2 * raw (F.r j) d = 0
  rw [total,w];ring
end JDSeven.Design
end

noncomputable section
namespace JDSeven.Design
open Finset
variable (F : Design)
def cluster (p : ℕ) :=
  (I.filter fun i => ¬Disjoint (F.piece i) (F.gap p)).biUnion F.piece
variable {F} {p q i x a : ℕ}
lemma pp (hp : p ∈ P) : F.piece p = F.gap p := by simp [piece,hp]
lemma node (hp : p ∈ P) (ap : a ∈ F.r p) :
    ∃ i ∈ I, F.root i = p ∧ a ∈ F.piece i := by
  by_cases ax : a ∈ F.gap p
  · exact ⟨p,pi hp,by simp [root,hp],by rwa [pp hp]⟩
  obtain ⟨i,hi,h⟩ := mem_biUnion.mp (show a ∈ (F.kids p).biUnion F.r by
    by_contra no; exact ax (mem_sdiff.mpr ⟨ap,no⟩))
  have ic := F.ki hi
  exact ⟨i,ci ic,by simp [root,notP ic,hostOf hi],by simpa [piece,notP ic] using h⟩

lemma Rules.large (g : F.Rules) (hs : p ∈ F.singles) : 3 ≤ (F.cluster p).card := by
  obtain ⟨hp,gp⟩ := mem_filter.mp hs
  obtain ⟨a,ea⟩ := card_eq_one.mp gp
  have ag : a ∈ F.gap p := by simp [ea]
  obtain ⟨q,t,h⟩ := F.hubAt hp (mem_sdiff.mp ag).1
  obtain ⟨i,hi,ri,ai⟩ := node h.pm h.ap
  obtain ⟨j,hj,rj,aj⟩ := node h.qm h.aq
  obtain ⟨k,hk,rk,ak⟩ := node h.tm h.at'
  have ij : i ≠ j := fun e => h.pq (ri.symm.trans ((congrArg F.root e).trans rj))
  have ik : i ≠ k := fun e => h.pt (ri.symm.trans ((congrArg F.root e).trans rk))
  have jk : j ≠ k := fun e => h.qt (rj.symm.trans ((congrArg F.root e).trans rk))
  have sz : ({i,j,k} : PtSet).card = 3 := by simp [ij,ik,jk]
  rw [← sz]
  refine g.sparse (by simp only [insert_subset_iff,singleton_subset_iff,hi,hj,hk,and_self]) (by omega) ?_
  intro l hl y hy
  have hl' : l ∈ I ∧ a ∈ F.piece l := by
    simp only [mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl|rfl
    · exact ⟨hi,ai⟩
    · exact ⟨hj,aj⟩
    · exact ⟨hk,ak⟩
  exact mem_biUnion.mpr ⟨l,mem_filter.mpr ⟨hl'.1,meet hl'.2 ag⟩,hy⟩

lemma Rules.edge (g : F.Rules) (hp : p ∈ P) (e : F.gap p = {a})
    (h : x ∈ F.cluster p) (ne : a ≠ x) :
    ∃ i ∈ I, F.piece i = {a,x} := by
  obtain ⟨i,hi,xi⟩ := mem_biUnion.mp h
  obtain ⟨ii,nh⟩ := mem_filter.mp hi
  have ai : a ∈ F.piece i := by simpa [e] using nh
  have small : (F.piece i).card ≤ 2 := by
    rcases parts ii with l|l
    · rw [pp l];exact (g.gs i l).2
    have ag : a ∈ F.holes := mem_biUnion.mpr ⟨p,hp,by simp [e]⟩
    have ce : F.piece i = F.r i := by simp [piece,notP l]
    rw [ce] at ai ⊢
    exact (g.pairs _ l (meet ai ag)).le
  have sp : ({a,x} : PtSet) ⊆ F.piece i := by simp only [insert_subset_iff,singleton_subset_iff,ai,xi,and_self]
  exact ⟨i,ii,(eq_of_subset_of_card_le sp (by simpa [ne] using small)).symm⟩

lemma Rules.zeroTags (g : F.Rules) (tag : ∀ i ∈ I, JNine.clear (F.r i)) (hs : p ∈ F.singles) :
    F.cluster p ⊆ JNine.Z := by
  have clear (i) (ii : i ∈ I) : JNine.clear (F.piece i) := by
    rcases parts ii with l|l
    · rw [pp l];intro k
      unfold gap
      rw [sum_sdiff_eq_sub (F.unionSub i),tag i ii k,sum_biUnion (F.disjointKids i),
        sum_eq_zero (s:=F.kids i) (fun j hj => tag j (ci (F.ki hj)) k),sub_zero]
    simpa [piece,notP l] using tag i ii
  obtain ⟨hp,gp⟩ := mem_filter.mp hs
  obtain ⟨a,ea⟩ := card_eq_one.mp gp
  have ah : JNine.clear {a} := (pp hp |>.trans ea) ▸ clear p (pi hp)
  intro x hx
  have xd : x ∈ D := by
    obtain ⟨i,hi,xi⟩ := mem_biUnion.mp hx
    apply F.sub i (mem_filter.mp hi).1
    unfold piece at xi;split at xi
    · exact (mem_sdiff.mp xi).1
    exact xi
  apply JNine.singletonZ xd
  by_cases ne : a = x
  · exact ne ▸ ah
  obtain ⟨i,ii,w⟩ := g.edge hp ea hx ne
  intro k
  have v := clear i ii k
  rw [w,sum_insert (by simpa using ne : a ∉ ({x} : PtSet))] at v
  have u := ah k
  rw [sum_singleton] at u
  rwa [u,zero_add] at v
end JDSeven.Design
end

noncomputable section
namespace JDSeven.Design
open Finset
variable {F : Design} {p q i j a b x : ℕ}
lemma neOneTwo (h : F.piece p = {a}) (e : F.piece i = {b,x}) (ne : b ≠ x) : p ≠ i := by
  rintro rfl
  have eq := congrArg Finset.card (h.symm.trans e)
  simp [ne] at eq

lemma Rules.outsideRoot (g : F.Rules) (hp : p ∈ P) (hq : q ∈ P) (pq : p ≠ q)
    (ea : F.gap p = {a}) (eb : F.gap q = {b}) : b ∉ F.cluster p := by
  intro m
  have pa := (pp hp).trans ea
  have qb := (pp hq).trans eb
  by_cases ab : a = b
  · subst b
    have it := g.sparse (B:={p,q}) (T:={a})
      (by simp [insert_subset_iff,pi hp,pi hq]) (by simp [pq]) (by
        intro l hl
        simp only [mem_insert,mem_singleton] at hl
        rcases hl with rfl|rfl <;> simp [pa,qb])
    simp [pq] at it
  obtain ⟨i,hi,ei⟩ := g.edge hp ea m ab
  have pi' := neOneTwo pa ei ab
  have qi := neOneTwo qb ei ab
  have it := g.sparse (B:={p,q,i}) (T:={a,b})
    (by simp [insert_subset_iff,pi hp,pi hq,hi]) (by simp [pq,pi',qi]) (by
      intro l hl
      simp only [mem_insert,mem_singleton] at hl
      rcases hl with rfl|rfl|rfl <;> simp [pa,qb,ei])
  simp [pq,pi',qi,ab] at it

lemma Rules.separate (g : F.Rules) (ps : p ∈ F.singles) (qs : q ∈ F.singles) (pq : p ≠ q) :
    Disjoint (F.cluster p) (F.cluster q) := by
  apply disjoint_left.mpr
  intro y yp yq
  obtain ⟨hp,gp⟩ := mem_filter.mp ps
  obtain ⟨hq,gq⟩ := mem_filter.mp qs
  obtain ⟨a,ea⟩ := card_eq_one.mp gp
  obtain ⟨b,eb⟩ := card_eq_one.mp gq
  have pa := (pp hp).trans ea
  have qb := (pp hq).trans eb
  have aa : a ∈ F.cluster p := by
    have am : a ∈ F.piece p := by simp [pa]
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨pi hp,meet am (by simp [ea])⟩,am⟩
  have ab : a ≠ b := fun h => g.outsideRoot hp hq pq ea eb (h ▸ aa)
  have ay : a ≠ y := fun h => g.outsideRoot hq hp pq.symm eb ea (h.symm ▸ yq)
  have by' : b ≠ y := fun h => g.outsideRoot hp hq pq ea eb (h.symm ▸ yp)
  obtain ⟨i,hi,ei⟩ := g.edge hp ea yp ay
  obtain ⟨j,hj,ej⟩ := g.edge hq eb yq by'
  have pi' := neOneTwo pa ei ay
  have pj := neOneTwo pa ej by'
  have qi := neOneTwo qb ei ay
  have qj := neOneTwo qb ej by'
  have ij : i ≠ j := by
    rintro rfl
    have a' : a ∈ F.piece i := by simp [ei]
    simp [ej,ab,ay] at a'
  have it := g.sparse (B:={p,q,i,j}) (T:={a,b,y})
    (by simp [insert_subset_iff,pi hp,pi hq,hi,hj]) (by simp [pq,pi',qi,pj,qj,ij]) (by
      intro l hl
      simp only [mem_insert,mem_singleton] at hl
      rcases hl with rfl|rfl|rfl|rfl <;> simp [pa,qb,ei,ej,insert_subset_iff])
  simp [pq,pi',qi,pj,qj,ij,ab,ay,by'] at it

theorem finish (F : Design) (g : F.Rules) (tag : ∀ i ∈ I, JNine.clear (F.r i)) : False := by
  have pack : 51 ≤ JNine.Z.card := calc
    _ ≤ F.singles.card * 3 := by have := g.many;omega
    _ = ∑ _p ∈ F.singles, 3 := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ p ∈ F.singles, (F.cluster p).card := sum_le_sum fun _ hp => g.large hp
    _ = (F.singles.biUnion F.cluster).card :=
      (card_biUnion (fun _ hp _ hq n => g.separate hp hq n)).symm
    _ ≤ JNine.Z.card := by
      apply card_le_card
      intro y hy
      obtain ⟨p,hp,m⟩ := mem_biUnion.mp hy
      exact g.zeroTags tag hp m
  have := JNine.sizeZ
  omega
end JDSeven.Design
end

noncomputable section
namespace JDSeven
open Finset
lemma signFormula {U : PtSet} (h : U ⊆ D) (w : Signal) :
    (∑ x ∈ D, if x ∈ U then -w x else w x) = lin D U w := by
  have h' : D.filter (fun x => x ∈ U) = U := by
    ext x; exact ⟨fun a => (mem_filter.mp a).2,fun a => mem_filter.mpr ⟨h a,a⟩⟩
  unfold lin
  conv_rhs => rw [← h',sum_filter,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  split <;> ring
end JDSeven
end

theorem Conjectures.Cuts.Refutefed8f42b5c70b921f7b6a26d : ¬ (open scoped Classical in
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
let I := Finset.range 175
let P := Finset.range 28
let K := Finset.Ico 28 175
∃ (r : ℕ → Finset ℕ) (owner : ℕ → ℕ),
  let gap := fun p => r p \ ((K.filter fun i => owner i = p).biUnion r)
  (∀ i ∈ I, r i ⊆ D) ∧ (I.image r).card = 175 ∧
  (∀ x ∈ D, (P.filter fun p => x ∈ r p).card = 3) ∧
  (∀ W ∈ P.powersetCard 4, ∃ i ∈ W, ∃ j ∈ W, i ≠ j ∧ Disjoint (r i) (r j)) ∧
  (∀ p ∈ P, 11 ≤ (r p).card ∧ (r p).card ≤ 26 ∧ 1 ≤ (gap p).card ∧ (gap p).card ≤ 2) ∧
  (P.filter fun p => (gap p).card = 2).card ≤ 11 ∧
  (∀ i ∈ K, owner i ∈ P ∧ r i ⊆ r (owner i) ∧ 2 ≤ (r i).card ∧ (r i).card ≤ 7) ∧
  (∀ i ∈ K, ∀ j ∈ K, i ≠ j → owner i = owner j → Disjoint (r i) (r j)) ∧
  (∀ i ∈ K, ¬ Disjoint (r i) (P.biUnion gap) → (r i).card = 2) ∧
  (∀ i ∈ I, ∃ V ∈ (Finset.range 169).powerset, realCut V = r i ∨ realCut V = D \ r i) ∧
  robust D (I.image r)) := by
  classical
  rintro ⟨r,host,sub,_,hd,free,sz,dbl,ch,dis,hit,real,hr⟩
  have hr' : JDSeven.robust JDSeven.D (JDSeven.I.image r) id := by
    intro e he w v hw hv h
    apply hr e he w v hw hv
    intro s hs
    obtain ⟨i,hi,hsi⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hs).2
    have sd : s ⊆ JDSeven.D := hsi ▸ sub i hi
    have hh : JDSeven.lin JDSeven.D s w ^ 2 = JDSeven.lin JDSeven.D s v ^ 2 := h s hs
    rw [← JDSeven.signFormula sd,← JDSeven.signFormula sd] at hh
    exact hh
  let F : JDSeven.Design :=
    ⟨r,host,sub,hd,fun i hi => (ch i hi).2,fun i hi => (ch i hi).1,dis,
      fun p hp => (sz p hp).2.1,free,hr'⟩
  refine JDSeven.Design.finish F ⟨fun p hp => (sz p hp).2.2,dbl,hit⟩ ?_
  intro i hi
  obtain ⟨s,hs,m⟩ := real i hi
  change JNine.clear (r i)
  refine JNine.realizable (Finset.mem_powerset.mp hs) ?_ (sub i hi)
  simp only [ite_not,JNine.cut,JNine.D,PhaseRows.bit,PhaseRows.rowset] at m ⊢
  exact m
