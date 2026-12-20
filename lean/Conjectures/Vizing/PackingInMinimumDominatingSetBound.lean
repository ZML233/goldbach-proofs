import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max

/- Based on Mika Han, Three results on Vizing's conjecture, Section 5.
The pairing argument is adapted from PackingRemainderBlockCounts.
An independent set and its complement give the two covers at a packed centre. -/
open Finset
namespace PackedCells

private theorem rowCoverBound : (by
  classical
  exact ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let covers : SimpleGraph V → Finset V → Finset V → Prop :=
      fun F S T => ∀ v ∈ T, ∃ u ∈ S, u = v ∨ F.Adj u v
    let minCover : SimpleGraph V → Finset V → ℕ → Prop :=
      fun F T g => IsLeast {k : ℕ | ∃ S : Finset V, S.card = k ∧ covers F S T} g
    let pack : SimpleGraph V → Finset V → Prop :=
      fun F P => ∀ u ∈ P, ∀ v ∈ P, u ≠ v →
        ¬ ∃ x, (x = u ∨ F.Adj x u) ∧ (x = v ∨ F.Adj x v)
    let maxPack : SimpleGraph V → Finset V → ℕ → Prop :=
      fun F T q => IsGreatest
        {k : ℕ | ∃ S : Finset V, S ⊆ T ∧ S.card = k ∧ pack F S} q
    (∀ (S : Finset V) (g p : ℕ), minCover G S g → maxPack G S p →
      2 * g ≤ S.card + p) ∧
    (∀ (Z B : Finset V) (g p : ℕ), minCover G Finset.univ g →
      maxPack G Finset.univ p →
      (∀ x, (∃ z ∈ Z, z = x ∨ G.Adj z x) ∨ x ∈ B) →
      2 * g ≤ 2 * Z.card + B.card + p)) := by
  classical
  intro V _ G covers minCover pack maxPack
  have work (S : Finset V) : ∃ X P : Finset V, covers G X S ∧ P ⊆ S ∧ pack G P ∧
      2 * X.card ≤ S.card + P.card := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
    by_cases h : pack G S
    · exact ⟨S,S,(fun v hv => ⟨v,hv,Or.inl rfl⟩),Subset.refl _,h,by omega⟩
    dsimp only [pack] at h
    push Not at h
    obtain ⟨u,hu,v,hv,ne,x,hx,hy⟩ := h
    have hv' := mem_erase.mpr ⟨Ne.symm ne,hv⟩
    have hs : (S.erase u).erase v ⊂ S :=
      ⟨Subset.trans (erase_subset _ _) (erase_subset _ _),
        fun g => (mem_erase.mp (g hv)).1 rfl⟩
    obtain ⟨X,P,hX,hP,hp,hc⟩ := ih _ hs
    refine ⟨insert x X,P,?_,Subset.trans hP hs.1,hp,?_⟩
    · intro a ha
      by_cases e : a = u
      · subst a
        exact ⟨x,mem_insert_self _ _,hx⟩
      by_cases f : a = v
      · subst a
        exact ⟨x,mem_insert_self _ _,hy⟩
      obtain ⟨y,hy',hya⟩ := hX a (mem_erase.mpr ⟨f,mem_erase.mpr ⟨e,ha⟩⟩)
      exact ⟨y,mem_insert_of_mem hy',hya⟩
    · have he := card_erase_add_one hv'
      have hd := card_erase_add_one hu
      have hh := card_insert_le x X
      omega
  constructor
  · intro S g p hg hp
    obtain ⟨X,P,hX,hP,h,he⟩ := work S
    have a : g ≤ X.card := hg.2 ⟨X,rfl,hX⟩
    have b : P.card ≤ p := hp.2 ⟨P,hP,rfl,h⟩
    omega
  · intro Z B g p hg hp hcov
    obtain ⟨X,P,hX,hP,h,he⟩ := work B
    have b : P.card ≤ p := hp.2 ⟨P,subset_univ _,rfl,h⟩
    have a : g ≤ (Z ∪ X).card := by
      refine hg.2 ⟨Z ∪ X,rfl,?_⟩
      intro v _
      rcases hcov v with ⟨z,hz,hz'⟩|hv
      · exact ⟨z,mem_union_left _ hz,hz'⟩
      obtain ⟨x,hx,hx'⟩ := hX v hv
      exact ⟨x,mem_union_right _ hx,hx'⟩
    have c := card_union_le Z X
    omega

variable {V W : Type} [Fintype V] [Fintype W]

def near (G : SimpleGraph V) (x y : V) := x = y ∨ G.Adj x y

def reaches (G : SimpleGraph V) (S : Finset V) (x : V) := ∃ y ∈ S, near G y x

def covers (G : SimpleGraph V) (S T : Finset V) := ∀ x ∈ T, reaches G S x

lemma independentCover (H : SimpleGraph W) (P : Finset W) :
    ∃ I ⊆ P, covers H I P ∧ ∀ x ∈ I, ∀ y ∈ I, ¬ H.Adj y x := by
  classical
  let family := P.powerset.filter (fun I => ∀ x ∈ I, ∀ y ∈ I, ¬ H.Adj y x)
  have hne : family.Nonempty := ⟨∅, by simp [family]⟩
  obtain ⟨I,hI,hmax⟩ := exists_max_image family card hne
  obtain ⟨hsub,hind⟩ := mem_filter.mp hI
  have hIP := mem_powerset.mp hsub
  refine ⟨I,hIP,?_,hind⟩
  intro x hx
  by_contra hn
  have hnot : x ∉ I := fun h => hn ⟨x,h,Or.inl rfl⟩
  have hno (y : W) (hy : y ∈ I) : ¬ H.Adj y x := fun h => hn ⟨y,hy,Or.inr h⟩
  have hi : insert x I ∈ family := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx hIP),?_⟩
    intro a ha0 b hb0 hab
    rcases mem_insert.mp ha0 with rfl|ha
    · rcases mem_insert.mp hb0 with rfl|hb
      · exact H.loopless.irrefl _ hab
      · exact hno b hb hab
    · rcases mem_insert.mp hb0 with rfl|hb
      · exact hno a ha hab.symm
      · exact hind a ha b hb hab
  have hh := hmax _ hi
  rw [card_insert_of_notMem hnot] at hh
  omega

lemma centerCost (H : SimpleGraph W) (Z P T : Finset W) (h : ℕ)
    (hmin : ∀ S, covers H S univ → h ≤ S.card)
    (hbase : ∀ y, reaches H Z y ∨ y ∈ P)
    (hextra : ∀ y, y ∈ T ∨ reaches H Z y ∨ ∃ w ∈ P, H.Adj w y) :
    3*h ≤ 3*Z.card + 2*P.card + T.card := by
  classical
  obtain ⟨I,hIP,hi,hind⟩ := independentCover H P
  have h1 : h ≤ (Z ∪ I).card := by
    apply hmin
    intro y _
    rcases hbase y with ⟨z,hz,h⟩|hy
    · exact ⟨z,mem_union_left _ hz,h⟩
    obtain ⟨z,hz,h⟩ := hi y hy
    exact ⟨z,mem_union_right _ hz,h⟩
  have h2 : h ≤ ((Z ∪ (P \ I)) ∪ T).card := by
    apply hmin
    intro y _
    by_cases hZ : reaches H Z y
    · obtain ⟨z,hz,h⟩ := hZ
      exact ⟨z,mem_union_left _ (mem_union_left _ hz),h⟩
    have hy := (hbase y).resolve_left hZ
    by_cases hyi : y ∈ I
    · rcases hextra y with ht|hz|⟨w,hw,ha⟩
      · exact ⟨y,mem_union_right _ ht,Or.inl rfl⟩
      · exact (hZ hz).elim
      · have hw' : w ∉ I := fun he => hind y hyi w he ha
        exact ⟨w,mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hw,hw'⟩)),Or.inr ha⟩
    · exact ⟨y,mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hy,hyi⟩)),Or.inl rfl⟩
  have a := card_union_le Z I
  have b := card_union_le (Z ∪ (P \ I)) T
  have c := card_union_le Z (P \ I)
  have e := card_sdiff_add_card_eq_card hIP
  have f := card_le_card hIP
  omega

lemma cells [DecidableEq V] (G : SimpleGraph V) (Q B : Finset V) (hb : B ⊆ Q)
    (hc : covers G Q univ)
    (hp : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → ¬ ∃ x, near G i x ∧ near G j x) :
    ∃ C : V → Finset V, Q.biUnion C = univ ∧
      (∀ i ∈ Q, ∀ x ∈ C i, near G i x) ∧
      (∀ i ∈ Q, ∀ j ∈ Q, i ≠ j → Disjoint (C i) (C j)) ∧
      (∀ i ∈ B, ∀ x, near G i x → x ∈ C i) := by
  classical
  have pick (x : V) : ∃ i ∈ Q, near G i x ∧ (reaches G B x → i ∈ B) := by
    by_cases h : reaches G B x
    · obtain ⟨i,hi,he⟩ := h
      exact ⟨i,hb hi,he,fun _ => hi⟩
    obtain ⟨i,hi,he⟩ := hc x (mem_univ _)
    exact ⟨i,hi,he,fun hx => (h hx).elim⟩
  choose f hf hnear hh using pick
  let C := fun i => univ.filter fun x => f x = i
  refine ⟨C,?_,?_,?_,?_⟩
  · exact eq_univ_of_forall fun x => mem_biUnion.mpr ⟨f x,hf x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  · intro i _ x hx
    rw [← (mem_filter.mp hx).2]
    exact hnear x
  · intro i _ j _ hij
    exact disjoint_left.mpr fun x hx hy => hij ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  · intro i hi x hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_contra hne
    exact hp (f x) (hh x ⟨i,hi,hx⟩) i hi hne ⟨x,hnear x,hx⟩

end PackedCells

open PackedCells

set_option maxHeartbeats 4000000 in

theorem Conjectures.Vizing.PackingInMinimumDominatingSetBound : (by
  classical
  exact ∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
      (g h q : ℕ) (Q B : Finset V) (D : Finset (V × W)),
    let cov : {A : Type} → SimpleGraph A → Finset A → Finset A → Prop :=
      fun {A} K S T => ∀ v ∈ T, ∃ u ∈ S, u = v ∨ K.Adj u v
    let minD : {A : Type} → SimpleGraph A → Finset A → ℕ → Prop :=
      fun {A} K T k => IsLeast {m : ℕ | ∃ S : Finset A, S.card = m ∧ cov K S T} k
    let pack : {A : Type} → SimpleGraph A → Finset A → Prop :=
      fun {A} K P => ∀ u ∈ P, ∀ v ∈ P, u ≠ v →
        ¬ ∃ z : A, (u = z ∨ K.Adj u z) ∧ (v = z ∨ K.Adj v z)
    let maxPack : {A : Type} → [Fintype A] → SimpleGraph A → ℕ → Prop :=
      fun {A} _ K r => IsGreatest {m : ℕ | ∃ S : Finset A, S.card = m ∧ pack K S} r
    minD G Finset.univ g → minD H Finset.univ h → maxPack H q →
    cov (G.boxProd H) D Finset.univ →
    Q.card = g → cov G Q Finset.univ → B ⊆ Q → pack G B →
    3 * B.card * h + 2 * (g - B.card) * h ≤ 3 * D.card + (g - B.card) * q) := by
  classical
  intro V W _ _ G H g h q Q B D cov minD pack maxPack hg hh hq hD hQ hcov hb hpack
  obtain ⟨C,hall,hcent,hd,hforce⟩ := cells G Q B hb hcov hpack
  let R := D.filter fun z => z.1 ∉ B
  let E := D.filter fun z => z.1 ∈ B
  let X := fun y : W => (R.filter (fun z => z.2 = y)).image Prod.fst
  let P := fun i : V => (R.filter (fun z => z.1 ∈ C i)).image Prod.snd
  let T := fun i : V => univ.filter fun y => covers G (X y) (C i)
  let Z := fun i : V => univ.filter fun y => (i,y) ∈ E
  have partition : E.card + R.card = D.card := card_filter_add_card_filter_not (fun z : V × W => z.1 ∈ B)
  have xmem {x : V} {y : W} (hxy : (x,y) ∈ D) (hx : x ∉ B) : x ∈ X y :=
    mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_filter.mpr ⟨hxy,hx⟩,rfl⟩,rfl⟩
  have zmem {i : V} {y : W} (hiy : (i,y) ∈ D) (hi : i ∈ B) : y ∈ Z i :=
    mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨hiy,hi⟩⟩
  have pmem {x i : V} {y : W} (hxy : (x,y) ∈ D) (hx : x ∉ B) (hc : x ∈ C i) :
      y ∈ P i := mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_filter.mpr ⟨hxy,hx⟩,hc⟩,rfl⟩
  have unique {i b x : V} (hi : i ∈ Q) (hx : x ∈ C i) (hb' : b ∈ B)
      (ha : near G b x) : b = i := by
    by_contra ne
    exact disjoint_left.mp (hd b (hb hb') i hi ne) (hforce b hb' x ha) hx
  have vertical (i : V) (hi : i ∈ Q) (y : W) :
      y ∈ T i ∨ reaches H (Z i) y ∨ ∃ w ∈ P i, H.Adj w y := by
    by_cases hc : covers G (X y) (C i)
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _,hc⟩)
    right
    unfold covers at hc
    push Not at hc
    obtain ⟨x,hx,hbad⟩ := hc
    have along (a : V) (ha : (a,y) ∈ D) (had : near G a x) : reaches H (Z i) y := by
      by_cases he : a ∈ B
      · have heq := unique hi hx he had
        subst a
        exact ⟨y,zmem ha he,Or.inl rfl⟩
      exact (hbad ⟨a,xmem ha he,had⟩).elim
    obtain ⟨⟨a,w⟩,ha,he⟩ := hD (x,y) (mem_univ _)
    rcases he with eq | (⟨adj,eq⟩|⟨adj,eq⟩)
    · cases eq
      exact Or.inl (along x ha (Or.inl rfl))
    · change w = y at eq
      subst w
      exact Or.inl (along a ha (Or.inr adj))
    · change a = x at eq
      subst a
      by_cases hxb : x ∈ B
      · have heq := unique hi hx hxb (Or.inl rfl)
        subst x
        exact Or.inl ⟨w,zmem ha hxb,Or.inr adj⟩
      exact Or.inr ⟨w,pmem ha hxb hx,adj⟩
  have base (i : V) (hi : i ∈ B) (y : W) : reaches H (Z i) y ∨ y ∈ P i := by
    obtain ⟨⟨a,w⟩,ha,he⟩ := hD (i,y) (mem_univ _)
    rcases he with eq | (⟨adj,eq⟩|⟨adj,eq⟩)
    · cases eq
      exact Or.inl ⟨y,zmem ha hi,Or.inl rfl⟩
    · change w = y at eq
      change G.Adj a i at adj
      subst w
      have no : a ∉ B := by
        intro hab
        exact adj.ne (unique (hb hi) (hforce i hi i (Or.inl rfl)) hab (Or.inr adj))
      exact Or.inr (pmem ha no (hforce i hi a (Or.inr adj.symm)))
    · change a = i at eq
      subst a
      exact Or.inl ⟨w,zmem ha hi,Or.inr adj⟩
  have costB (i : V) (hi : i ∈ B) :
      3*h ≤ 3*(Z i).card + 2*(P i).card + (T i).card := by
    exact centerCost H (Z i) (P i) (T i) h
      (fun S hs => hh.2 ⟨S,rfl,hs⟩) (base i hi) (vertical i (hb hi))
  have maxH : IsGreatest {n : ℕ | ∃ S : Finset W, S ⊆ univ ∧ S.card = n ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ ∃ x, (x = u ∨ H.Adj x u) ∧ (x = v ∨ H.Adj x v)} q := by
    have equiv (S : Finset W) : pack H S ↔
        ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ ∃ x, (x = u ∨ H.Adj x u) ∧ (x = v ∨ H.Adj x v) := by
      dsimp only [pack]
      constructor <;> intro he u hu v hv ne <;> rintro ⟨x,hx,hy⟩ <;>
        exact he u hu v hv ne ⟨x,hx.imp Eq.symm SimpleGraph.Adj.symm,hy.imp Eq.symm SimpleGraph.Adj.symm⟩
    constructor
    · obtain ⟨S,hS,hs⟩ := hq.1
      exact ⟨S,subset_univ _,hS,(equiv S).mp hs⟩
    · rintro n ⟨S,_,hS,hs⟩
      exact hq.2 ⟨S,hS,(equiv S).mpr hs⟩
  have costQ (i : V) (hi : i ∈ Q \ B) :
      2*h ≤ 2*(P i).card + (T i).card + q := by
    apply (PackedCells.rowCoverBound W H).2 _ _ h q hh maxH
    intro y
    rcases vertical i (mem_sdiff.mp hi).1 y with hT|⟨w,hw,_⟩|⟨w,hw,ha⟩
    · exact Or.inr hT
    · exact ((mem_sdiff.mp hi).2 (mem_filter.mp (mem_filter.mp hw).2).2).elim
    · exact Or.inl ⟨w,hw,Or.inr ha⟩
  have hZ : (∑ i ∈ B, (Z i).card) ≤ E.card := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := B) (s := E)
      (fun x hx => (mem_filter.mp hx).2)]
    apply sum_le_sum
    intro i _
    refine le_trans ?_ (card_image_le (f := Prod.snd))
    apply card_le_card
    intro y hy
    exact mem_image.mpr ⟨(i,y),mem_filter.mpr ⟨(mem_filter.mp hy).2,rfl⟩,rfl⟩
  have hP : (∑ i ∈ Q, (P i).card) ≤ R.card := by
    let A := fun i => R.filter fun z => z.1 ∈ C i
    have dis : Set.PairwiseDisjoint (↑Q : Set V) A := by
      intro i hi j hj ne
      exact disjoint_left.mpr fun z zi zj => disjoint_left.mp (hd i hi j hj ne)
        (mem_filter.mp zi).2 (mem_filter.mp zj).2
    have sub : Q.biUnion A ⊆ R := by
      intro z hz
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hz
      exact (mem_filter.mp hi).1
    have hc := card_le_card sub
    rw [card_biUnion dis] at hc
    exact le_trans (sum_le_sum fun i _ => card_image_le (s := A i) (f := Prod.snd)) hc
  have hT : (∑ i ∈ Q, (T i).card) ≤ R.card := by
    have he : (∑ i ∈ Q, (T i).card) = ∑ y : W, (Q.filter (fun i => y ∈ T i)).card := by
      simp only [T,mem_filter,mem_univ,true_and,card_eq_sum_ones,sum_filter]
      rw [sum_comm]
    rw [he,card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ) (s := R)
      (fun x _ => mem_univ _)]
    apply sum_le_sum
    intro y _
    let J := Q.filter (fun i => y ∈ T i)
    have hc : covers G (X y ∪ (Q \ J)) univ := by
      intro x hx
      rw [← hall] at hx
      obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
      by_cases hj : i ∈ J
      · obtain ⟨a,ha,had⟩ := (mem_filter.mp (mem_filter.mp hj).2).2 x hx
        exact ⟨a,mem_union_left _ ha,had⟩
      exact ⟨i,mem_union_right _ (mem_sdiff.mpr ⟨hi,hj⟩),hcent i hi x hx⟩
    have hc' : g ≤ (X y ∪ (Q \ J)).card := hg.2 ⟨_,rfl,hc⟩
    have := card_union_le (X y) (Q \ J)
    have := card_sdiff_add_card_eq_card (show J ⊆ Q from filter_subset _ _)
    have hx : (X y).card ≤ (R.filter fun x => x.2 = y).card := card_image_le
    change J.card ≤ _
    omega
  have h1 := sum_le_sum costB
  have h2 := sum_le_sum costQ
  simp only [sum_const,smul_eq_mul,sum_add_distrib,← Finset.mul_sum] at h1 h2
  rw [card_sdiff_of_subset hb,hQ] at h2
  rw [← sum_sdiff hb] at hP hT
  rw [mul_assoc, mul_assoc 2, mul_left_comm 3, mul_left_comm 2]
  omega

