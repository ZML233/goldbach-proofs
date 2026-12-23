import Mathlib
import Conjectures.FiveFlow.Z5ConnectivityParentBridge
import Conjectures.FiveFlow.Z5ConnectivityContractionAndThetaClosure
import Conjectures.FiveFlow.PlanarThreeEcZ5Connectivity
import Conjectures.FiveFlow.JlptTwoTreeGroupConnectivityAndSparsity
import Conjectures.FiveFlow.Z3MonotonicityAndThickeningDensityBounds
import Conjectures.FiveFlow.IntegerModularEquivalence
-- Adapted portions of Z5ConnectivityContractionAndThetaClosure and Z5ConnectivityParentBridge, goldbach-proofs, Apache-2.0.
-- We generalize the forward contraction and use a descending split measure.
namespace Split23
open Finset
abbrev K : Type := ZMod 5
def BI (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (f : E → K) (x : V) : K :=
    ∑ e : E, ((if t e = x then f e else (0 : K)) - (if h e = x then f e else (0 : K)))
def Z5 (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (t h : E → V) : Prop :=
    ∀ β : V → K, (∑ v : V, β v) = (0 : K) →
      ∃ f : E → K, (∀ e : E, f e ≠ (0 : K)) ∧ ∀ v : V, BI V E t h f v = β v
def Cut (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (S : Finset V) : Finset E :=
    Finset.univ.filter (fun e : E => ¬ (t e ∈ S ↔ h e ∈ S))
def T3 (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (t h : E → V) : Prop :=
    ∀ S : Finset V, S.Nonempty → (Finset.univ \ S).Nonempty → 3 ≤ (Cut V E t h S).card
def Deg (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (v : V) : ℕ :=
    (Finset.univ.filter (fun e : E => t e = v)).card +
    (Finset.univ.filter (fun e : E => h e = v)).card
def Cb (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) : Prop := ∀ v : V, Deg V E t h v = 3
def Ph (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (t h : E → V) : ℕ :=
    ∑ v : V, (Deg V E t h v - 3)
def Adj (V E : Type) (t h : E → V) (x y : V) : Prop :=
    ∃ e : E, (t e = x ∧ h e = y) ∨ (h e = x ∧ t e = y)
def Cn (V E : Type) (t h : E → V) : Prop := ∀ u v : V, Relation.ReflTransGen (Adj V E t h) u v
def T2 (V E : Type) [DecidableEq V] (t h : E → V) : Prop :=
    ∀ w : V, ∀ u v : {x : V // x ≠ w}, Relation.ReflTransGen (fun x y => Adj V E t h x.1 y.1) u v
def C2 (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (g : E → ZMod 2) : Prop :=
    ∀ v : V, (∑ e : E, ((if t e = v then g e else (0 : ZMod 2)) +
      (if h e = v then g e else (0 : ZMod 2)))) = (0 : ZMod 2)
def Gg (V E : Type) [Fintype E] [DecidableEq V] (r : ℕ) (t h : E → V) : Prop :=
    ∀ g : E → ZMod 2, C2 V E t h g → (∃ e : E, g e ≠ (0 : ZMod 2)) →
      r ≤ (Finset.univ.filter (fun e : E => g e ≠ (0 : ZMod 2))).card
def CD (V E : Type) (t h : E → V) : Prop :=
    ∃ (u v : V) (k : ℕ) (a : Fin k → ℕ)
      (pe : ∀ i : Fin k, Fin (a i) → E) (pv : ∀ i : Fin k, Fin (a i + 1) → V),
      u ≠ v ∧ 2 ≤ k ∧ (∀ i, 1 ≤ a i ∧ a i ≤ 4) ∧ 4 ≤ (∑ i : Fin k, (4 - a i)) ∧
      (∀ i, pv i 0 = u ∧ pv i (Fin.last (a i)) = v) ∧
      (∀ (i : Fin k) (r : Fin (a i)),
        (t (pe i r) = pv i r.castSucc ∧ h (pe i r) = pv i r.succ) ∨
        (h (pe i r) = pv i r.castSucc ∧ t (pe i r) = pv i r.succ)) ∧
      Function.Injective (fun p : Σ i : Fin k, Fin (a i) => pe p.1 p.2) ∧
      (∀ (i : Fin k) (r : Fin (a i + 1)), 0 < r.val → r.val < a i → pv i r ≠ u ∧ pv i r ≠ v) ∧
      (∀ (i₁ i₂ : Fin k) (r₁ : Fin (a i₁ + 1)) (r₂ : Fin (a i₂ + 1)),
        0 < r₁.val → r₁.val < a i₁ → 0 < r₂.val → r₂.val < a i₂ →
        pv i₁ r₁ = pv i₂ r₂ → i₁ = i₂ ∧ r₁.val = r₂.val) ∧
      (∀ w : V, ∃ (i : Fin k) (r : Fin (a i + 1)), pv i r = w)
def Pl (V E : Type) [Fintype V] [Fintype E] (t h : E → V) : Prop :=
    let ep : E × Bool → V := fun d => if d.2 then h d.1 else t d.1
    let α : Equiv.Perm (E × Bool) := Equiv.prodCongr (Equiv.refl E) (Equiv.swap false true)
    ∃ (σ : Equiv.Perm (E × Bool)) (nf : ℕ) (face : E × Bool → Fin nf),
      (∀ d, ep (σ d) = ep d) ∧ (∀ v, ∃ d, ep d = v) ∧
      (∀ d₁ d₂, ep d₁ = ep d₂ → ∃ k : ℕ, (σ ^ k) d₁ = d₂) ∧
      (∀ d₁ d₂, Relation.ReflTransGen (fun x y => σ x = y ∨ α x = y) d₁ d₂) ∧
      Function.Surjective face ∧
      (∀ d₁ d₂, (face d₁ = face d₂ ↔ ∃ k : ℕ, ((α * σ) ^ k) d₁ = d₂)) ∧
      (Fintype.card V : ℤ) - (Fintype.card E : ℤ) + (nf : ℤ) = 2
def S3 (V E : Type) [DecidableEq V] (t h : E → V) (S : Finset V) (H : Finset E)
      (hH : ∀ e ∈ H, t e ∈ S ∧ h e ∈ S) : Prop :=
    T3 {v : V // v ∈ S} {e : E // e ∈ H}
      (fun e => ⟨t e.1, (hH e.1 e.2).1⟩) (fun e => ⟨h e.1, (hH e.1 e.2).2⟩)
def All3 : Prop :=
    ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
      T3 V E t h → Z5 V E t h
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {t h : E → V}
lemma cutSymm (t h : E → V) (S : Finset V) :
    Cut V E t h (univ \ S) = Cut V E t h S := by
  ext e
  simp [Cut,not_iff_not]
lemma cutSing (n : ∀ e, t e ≠ h e) (v : V) :
    (Cut V E t h {v}).card = Deg V E t h v := by
  unfold Deg
  rw [← card_union_of_disjoint (by
    refine disjoint_left.mpr ?_
    intro e he he'
    exact n e ((mem_filter.mp he).2.trans (mem_filter.mp he').2.symm))]
  congr 1
  ext e
  have := n e
  simp [Cut]
  grind
lemma minDeg (big : 2 ≤ Fintype.card V) (c : T3 V E t h) (v : V) :
    3 ≤ Deg V E t h v := by
  have hs : ((univ : Finset V) \ {v}).Nonempty := by
    rw [← card_pos,card_sdiff_of_subset (subset_univ _), card_univ,card_singleton]; omega
  apply (c {v} (singleton_nonempty _) hs).trans
  unfold Deg
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro e he
  simp [Cut] at *
  grind
lemma phEq (big : 2 ≤ Fintype.card V) (c : T3 V E t h) :
    Ph V E t h + 3 * Fintype.card V = 2 * Fintype.card E := by
  have hdeg (p : E → V) :
      (∑ v, (univ.filter (fun e => p e = v)).card) = Fintype.card E := by
    simpa using sum_fiberwise (univ : Finset E) p (fun _ => (1:ℕ))
  have ht : ∑ v, Deg V E t h v = 2 * Fintype.card E := by
    simp only [Deg,sum_add_distrib,hdeg,two_mul]
  rw [←ht,show 3 * Fintype.card V = ∑ _v : V, (3:ℕ) by simp [mul_comm],Ph,←sum_add_distrib]
  exact sum_congr rfl fun v _ => Nat.sub_add_cancel (minDeg big c v)
lemma submod (t h : E → V) (A B : Finset V) :
    (Cut V E t h (A ∩ B)).card + (Cut V E t h (A ∪ B)).card ≤
      (Cut V E t h A).card + (Cut V E t h B).card := by
  simp only [Cut,card_filter,←sum_add_distrib]
  apply sum_le_sum
  intro e _
  simp only [mem_inter,mem_union]
  split_ifs <;> grind
def Bad (t h : E → V) (v : V) (i j : E) :=
  ∃ A : Finset V, v ∉ A ∧ (Cut V E t h A).card ≤ 3 ∧
    i ∈ Cut V E t h A ∧ j ∈ Cut V E t h A
lemma chooseSafe (n : ∀ e, t e ≠ h e) (c : T3 V E t h) (p : T2 V E t h)
    {v : V} (hv : 4 ≤ Deg V E t h v) {i j k : E} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hi : t i = v ∨ h i = v) (hj : t j = v ∨ h j = v) (hk : t k = v ∨ h k = v) :
    ¬ Bad t h v i j ∨ ¬ Bad t h v i k := by
  by_contra! bad
  obtain ⟨⟨A,va,a,ia,ja⟩,⟨B,vb,b,ib,kb⟩⟩ := bad
  let S := A ∪ B
  have vs : v ∉ S := by simp [S,va,vb]
  have ne : (A ∩ B).Nonempty := by
    simp [Cut] at ia ib
    rcases hi with e|e
    · exact ⟨h i,by simp; grind⟩
    · exact ⟨t i,by simp; grind⟩
  have ab := c (A ∩ B) ne ⟨v, by simp [va]⟩
  have bound : (Cut V E t h S).card ≤ 3 := by
    have := submod t h A B
    unfold S
    omega
  have eq : Cut V E t h S = {i,j,k} := by
    symm
    apply eq_of_subset_of_card_le _ (bound.trans (by simp [ij,ik,jk]))
    intro e he
    simp [Cut,S] at ia ib ja kb he ⊢
    grind
  obtain ⟨u,hu⟩ := ne
  have us : u ∈ S := mem_union_left _ (mem_inter.mp hu).1
  have all (y : V) (ny : y ≠ v) : y ∈ S := by
    have nu : u ≠ v := ne_of_mem_of_not_mem us vs
    have path := p v ⟨u,nu⟩ ⟨y,ny⟩
    suffices ∀ z : {x : V // x ≠ v}, Relation.ReflTransGen
        (fun x y => Adj V E t h x.1 y.1) (⟨u,nu⟩ : {x : V // x ≠ v}) z → z.val ∈ S from
      this ⟨y,ny⟩ path
    intro z r
    induction r with
    | refl => exact us
    | @tail x y _ e hx =>
      by_contra hy
      obtain ⟨d,hd⟩ := e
      have m : d ∈ Cut V E t h S := by simp [Cut];grind
      rw [eq] at m
      simp only [mem_insert,mem_singleton] at m
      have := x.2
      have := y.2
      grind
  have s : univ \ S = {v} := by
    ext y
    simp
    grind
  rw [← cutSymm t h S,s,cutSing n] at bound
  omega
def mov (v : V) (i j : E) (z : Option V) (t : E → V) (e : Option E) :=
  Option.elim e z (fun e => if (e = i ∨ e = j) ∧ t e = v then none else some (t e))
lemma moveSafe (n : ∀ e, t e ≠ h e) (c : T3 V E t h) {v : V} {i j : E}
    (ij : i ≠ j) (hi : t i = v ∨ h i = v) (hj : t j = v ∨ h j = v)
    (safe : ¬ Bad t h v i j) :
    T3 (Option V) (Option E) (mov v i j none t) (mov v i j (some v) h) := by
  let D := fun S => Cut (Option V) (Option E) (mov v i j none t) (mov v i j (some v) h) S
  have bound (S : Finset (Option V)) (hs : S.Nonempty) (nu : some v ∉ S) : 3 ≤ (D S).card := by
    let A : Finset V := univ.filter (fun w => some w ∈ S)
    let B := Cut V E t h A
    have va : v ∉ A := by simp [A,nu]
    by_cases hn : none ∈ S
    · have mn : none ∈ D S := mem_filter.mpr ⟨mem_univ _,by simp [mov,hn,nu]⟩
      by_cases ha : A.Nonempty
      · have cb : 3 ≤ B.card := c A ha ⟨v,by simp [va]⟩
        let U := (B.erase i).erase j
        have ss : insert none (U.image some) ⊆ D S := by
          refine insert_subset mn ?_
          rintro e m
          obtain ⟨d,hd,rfl⟩ := mem_image.mp m
          simp [U,B,Cut,A] at hd
          exact mem_filter.mpr ⟨mem_univ _,by simp [mov,hd.1,hd.2.1,hd.2.2]⟩
        have card := card_le_card ss
        rw [card_insert_of_notMem (by simp),card_image_of_injective _ (Option.some_injective E)] at card
        have low : B.card ≤ U.card + 2 := by
          unfold U
          have := card_le_card (show B ⊆ insert i (insert j ((B.erase i).erase j)) by intro x; simp;grind)
          have := card_insert_le i (insert j ((B.erase i).erase j))
          have := card_insert_le j ((B.erase i).erase j)
          omega
        by_contra! d
        apply safe
        refine ⟨A,va,by change B.card ≤ 3;omega,?_,?_⟩
        · change i ∈ B
          by_contra z
          unfold U at card
          rw [erase_eq_of_notMem z] at card
          have := card_le_card (show B ⊆ insert j (B.erase j) by intro x; simp;grind)
          have := card_insert_le j (B.erase j)
          omega
        · change j ∈ B
          by_contra z
          unfold U at card
          rw [erase_eq_of_notMem (fun h => z (mem_of_mem_erase h))] at card
          have := card_le_card (show B ⊆ insert i (B.erase i) by intro x; simp;grind)
          have := card_insert_le i (B.erase i)
          omega
      · have e : S = {none} := by
          ext x
          cases x with
          | none => simp [hn]
          | some x =>
            have hx : some x ∉ S := fun m => ha ⟨x,by simp [A,m]⟩
            simp [hx]
        rw [e]
        have sub : ({none,some i,some j} : Finset (Option E)) ⊆ D {none} := by
          intro z hz
          have ni := n i
          have nj := n j
          simp at hz
          refine mem_filter.mpr ⟨mem_univ _,?_⟩
          rcases hz with rfl|rfl|rfl <;> simp [mov] <;> grind
        exact le_trans (by simp [ij]) (card_le_card sub)
    · have ha : A.Nonempty := by
        obtain ⟨_|x,hx⟩ := hs
        · contradiction
        exact ⟨x,by simp [A,hx]⟩
      apply (c A ha ⟨v,by simp [va]⟩).trans
      rw [← card_image_of_injective _ (Option.some_injective E)]
      apply card_le_card
      intro z hz
      obtain ⟨e,m,rfl⟩ := mem_image.mp hz
      simp [Cut,A] at m
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      simp [mov]
      split_ifs <;> grind
  intro S hs ht
  by_cases h : some v ∈ S
  · have := bound _ ht (by simp [h])
    unfold D at this
    rw [cutSymm] at this
    exact this
  exact bound _ hs h
lemma contract (n : Z5 V E t h) (S : Finset V) (ne : S.Nonempty) :
    Z5 (Option {v : V // v ∉ S}) {e : E // ¬ (t e ∈ S ∧ h e ∈ S)}
      (fun e => FlowZ.collapse S (t e.1)) (fun e => FlowZ.collapse S (h e.1)) := by
  intro c hz
  obtain ⟨b, hb, he⟩ := FlowZ.lift_zero S ne c hz
  obtain ⟨f,hn,hb'⟩ := n b hb
  let T := fun e : {e : E // ¬ (t e ∈ S ∧ h e ∈ S)} => FlowZ.collapse S (t e.1)
  let D := fun e : {e : E // ¬ (t e ∈ S ∧ h e ∈ S)} => FlowZ.collapse S (h e.1)
  let g := fun e : {e : E // ¬ (t e ∈ S ∧ h e ∈ S)} => f e.1
  have ha (x : {v : V // v ∉ S}) : FlowZ.BI _ _ T D g (some x) = c (some x) :=
    (FlowZ.outer_eq t h S f x).symm.trans ((hb' x.1).trans (he x))
  refine ⟨g, fun e => hn e.1, ?_⟩
  intro x
  cases x with
  | some x => exact ha x
  | none =>
    have hu := FlowZ.div_zero T D g
    rw [Fintype.sum_option] at hu hz
    simp_rw [ha] at hu
    exact add_right_cancel (hu.trans hz.symm)

lemma movepull (v : V) (i j : E)
    (c : Z5 (Option V) (Option E) (mov v i j none t) (mov v i j (some v) h)) :
    Z5 V E t h := by
  intro β hb
  obtain ⟨f,n,z⟩ := c (fun x => x.elim 0 β) (by simp [Fintype.sum_option,hb])
  let g : E → K := fun e => f (some e)
  have hx (x : V) (ne : x ≠ v) : BI V E t h g x = β x := by
    have hs := z (some x)
    unfold BI at hs
    rw [Fintype.sum_option] at hs
    have zn : ((if mov v i j none t none = some x then f none else 0) -
         (if mov v i j (some v) h none = some x then f none else 0)) = 0 := by
      rw [ite_eq_right (by simp [mov]),ite_eq_right (by simp [mov,ne.symm]),sub_zero]
    rw [zn,zero_add] at hs
    simp only [Option.elim_some] at hs
    rw [←hs]
    apply sum_congr rfl
    intro e _
    simp only [g,mov,Option.elim_some]
    split_ifs <;> grind
  refine ⟨g,fun e => n _,fun x => ?_⟩
  by_cases ne : x ≠ v
  · exact hx x ne
  have hh : (∑ u, BI V E t h g u) = ∑ u, β u := (FlowZ.div_zero t h g).trans hb.symm
  rw [← add_sum_erase _ _ (mem_univ x),← add_sum_erase _ β (mem_univ x)] at hh
  have ht : (∑ u ∈ univ.erase x, BI V E t h g u) = ∑ u ∈ univ.erase x, β u := by
    exact sum_congr rfl fun a ha => hx a (by have := (mem_erase.mp ha).1;grind)
  rw [ht] at hh
  exact add_right_cancel hh
lemma moveDrop (n : ∀ e, t e ≠ h e) (c : T3 V E t h)
    {v : V} {i j : E} (ij : i ≠ j) (hi : t i = v ∨ h i = v) (hj : t j = v ∨ h j = v)
    (safe : ¬ Bad t h v i j) :
    (∀ e, mov v i j none t e ≠ mov v i j (some v) h e) ∧
    T3 (Option V) (Option E) (mov v i j none t) (mov v i j (some v) h) ∧
    Ph (Option V) (Option E) (mov v i j none t) (mov v i j (some v) h) + 1 = Ph V E t h ∧
    (Z5 (Option V) (Option E) (mov v i j none t) (mov v i j (some v) h) → Z5 V E t h) := by
  have m := moveSafe n c ij hi hj safe
  refine ⟨?_,m,?_,movepull v i j⟩
  · rintro (_|e)
    · simp [mov]
    have := n e
    simp [mov]
    split_ifs <;> grind
  · have b : 2 ≤ Fintype.card V := by
      exact Fintype.one_lt_card_iff.mpr ⟨t i,h i,n i⟩
    have l := phEq b c
    have r := phEq (by rw [Fintype.card_option];omega) m
    rw [Fintype.card_option,Fintype.card_option] at r
    omega
lemma terminal (cn : Cn V E t h) (cu : Cb V E t h)
    (S : Finset V) (H : Finset E) (hh : ∀ e ∈ H, t e ∈ S ∧ h e ∈ S)
    (big : 2 ≤ S.card) (c : S3 V E t h S H hh) : S = univ ∧ H = univ := by
  let T : ↥H → ↥S := fun e => ⟨t e.1,(hh e.1 e.2).1⟩
  let D : ↥H → ↥S := fun e => ⟨h e.1,(hh e.1 e.2).2⟩
  have closed (v : V) (hv : v ∈ S) (e : E) (he : t e = v ∨ h e = v) : e ∈ H := by
    let inc (f : E → V) := univ.filter (fun d => f d = v)
    let sub (f : ↥H → ↥S) := (univ.filter (fun d => f d = ⟨v,hv⟩)).image Subtype.val
    have lo : 3 ≤ (sub T).card + (sub D).card := by
      simp only [sub,card_image_of_injective _ Subtype.val_injective]
      exact minDeg (by simpa) (show T3 ↥S ↥H T D from c) ⟨v,hv⟩
    have up : (inc t).card + (inc h).card = 3 := cu v
    have st : sub T ⊆ inc t := by
      rintro d hd
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hd
      exact mem_filter.mpr ⟨mem_univ _,congrArg Subtype.val (mem_filter.mp hw).2⟩
    have sd : sub D ⊆ inc h := by
      rintro d hd
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hd
      exact mem_filter.mpr ⟨mem_univ _,congrArg Subtype.val (mem_filter.mp hw).2⟩
    have ht := card_le_card st
    have hd := card_le_card sd
    rcases he with he|he
    · have : e ∈ sub T := by rw [eq_of_subset_of_card_le st (by omega)];simp [inc,he]
      obtain ⟨w,_,rfl⟩ := mem_image.mp this
      exact w.2
    · have : e ∈ sub D := by rw [eq_of_subset_of_card_le sd (by omega)];simp [inc,he]
      obtain ⟨w,_,rfl⟩ := mem_image.mp this
      exact w.2
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < S.card by omega)
  have all (x : V) : x ∈ S := by
    have p := cn v x
    induction p with
    | refl => exact hv
    | @tail a b _ e ha =>
      obtain ⟨d,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := e
      · exact (hh d (closed _ ha d (.inl rfl))).2
      · exact (hh d (closed _ ha d (.inr rfl))).1
  exact ⟨eq_univ_of_forall all,eq_univ_of_forall fun e => closed _ (all (t e)) e (.inl rfl)⟩
abbrev Side (S : Finset V) (t h : E → V) := {e : E // t e ∈ S ∧ h e ∈ S}
def ltS (S : Finset V) (t h : E → V) (e : Side S t h) : ↥S := ⟨t e.1,e.2.1⟩
def rtS (S : Finset V) (t h : E → V) (e : Side S t h) : ↥S := ⟨h e.1,e.2.2⟩
lemma sideT {A B : Finset V} {u : V} (au : A ∩ B = {u})
    (s : ∀ e, (t e ∈ A ∧ h e ∈ A) ∨ (t e ∈ B ∧ h e ∈ B))
    (c : T3 V E t h) : T3 ↥A (Side A t h) (ltS A t h) (rtS A t h) := by
  have mu := mem_inter.mp (show u ∈ A ∩ B by simp [au])
  let q : V → ↥A := fun v => if hv : v ∈ A then ⟨v,hv⟩ else ⟨u,mu.1⟩
  have eq (v : V) (hv : v ∈ A) : q v = ⟨v,hv⟩ := dif_pos hv
  have d (v : V) (hv : v ∈ B) : q v = ⟨u,mu.1⟩ := by
    by_cases z : v ∈ A
    · rw [eq v z]
      apply Subtype.ext
      simpa [au] using mem_inter.mpr (show v ∈ A ∧ v ∈ B from ⟨z,hv⟩)
    exact dif_neg z
  rintro X ⟨x,hx⟩ ⟨y,hy⟩
  let R := univ.filter fun v => q v ∈ X
  have a : x.1 ∈ R := mem_filter.mpr ⟨mem_univ _,by rw [eq _ x.2];exact hx⟩
  have b : y.1 ∈ univ \ R := by
    exact mem_sdiff.mpr ⟨mem_univ _,fun r => (mem_sdiff.mp hy).2 (by
      have z := (mem_filter.mp r).2
      rw [eq _ y.2] at z
      exact z)⟩
  apply (c R ⟨_,a⟩ ⟨_,b⟩).trans
  apply le_trans _ (card_image_le (f := Subtype.val))
  apply card_le_card
  intro e he
  have ne : ¬ (q (t e) ∈ X ↔ q (h e) ∈ X) := by simpa [R,Cut] using he
  rcases s e with l|r
  · rw [eq _ l.1,eq _ l.2] at ne
    exact mem_image.mpr ⟨⟨e,l⟩,mem_filter.mpr ⟨mem_univ _,ne⟩,rfl⟩
  · rw [d _ r.1,d _ r.2] at ne
    exact False.elim (ne Iff.rfl)

lemma sideZ {A B : Finset V} {u : V} (au : A ∩ B = {u}) (ab : A ∪ B = univ)
    (s : ∀ e, (t e ∈ A ∧ h e ∈ A) ∨ (t e ∈ B ∧ h e ∈ B))
    (p : Z5 ↥A (Side A t h) (ltS A t h) (rtS A t h))
    (r : Z5 ↥B (Side B t h) (ltS B t h) (rtS B t h)) : Z5 V E t h := by
  intro β hb
  have mu := mem_inter.mp (show u ∈ A ∩ B by simp [au])
  let F : ↥B → K := fun v => β v.val
  let γ : ↥B → K := fun v => F v - if (⟨u,mu.2⟩ : ↥B) = v then ∑ w, F w else 0
  obtain ⟨g,gn,ge⟩ := r γ (by simp [γ,sum_sub_distrib])
  let f : E → K := fun e => if z : t e ∈ B ∧ h e ∈ B then g ⟨e,z⟩ else 1
  have fn : ∀ e, f e ≠ 0 := by
    intro e;unfold f;split
    · apply gn
    · decide
  let H := univ.filter fun e => t e ∈ A ∧ h e ∈ A
  have hh : ∀ e ∈ H, t e ∈ A ∧ h e ∈ A := fun _ m => (mem_filter.mp m).2
  have pa : FlowZ.Z5Conn ↥A ↥H
      (fun e => ⟨t e.1,(hh _ e.2).1⟩) (fun e => ⟨h e.1,(hh _ e.2).2⟩) := by
    intro δ hd
    obtain ⟨a,n,z⟩ := p δ hd
    let e : ↥H ≃ Side A t h := ⟨fun x => ⟨x.1, hh _ x.2⟩,fun x =>
      ⟨x.1, mem_filter.mpr ⟨mem_univ _, x.2⟩⟩,fun _ => rfl,fun _ => rfl⟩
    refine ⟨fun x => a (e x), fun _ => n _, fun x => ?_⟩
    rw [←z x,FlowZ.BI,BI,← Equiv.sum_comp e]
    rfl
  apply FlowZ.repair t h A H hh pa β hb f fn
  intro v va
  have vb : v ∈ B := (mem_union.mp (show v ∈ A ∪ B by simp [ab])).resolve_left va
  have nv : u ≠ v := fun e => va (e ▸ mu.1)
  have w := ge ⟨v,vb⟩
  simp only [γ,F,Subtype.mk.injEq,ite_eq_right nv,sub_zero] at w
  rw [← w,FlowZ.BI,BI,← Fintype.sum_subtype_add_sum_subtype (fun e => t e ∈ B ∧ h e ∈ B)]
  rw [sum_eq_zero (s := (univ : Finset {e : E // ¬ (t e ∈ B ∧ h e ∈ B)})) (by
    intro e _
    have a := (s e.1).resolve_right e.2
    have b : t e.1 ≠ v := fun z => va (z ▸ a.1)
    have c : h e.1 ≠ v := fun z => va (z ▸ a.2)
    simp [b,c]),add_zero]
  apply sum_congr rfl
  intro e _
  simp [f,e.2,ltS,rtS,Subtype.ext_iff]
lemma sideMeasures {A B : Finset V} {u : V} (au : A ∩ B = {u}) (ab : A ∪ B = univ)
    (a : 2 ≤ A.card) (b : 2 ≤ B.card) (n : ∀ e, t e ≠ h e)
    (s : ∀ e, (t e ∈ A ∧ h e ∈ A) ∨ (t e ∈ B ∧ h e ∈ B))
    (c : T3 V E t h) :
    let p := Ph ↥A (Side A t h) (ltS A t h) (rtS A t h)
    let q := Ph ↥B (Side B t h) (ltS B t h) (rtS B t h)
    p + q + 3 = Ph V E t h ∧ A.card + p + 4 ≤ Fintype.card V + Ph V E t h ∧
    B.card + q + 4 ≤ Fintype.card V + Ph V E t h := by
  have ca := sideT au s c
  have cb := sideT ((inter_comm _ _).trans au) (fun e => (s e).symm) c
  have ha := phEq (by simpa) ca
  have hb := phEq (by simpa) cb
  have hab := card_union_add_card_inter A B
  rw [au,ab,card_singleton,card_univ] at hab
  have globalEq := phEq (by omega) c
  have eq : Fintype.card (Side A t h) + Fintype.card (Side B t h) = Fintype.card E := by
    let F := fun C : Finset V => univ.filter fun e => t e ∈ C ∧ h e ∈ C
    have hu : F A ∪ F B = univ := by ext e;simpa [F] using s e
    have hi : F A ∩ F B = ∅ := by
      ext e
      simp [F]
      have := n e
      have tt : t e ∈ A ∩ B ↔ t e = u := by rw [au];simp
      have hh : h e ∈ A ∩ B ↔ h e = u := by rw [au];simp
      simp only [mem_inter] at tt hh
      grind
    have := card_union_add_card_inter (F A) (F B)
    rw [hu,hi,card_empty,card_univ,add_zero] at this
    simp only [Side,Fintype.card_subtype]
    exact this.symm
  rw [Fintype.card_coe] at ha hb
  dsimp only
  omega
lemma plMap {V' E' : Type} [Fintype V'] [Fintype E'] {t' h' : E' → V'}
    (a : V ≃ V') (b : E ≃ E') (ht : ∀ e, t' (b e) = a (t e)) (hh : ∀ e, h' (b e) = a (h e))
    (p : Pl V E t h) : Pl V' E' t' h' := by
  unfold Pl at p ⊢
  dsimp only at p ⊢
  obtain ⟨σ,n,f,fixp,sur,orb,walk,fs,fo,chi⟩ := p
  let l := Equiv.prodCongr b (Equiv.refl Bool)
  let r : Equiv.Perm (E' × Bool) := (l.symm.trans σ).trans l
  let z : Equiv.Perm (E × Bool) := Equiv.prodCongr (Equiv.refl E) (Equiv.swap false true)
  let z' : Equiv.Perm (E' × Bool) := Equiv.prodCongr (Equiv.refl E') (Equiv.swap false true)
  have rt (x) : r (l x) = l (σ x) := by simp [r]
  have zt (x) : z' (l x) = l (z x) := rfl
  have pow (s : Equiv.Perm (E × Bool)) (d : Equiv.Perm (E' × Bool))
      (e : ∀ x, d (l x) = l (s x)) (k : ℕ) (x) : (d ^ k) (l x) = l ((s ^ k) x) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ',pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,ih,e]
  have ep (x : E × Bool) : (if (l x).2 then h' (l x).1 else t' (l x).1) =
      a (if x.2 then h x.1 else t x.1) := by
    rcases x with ⟨x,_|_⟩
    · exact ht _
    · exact hh _
  refine ⟨r,n,f ∘ l.symm,?_,?_,?_,?_,fs.comp l.symm.surjective,?_,?_⟩
  · intro x
    obtain ⟨x,rfl⟩ := l.surjective x
    rw [rt,ep,ep,fixp]
  · intro v
    obtain ⟨y,rfl⟩ := a.surjective v
    obtain ⟨x,hx⟩ := sur y
    exact ⟨l x,(ep x).trans (congrArg a hx)⟩
  · intro x y
    obtain ⟨x,rfl⟩ := l.surjective x
    obtain ⟨y,rfl⟩ := l.surjective y
    rw [ep,ep]
    intro m
    obtain ⟨k,hk⟩ := orb x y (a.injective m)
    exact ⟨k,(pow σ r rt k x).trans (congrArg l hk)⟩
  · intro x y
    obtain ⟨x,rfl⟩ := l.surjective x
    obtain ⟨y,rfl⟩ := l.surjective y
    have w := walk x y
    induction w with
    | refl => exact .refl
    | @tail d e _ he ih =>
      apply ih.tail
      rcases he with rfl|rfl
      · exact .inl (rt d)
      · exact .inr (zt d)
  · intro x y
    obtain ⟨x,rfl⟩ := l.surjective x
    obtain ⟨y,rfl⟩ := l.surjective y
    simp only [Function.comp_apply,l.symm_apply_apply,fo]
    have eq (d) : (z' * r) (l d) = l ((z * σ) d) := by
      rw [Equiv.Perm.mul_apply,rt,zt];rfl
    exact exists_congr fun i => by rw [pow _ _ eq,l.injective.eq_iff]
  · rw [←Fintype.card_congr a,←Fintype.card_congr b]
    exact chi
lemma connected (c : T3 V E t h) : Cn V E t h := by
  classical
  intro x y
  let A := univ.filter (fun z => Relation.ReflTransGen (Adj V E t h) x z)
  by_contra neg
  have m := c A ⟨x,mem_filter.mpr ⟨mem_univ _,.refl⟩⟩
    ⟨y,mem_sdiff.mpr ⟨mem_univ _,fun p => neg (mem_filter.mp p).2⟩⟩
  obtain ⟨d,hd⟩ := card_pos.mp (show 0 < (Cut V E t h A).card by omega)
  apply (mem_filter.mp hd).2
  simp only [A,mem_filter,mem_univ,true_and]
  exact ⟨fun h => h.tail ⟨d,.inl ⟨rfl,rfl⟩⟩,fun h => h.tail ⟨d,.inr ⟨rfl,rfl⟩⟩⟩
def uniEquiv (A : Type) [Fintype A] : A ≃ ↥(univ : Finset A) :=
  ⟨fun x => ⟨x,mem_univ x⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
lemma planarFull (c : T3 V E t h) (cu : Cb V E t h) (big : 2 ≤ Fintype.card V) :
    (¬ ∃ (S : Finset V) (H : Finset E) (hH : ∀ e ∈ H, t e ∈ S ∧ h e ∈ S),
      2 ≤ S.card ∧ S3 V E t h S H hH ∧
      Pl ↥S ↥H (fun e => ⟨t e.1, (hH e.1 e.2).1⟩) (fun e => ⟨h e.1, (hH e.1 e.2).2⟩)) ↔ ¬ Pl V E t h := by
  apply not_congr
  constructor
  · rintro ⟨S,H,hh,b,z,p⟩
    obtain ⟨rfl,rfl⟩ := terminal (connected c) cu S H hh b z
    exact plMap (uniEquiv V).symm (uniEquiv E).symm (fun _ => rfl) (fun _ => rfl) p
  · intro p
    let hh : ∀ e ∈ (univ : Finset E), t e ∈ (univ : Finset V) ∧ h e ∈ (univ : Finset V) :=
      fun _ _ => ⟨mem_univ _,mem_univ _⟩
    refine ⟨univ,univ,hh,by simpa,?_,plMap (uniEquiv V) (uniEquiv E) (fun _ => rfl) (fun _ => rfl) p⟩
    rintro S ⟨x,hx⟩ ⟨y,hy⟩
    let A := univ.filter fun v => uniEquiv V v ∈ S
    have lo := c A ⟨x.1,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
      ⟨y.1,mem_sdiff.mpr ⟨mem_univ _,fun z => (mem_sdiff.mp hy).2 (mem_filter.mp z).2⟩⟩
    apply lo.trans
    apply le_trans _ (card_image_le (f := Subtype.val))
    apply card_le_card
    intro e he
    exact mem_image.mpr ⟨⟨e,mem_univ _⟩,mem_filter.mpr ⟨mem_univ _,
      show ¬ (uniEquiv V (t e) ∈ S ↔ uniEquiv V (h e) ∈ S) by simpa [A,Cut] using he⟩,rfl⟩
lemma cutpoint (bad : ¬ T2 V E t h) :
    ∃ (A B : Finset V) (u : V), A ∪ B = univ ∧ A ∩ B = {u} ∧
      2 ≤ A.card ∧ 2 ≤ B.card ∧
      ∀ e, (t e ∈ A ∧ h e ∈ A) ∨ (t e ∈ B ∧ h e ∈ B) := by
  classical
  unfold T2 at bad
  push Not at bad
  obtain ⟨w,u,v,sep⟩ := bad
  let P : V → Prop := fun z => ∃ hz : z ≠ w, Relation.ReflTransGen
    (fun x y => Adj V E t h x.1 y.1) u ⟨z,hz⟩
  let A := univ.filter (fun z => z = w ∨ P z)
  let B := univ.filter (fun z => ¬ P z)
  have n : ¬ P w := fun ⟨z,_⟩ => z rfl
  have nu : P u.1 := ⟨u.2,.refl⟩
  have nv : ¬ P v.1 := fun ⟨_,p⟩ => sep p
  refine ⟨A,B,w,?_,?_,?_,?_,?_⟩
  · ext x; simp [A,B];tauto
  · ext x; simp [A,B];grind
  · exact one_lt_card.mpr ⟨u.val,by simp [A,nu],w,by simp [A],u.2⟩
  · exact one_lt_card.mpr ⟨v.val,by simp [B,nv],w,by simp [B,n],v.2⟩
  intro e
  have mv {x y : V} (m : P x) (ne : y ≠ w) (a : Adj V E t h x y) : P y := by
    obtain ⟨nx,p⟩ := m
    exact ⟨ne,p.tail a⟩
  have r := fun (m : P (t e)) (ne : h e ≠ w) => mv m ne ⟨e,.inl ⟨rfl,rfl⟩⟩
  have l := fun (m : P (h e)) (ne : t e ≠ w) => mv m ne ⟨e,.inr ⟨rfl,rfl⟩⟩
  simp only [A,B,mem_filter,mem_univ,true_and]
  by_cases a : P (t e)
  · exact .inl ⟨.inr a,or_iff_not_imp_left.mpr (r a)⟩
  by_cases b : P (h e)
  · exact .inl ⟨or_iff_not_imp_left.mpr (l b),.inr b⟩
  exact .inr ⟨a,b⟩

lemma newedge (n : ∀ e, t e ≠ h e) (c : T3 V E t h) (p : T2 V E t h)
    {v : V} (hv : 4 ≤ Deg V E t h v) :
    ∃ i j : E, i ≠ j ∧ (t i = v ∨ h i = v) ∧ (t j = v ∨ h j = v) ∧ ¬ Bad t h v i j := by
  let F := Cut V E t h {v}
  have b : 4 ≤ F.card := by unfold F;rw [cutSing n];exact hv
  obtain ⟨i,a,j,d,ij⟩ := one_lt_card.mp (show 1 < F.card by omega)
  have sub : ¬ F ⊆ {i,j} := fun z => by
    have := card_le_card z
    simp [ij] at this
    omega
  obtain ⟨k,m,r⟩ := not_subset.mp sub
  simp at r
  have adj (e) (h' : e ∈ F) : t e = v ∨ h e = v := by simp [F,Cut] at h';tauto
  rcases chooseSafe n c p hv ij (Ne.symm r.1) (Ne.symm r.2) (adj _ a) (adj _ d) (adj _ m) with l|l
  · exact ⟨i,j,ij,adj _ a,adj _ d,l⟩
  exact ⟨i,k,(Ne.symm r.1),adj _ a,adj _ m,l⟩
def Small (m : ℕ) := ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (t h : E → V), Fintype.card V ≤ m → 2 ≤ Fintype.card V → (∀ e, t e ≠ h e) →
  Cb V E t h → T3 V E t h → Z5 V E t h
lemma descend {m : ℕ} (hyp : Small m) (v : 2 ≤ Fintype.card V) (no : ∀ e, t e ≠ h e)
    (c : T3 V E t h) (le : Fintype.card V + Ph V E t h ≤ m)
    (n : ℕ) (nn : Ph V E t h ≤ n) : Z5 V E t h := by
  induction n using Nat.strong_induction_on generalizing V E with
  | ind n ih =>
    by_cases cubic : Cb V E t h
    · exact hyp V E t h (by omega) v no cubic c
    by_cases p : T2 V E t h
    · unfold Cb at cubic
      push Not at cubic
      obtain ⟨x,hx⟩ := cubic
      have d := minDeg v c x
      obtain ⟨i,j,ij,a,b,s⟩ := newedge no c p (show 4 ≤ Deg V E t h x by omega)
      obtain ⟨ne,conn,drop,pull⟩ := moveDrop no c ij a b s
      apply pull
      refine ih _ ?_ (by rw [Fintype.card_option];omega) ne conn ?_ le_rfl
      · omega
      · rw [Fintype.card_option];omega
    obtain ⟨A,B,u,ab,au,sa,sb,s⟩ := cutpoint p
    have ca := sideT au s c
    have cb := sideT ((inter_comm _ _).trans au) (fun e => (s e).symm) c
    obtain ⟨l,r,g⟩ := sideMeasures au ab sa sb no s c
    apply sideZ au ab s
    · refine ih _ ?_ (by rw [Fintype.card_coe];exact sa) ?_ ca ?_ le_rfl
      · omega
      · intro e z
        exact no e.1 (congrArg Subtype.val z)
      · rw [Fintype.card_coe];omega
    · refine ih _ ?_ (by rw [Fintype.card_coe];exact sb) ?_ cb ?_ le_rfl
      · omega
      · intro e z
        exact no e.1 (congrArg Subtype.val z)
      · rw [Fintype.card_coe];omega
lemma lower (big : 2 ≤ Fintype.card V) (no : ∀ e, t e ≠ h e) (p : Z5 V E t h) :
    Fintype.card V ≤ Fintype.card E := by
  have two (v : V) : 2 ≤ Deg V E t h v := by
    let C := Cut V E t h {v}
    have total (f : E → K) : BI V E t h f v =
        ∑ e ∈ C, ((if t e = v then f e else 0) - (if h e = v then f e else 0)) := by
      apply (sum_subset (subset_univ C) _).symm
      intro e _ m
      simp [C,Cut] at m
      have := no e
      split_ifs <;> grind
    rw [←cutSing no]
    by_contra! low
    have pos : C.Nonempty := by
      by_contra! h0
      haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp big
      obtain ⟨y,ny⟩ := exists_ne v
      obtain ⟨g,_,e⟩ := p (fun u => (if v = u then 1 else 0) - (if y = u then 1 else 0))
        (by simp [sum_sub_distrib])
      have w := e v
      rw [total,h0] at w
      simp [ny] at w
      exact (show (0 : K) ≠ 1 by decide) w
    have ce : C.card = 1 := by
      change C.card < 2 at low
      have := card_pos.mpr pos
      omega
    obtain ⟨e,he⟩ := card_eq_one.mp ce
    obtain ⟨f,hf,hz⟩ := p (fun _ => 0) (by simp)
    have a := hz v
    rw [total,he,sum_singleton] at a
    have mem : e ∈ Cut V E t h {v} := by change e ∈ C;rw [he];simp
    simp [Cut] at mem
    have := hf e
    split_ifs at a <;> grind
  have dg (p : E → V) : (∑ v, (univ.filter (fun e => p e = v)).card) = Fintype.card E := by
    simpa using sum_fiberwise (univ : Finset E) p (fun _ => (1:ℕ))
  have := sum_le_sum (s := univ) (fun v _ => two v)
  simp only [Deg,sum_add_distrib,dg,sum_const,card_univ,smul_eq_mul] at this
  omega
lemma bounded {m : ℕ} (hyp : Small m) (c : T3 V E t h)
    (le : Fintype.card V + Ph V E t h ≤ m) : Z5 V E t h := by
  by_cases v : 2 ≤ Fintype.card V
  · apply ((FlowZ.dropLoops V E t h).1).mpr
    have cc : T3 V {e : E // t e ≠ h e} (fun e => t e.1) (fun e => h e.1) :=
      BridgeZ.passCuts t h id Function.surjective_id (fun e => t e ≠ h e) (fun _ x => x) c
    refine descend hyp v (fun e => e.2) cc ?_ _ le_rfl
    have u := phEq v cc
    have w := phEq v c
    have z := Fintype.card_subtype_le (fun e => t e ≠ h e)
    omega
  exact BridgeZ.tiny t h v
lemma smaller {m : ℕ} (hyp : Small m) (big : 2 ≤ Fintype.card V) (no : ∀ e, t e ≠ h e)
    (c : T3 V E t h) (cu : Cb V E t h) (le : Fintype.card V ≤ m+1)
    (S : Finset V) (H : Finset E) (hh : ∀ e ∈ H, t e ∈ S ∧ h e ∈ S) (s2 : 2 ≤ S.card)
    (z : Z5 ↥S ↥H (fun e => ⟨t e.1,(hh _ e.2).1⟩) (fun e => ⟨h e.1,(hh _ e.2).2⟩)) :
    Z5 V E t h := by
  have hs : S.Nonempty := card_pos.mp (by omega)
  apply ((FlowZ.contract V E t h S H hs hh z).1).mpr
  let Q := Option {v : V // v ∉ S}
  let q : V → Q := fun v => if hv : v ∈ S then none else some ⟨v,hv⟩
  let F := {e : E // ¬ (t e ∈ S ∧ h e ∈ S)}
  let l : F → Q := fun e => q (t e.1)
  let r : F → Q := fun e => q (h e.1)
  have qs : Function.Surjective q := by
    rintro (_ | x)
    · obtain ⟨x,hx⟩ := hs
      exact ⟨x,dite_eq_left hx⟩
    · exact ⟨x.1,dite_eq_right x.2⟩
  have eq : T3 Q F l r := BridgeZ.passCuts t h q qs (fun e => ¬ (t e ∈ S ∧ h e ∈ S)) (by
    rintro e he ⟨hl,hr⟩
    apply he
    simp [q,hl,hr]) c
  by_cases qb : 2 ≤ Fintype.card Q
  · apply bounded hyp eq
    have w := lower (by simpa) (fun e h => no e.1 (congrArg Subtype.val h)) z
    simp only [Fintype.card_coe] at w
    have hq : Fintype.card Q = Fintype.card V - S.card + 1 := by
      unfold Q
      rw [Fintype.card_option,
        Fintype.card_subtype_compl (fun v => v ∈ S),Fintype.card_coe]
    have hf : Fintype.card F + H.card ≤ Fintype.card E := by
      have sub : H ⊆ univ.filter (fun e => t e ∈ S ∧ h e ∈ S) :=
        fun e he => mem_filter.mpr ⟨mem_univ _,hh e he⟩
      have cl := card_le_card sub
      unfold F
      rw [Fintype.card_subtype_compl (fun e => t e ∈ S ∧ h e ∈ S),
        Fintype.card_subtype]
      have := card_le_univ (univ.filter (fun e => t e ∈ S ∧ h e ∈ S))
      omega
    have old := phEq big c
    have zero : Ph V E t h = 0 := by simp [Ph,show ∀ x, Deg V E t h x = 3 from cu]
    have nw := phEq qb eq
    omega
  exact BridgeZ.tiny l r qb

end Split23
open Split23 Finset
set_option maxHeartbeats 2400000 in


theorem flowSplitterLocal23 : (by
  classical
  let K : Type := ZMod 5
  let BI (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (f : E → K) (x : V) : K :=
    ∑ e : E, ((if t e = x then f e else (0 : K)) - (if h e = x then f e else (0 : K)))
  let Z5 (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (t h : E → V) : Prop :=
    ∀ β : V → K, (∑ v : V, β v) = (0 : K) →
      ∃ f : E → K, (∀ e : E, f e ≠ (0 : K)) ∧ ∀ v : V, BI V E t h f v = β v
  let Cut (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (S : Finset V) : Finset E :=
    Finset.univ.filter (fun e : E => ¬ (t e ∈ S ↔ h e ∈ S))
  let T3 (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (t h : E → V) : Prop :=
    ∀ S : Finset V, S.Nonempty → (Finset.univ \ S).Nonempty → 3 ≤ (Cut V E t h S).card
  let Deg (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (v : V) : ℕ :=
    (Finset.univ.filter (fun e : E => t e = v)).card +
    (Finset.univ.filter (fun e : E => h e = v)).card
  let Cb (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) : Prop := ∀ v : V, Deg V E t h v = 3
  let Ph (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (t h : E → V) : ℕ :=
    ∑ v : V, (Deg V E t h v - 3)
  let Adj (V E : Type) (t h : E → V) (x y : V) : Prop :=
    ∃ e : E, (t e = x ∧ h e = y) ∨ (h e = x ∧ t e = y)
  let Cn (V E : Type) (t h : E → V) : Prop := ∀ u v : V, Relation.ReflTransGen (Adj V E t h) u v
  let T2 (V E : Type) [DecidableEq V] (t h : E → V) : Prop :=
    ∀ w : V, ∀ u v : {x : V // x ≠ w}, Relation.ReflTransGen (fun x y => Adj V E t h x.1 y.1) u v
  let C2 (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (g : E → ZMod 2) : Prop :=
    ∀ v : V, (∑ e : E, ((if t e = v then g e else (0 : ZMod 2)) +
      (if h e = v then g e else (0 : ZMod 2)))) = (0 : ZMod 2)
  let Gg (V E : Type) [Fintype E] [DecidableEq V] (r : ℕ) (t h : E → V) : Prop :=
    ∀ g : E → ZMod 2, C2 V E t h g → (∃ e : E, g e ≠ (0 : ZMod 2)) →
      r ≤ (Finset.univ.filter (fun e : E => g e ≠ (0 : ZMod 2))).card
  let CD (V E : Type) (t h : E → V) : Prop :=
    ∃ (u v : V) (k : ℕ) (a : Fin k → ℕ)
      (pe : ∀ i : Fin k, Fin (a i) → E) (pv : ∀ i : Fin k, Fin (a i + 1) → V),
      u ≠ v ∧ 2 ≤ k ∧ (∀ i, 1 ≤ a i ∧ a i ≤ 4) ∧ 4 ≤ (∑ i : Fin k, (4 - a i)) ∧
      (∀ i, pv i 0 = u ∧ pv i (Fin.last (a i)) = v) ∧
      (∀ (i : Fin k) (r : Fin (a i)),
        (t (pe i r) = pv i r.castSucc ∧ h (pe i r) = pv i r.succ) ∨
        (h (pe i r) = pv i r.castSucc ∧ t (pe i r) = pv i r.succ)) ∧
      Function.Injective (fun p : Σ i : Fin k, Fin (a i) => pe p.1 p.2) ∧
      (∀ (i : Fin k) (r : Fin (a i + 1)), 0 < r.val → r.val < a i → pv i r ≠ u ∧ pv i r ≠ v) ∧
      (∀ (i₁ i₂ : Fin k) (r₁ : Fin (a i₁ + 1)) (r₂ : Fin (a i₂ + 1)),
        0 < r₁.val → r₁.val < a i₁ → 0 < r₂.val → r₂.val < a i₂ →
        pv i₁ r₁ = pv i₂ r₂ → i₁ = i₂ ∧ r₁.val = r₂.val) ∧
      (∀ w : V, ∃ (i : Fin k) (r : Fin (a i + 1)), pv i r = w)
  let Pl (V E : Type) [Fintype V] [Fintype E] (t h : E → V) : Prop :=
    let ep : E × Bool → V := fun d => if d.2 then h d.1 else t d.1
    let α : Equiv.Perm (E × Bool) := Equiv.prodCongr (Equiv.refl E) (Equiv.swap false true)
    ∃ (σ : Equiv.Perm (E × Bool)) (nf : ℕ) (face : E × Bool → Fin nf),
      (∀ d, ep (σ d) = ep d) ∧ (∀ v, ∃ d, ep d = v) ∧
      (∀ d₁ d₂, ep d₁ = ep d₂ → ∃ k : ℕ, (σ ^ k) d₁ = d₂) ∧
      (∀ d₁ d₂, Relation.ReflTransGen (fun x y => σ x = y ∨ α x = y) d₁ d₂) ∧
      Function.Surjective face ∧
      (∀ d₁ d₂, (face d₁ = face d₂ ↔ ∃ k : ℕ, ((α * σ) ^ k) d₁ = d₂)) ∧
      (Fintype.card V : ℤ) - (Fintype.card E : ℤ) + (nf : ℤ) = 2
  let S3 (V E : Type) [DecidableEq V] (t h : E → V) (S : Finset V) (H : Finset E)
      (hH : ∀ e ∈ H, t e ∈ S ∧ h e ∈ S) : Prop :=
    T3 {v : V // v ∈ S} {e : E // e ∈ H}
      (fun e => ⟨t e.1, (hH e.1 e.2).1⟩) (fun e => ⟨h e.1, (hH e.1 e.2).2⟩)
  let All3 : Prop :=
    ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
      T3 V E t h → Z5 V E t h
  exact
    (∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
      (∀ S : Finset V, S.Nonempty → Z5 V E t h →
        let q : V → Option {v : V // v ∉ S} := fun v => if hv : v ∈ S then none else some ⟨v, hv⟩
        Z5 (Option {v : V // v ∉ S}) {e : E // ¬ (t e ∈ S ∧ h e ∈ S)}
          (fun e => q (t e.1)) (fun e => q (h e.1))) ∧
      (∀ (V₁ V₂ : Finset V) (u : V),
        (∀ e, t e ≠ h e) → T3 V E t h →
        V₁ ∪ V₂ = Finset.univ → V₁ ∩ V₂ = {u} → 2 ≤ V₁.card → 2 ≤ V₂.card →
        (∀ e, (t e ∈ V₁ ∧ h e ∈ V₁) ∨ (t e ∈ V₂ ∧ h e ∈ V₂)) →
        let W₁ := {v : V // v ∈ V₁}
        let W₂ := {v : V // v ∈ V₂}
        let E₁ := {e : E // t e ∈ V₁ ∧ h e ∈ V₁}
        let E₂ := {e : E // t e ∈ V₂ ∧ h e ∈ V₂}
        let t₁ : E₁ → W₁ := fun e => ⟨t e.1, e.2.1⟩
        let h₁ : E₁ → W₁ := fun e => ⟨h e.1, e.2.2⟩
        let t₂ : E₂ → W₂ := fun e => ⟨t e.1, e.2.1⟩
        let h₂ : E₂ → W₂ := fun e => ⟨h e.1, e.2.2⟩
        let p₁ := Ph W₁ E₁ t₁ h₁
        let p₂ := Ph W₂ E₂ t₂ h₂
        let P := Ph V E t h
        T3 W₁ E₁ t₁ h₁ ∧ T3 W₂ E₂ t₂ h₂ ∧ p₁ + p₂ + 3 = P ∧
        V₁.card + p₁ + 4 ≤ Fintype.card V + P ∧ V₂.card + p₂ + 4 ≤ Fintype.card V + P ∧
        (Z5 W₁ E₁ t₁ h₁ → Z5 W₂ E₂ t₂ h₂ → Z5 V E t h)) ∧
      (∀ (v : V) (e₁ e₂ e₃ : E),
        (∀ e, t e ≠ h e) → T2 V E t h → T3 V E t h → 4 ≤ Deg V E t h v →
        e₁ ≠ e₂ → e₁ ≠ e₃ → e₂ ≠ e₃ →
        (t e₁ = v ∨ h e₁ = v) → (t e₂ = v ∨ h e₂ = v) → (t e₃ = v ∨ h e₃ = v) →
        ∃ b : E, (b = e₂ ∨ b = e₃) ∧
          let OV := Option V
          let OE := Option E
          let t' : OE → OV := fun x => Option.elim x none (fun e => if (e = e₁ ∨ e = b) ∧ t e = v then none else some (t e))
          let h' : OE → OV := fun x => Option.elim x (some v) (fun e => if (e = e₁ ∨ e = b) ∧ h e = v then none else some (h e))
          (∀ e, t' e ≠ h' e) ∧ T3 OV OE t' h' ∧
          Ph OV OE t' h' + 1 = Ph V E t h ∧ (Z5 OV OE t' h' → Z5 V E t h)) ∧
      (Cn V E t h → Cb V E t h →
        ∀ (S : Finset V) (H : Finset E) (hH : ∀ e ∈ H, t e ∈ S ∧ h e ∈ S),
          2 ≤ S.card → S3 V E t h S H hH → S = Finset.univ ∧ H = Finset.univ) ∧
      (2 ≤ Fintype.card V → Cb V E t h → T3 V E t h →
        ((¬ ∃ (S : Finset V) (H : Finset E) (hH : ∀ e ∈ H, t e ∈ S ∧ h e ∈ S),
          2 ≤ S.card ∧ S3 V E t h S H hH ∧
          Pl {v : V // v ∈ S} {e : E // e ∈ H}
            (fun e => ⟨t e.1, (hH e.1 e.2).1⟩) (fun e => ⟨h e.1, (hH e.1 e.2).2⟩)) ↔ ¬ Pl V E t h))) ∧
    ((∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
      Cb V E t h → T3 V E t h → Z5 V E t h) ↔ All3) ∧
    ((∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
      2 ≤ Fintype.card V → (∀ e, t e ≠ h e) →
      (∀ e₁ e₂, (t e₁ = t e₂ ∧ h e₁ = h e₂) ∨ (t e₁ = h e₂ ∧ h e₁ = t e₂) → e₁ = e₂) →
      Cb V E t h → T3 V E t h → Gg V E 5 t h →
      (¬ ∃ (S : Finset V) (H : Finset E) (hH : ∀ e ∈ H, t e ∈ S ∧ h e ∈ S),
        CD {v : V // v ∈ S} {e : E // e ∈ H}
          (fun e => ⟨t e.1, (hH e.1 e.2).1⟩) (fun e => ⟨h e.1, (hH e.1 e.2).2⟩)) →
      ¬ Pl V E t h → Z5 V E t h) → All3)) := by
  have plane := Conjectures.FiveFlow.PlanarThreeEcZ5Connectivity
  classical
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · intro V E _ _ _ _ t h
    refine ⟨fun S hs z => contract z S hs,?_,?_,?_,?_⟩
    · intro A B u no c ab au a b sep
      obtain ⟨l,r,z⟩ := sideMeasures au ab a b no sep c
      exact ⟨sideT au sep c,sideT ((inter_comm _ _).trans au) (fun e => (sep e).symm) c,
        l,r,z,sideZ au ab sep⟩
    · intro v i j k no p c d ij ik jk hi hj hk
      rcases chooseSafe no c p d ij ik jk hi hj hk with a|a
      · exact ⟨j,.inl rfl,moveDrop no c ij hi hj a⟩
      · exact ⟨k,.inr rfl,moveDrop no c ik hi hk a⟩
    · exact fun cn cu => terminal cn cu
    · exact fun b cu c => planarFull c cu b
  · intro hyp V E _ _ _ _ t h c
    exact bounded (m := Fintype.card V + Ph V E t h)
      (fun X Y _ _ _ _ l r _ _ _ cu e => hyp X Y l r cu e) c le_rfl
  · exact fun hyp V E _ _ _ _ t h _ c => hyp V E t h c
  · intro core
    have small (m : ℕ) : Small m := by
      induction m with
      | zero =>
        intro V E _ _ _ _ t h hv b
        omega
      | succ m ih =>
        intro V E _ _ _ _ t h le big no cu c
        by_contra bad
        have step := smaller ih big no c cu le
        have gi : Gg V E 5 t h := by
          by_contra neg
          obtain ⟨S,H,hH,s2,b,k⟩ := BridgeZ.extract t h no neg
          exact bad (step S H hH s2 (BridgeZ.smallConn _ _ k (by rw [Fintype.card_coe];exact b)))
        apply bad
        refine core V E t h big no (BridgeZ.simple t h gi) cu c gi ?_ ?_
        · rintro ⟨S,H,hH,th⟩
          have s2 : 2 ≤ S.card := by
            obtain ⟨u,v,_,_,_,_,uv,_⟩ := th
            exact one_lt_card.mpr ⟨u.1,u.2,v.1,v.2,fun w => uv (Subtype.ext w)⟩
          exact bad (step S H hH s2 (FlowZ.thetaConn _ _ _ _ th))
        · exact fun em => bad (plane _ _ _ _ c em).1
    intro V E _ _ _ _ t h c
    exact bounded (small (Fintype.card V + Ph V E t h)) c le_rfl

-- Adapted from goldbach-proofs, Z5ConnectivityParentBridge.lean (Apache-2.0).
-- Generalized fiberLift to arbitrary prescribed divergence.
namespace Lift23
open Finset
abbrev K : Type := ZMod 5
def ZI (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (f : E → ℤ) (x : V) : ℤ :=
    ∑ e : E, ((if t e = x then f e else (0 : ℤ)) - (if h e = x then f e else (0 : ℤ)))
def IntGood (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (f : E → ℤ) : Prop :=
    (∀ e : E, (1 : ℤ) ≤ |f e| ∧ |f e| ≤ (4 : ℤ)) ∧ ∀ v : V, ZI V E t h f v = (0 : ℤ)
def BI (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (f : E → K) (x : V) : K :=
    ∑ e : E, ((if t e = x then f e else (0 : K)) - (if h e = x then f e else (0 : K)))
def Z5Conn (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (t h : E → V) : Prop :=
    ∀ β : V → K, (∑ v : V, β v) = (0 : K) →
      ∃ f : E → K, (∀ e : E, f e ≠ (0 : K)) ∧ ∀ v : V, BI V E t h f v = β v
theorem fiberLift {V E Q : Type} [Fintype V] [Fintype E] [Fintype Q]
    [DecidableEq V] [DecidableEq E] [DecidableEq Q] (t h : E → V) (q : V → Q)
    (hf : ∀ x : Q, let Sx := Finset.univ.filter (fun v : V => q v = x)
      Sx.card = 1 ∨ ∃ (H : Finset E) (hH : ∀ e ∈ H, t e ∈ Sx ∧ h e ∈ Sx),
        Z5Conn {v : V // v ∈ Sx} {e : E // e ∈ H}
          (fun e => ⟨t e.1, (hH e.1 e.2).1⟩) (fun e => ⟨h e.1, (hH e.1 e.2).2⟩))
    (β : V → K)
    (g : {e : E // q (t e) ≠ q (h e)} → K) (hg : ∀ e, g e ≠ 0)
    (hz : ∀ x, BI Q {e : E // q (t e) ≠ q (h e)}
      (fun e => q (t e.1)) (fun e => q (h e.1)) g x = ∑ v ∈ univ.filter (fun v : V => q v = x), β v) :
    ∃ f : E → K, (∀ e, f e ≠ 0) ∧ ∀ x, BI V E t h f x = β x := by
  let S := fun x => univ.filter (fun v : V => q v = x)
  let link := fun (f : E → K) => ∀ e : {e : E // q (t e) ≠ q (h e)}, f e.1 = g e
  let b : E → K := fun e => if he : q (t e) ≠ q (h e) then g ⟨e, he⟩ else 1
  have hb : link b := fun e => dite_eq_left e.2
  have hnb (e : E) : b e ≠ 0 := by
    unfold b
    split
    · apply hg
    · decide
  have hsum (f : E → K) (hl : link f) (x : Q) : (∑ v ∈ S x, BI V E t h f v) = ∑ v ∈ S x, β v := by
    unfold BI
    rw [sum_comm]
    simp only [sum_sub_distrib, sum_ite_eq, S, mem_filter, mem_univ, true_and]
    have hh := hz x
    unfold BI at hh
    rw [sum_sub_distrib] at hh
    rw [← sum_sub_distrib, ← Fintype.sum_subtype_add_sum_subtype (fun e => q (t e) ≠ q (h e))]
    rw [sum_eq_zero (s := (univ : Finset {e : E // ¬ q (t e) ≠ q (h e)})) (by
      intro e _
      rw [not_not.mp e.2, sub_self]), add_zero]
    unfold link at hl
    simp only [hl, sum_sub_distrib]
    exact hh
  have localFlow (x : Q) : ∃ w : E → K, (∀ e, w e ≠ 0) ∧ link w ∧
      ∀ v ∈ S x, BI V E t h w v = β v := by
    have hfx := hf x
    change (S x).card = 1 ∨ ∃ (H : Finset E) (hH : ∀ e ∈ H, t e ∈ S x ∧ h e ∈ S x),
        Z5Conn {v : V // v ∈ S x} {e : E // e ∈ H}
          (fun e => ⟨t e.1, (hH e.1 e.2).1⟩) (fun e => ⟨h e.1, (hH e.1 e.2).2⟩) at hfx
    rcases hfx with hs | ⟨H, hH, hc⟩
    · refine ⟨b, hnb, hb, ?_⟩
      obtain ⟨v, hv⟩ := card_eq_one.mp hs
      have hz' := hsum b hb x
      rw [hv, sum_singleton] at hz'
      rw [hv]
      simpa using hz'
    have hnot (e : {e : E // q (t e) ≠ q (h e)}) : e.1 ∉ H := by
      intro he
      obtain ⟨ht, hh⟩ := hH _ he
      exact e.2 (((mem_filter.mp ht).2).trans (mem_filter.mp hh).2.symm)
    let c : E → K := fun e => if e ∈ H then 0 else b e
    have hc' : link c := by
      intro e
      simp [c, hnot e, hb e]
    have hsum' : (∑ v : {v : V // v ∈ S x}, (β v.1 - BI V E t h c v.1)) = 0 := by
      rw [sum_sub_distrib, ← sum_subtype (S x) (fun _ => Iff.rfl) β, ← sum_subtype (S x) (fun _ => Iff.rfl) (BI V E t h c), hsum c hc', sub_self]
    obtain ⟨r, hr, hbr⟩ := hc _ hsum'
    let w : E → K := fun e => if he : e ∈ H then r ⟨e,he⟩ else b e
    refine ⟨w, ?_, ?_, ?_⟩
    · intro e
      unfold w
      split
      · apply hr
      · apply hnb
    · intro e
      simp [w, hnot e, hb e]
    intro v hv
    have hd : BI V E t h w v - BI V E t h c v = β v - BI V E t h c v := by
      have ha := hbr ⟨v,hv⟩
      rw [← ha]
      unfold BI
      rw [← sum_sub_distrib, ← Fintype.sum_subtype_add_sum_subtype (fun e => e ∈ H)]
      rw [sum_eq_zero (s := (univ : Finset {e : E // e ∉ H})) (by
        intro e _
        simp [w,c,e.2]), add_zero]
      rw [Subsingleton.elim (Subtype.fintype (fun e => e ∈ H)) (Finset.Subtype.fintype H)]
      apply sum_congr rfl
      intro e _
      simp [w,c,e.2,Subtype.ext_iff]
    exact sub_left_inj.mp hd
  choose w hn hl hw using localFlow
  refine ⟨fun e => w (q (t e)) e, fun e => hn _ _, ?_⟩
  intro v
  have hv : v ∈ S (q v) := mem_filter.mpr ⟨mem_univ _, rfl⟩
  rw [← hw _ _ hv]
  unfold BI
  apply sum_congr rfl
  intro e _
  have he : w (q (t e)) e = w (q (h e)) e := by
    by_cases hq : q (t e) = q (h e)
    · rw [hq]
    exact (hl _ ⟨e,hq⟩).trans (hl _ ⟨e,hq⟩).symm
  congr 1
  · by_cases ht : t e = v <;> simp [ht]
  · by_cases hh : h e = v
    · simp [he, hh]
    · simp [hh]

end Lift23

set_option maxHeartbeats 2000000 in
theorem Conjectures.FiveFlow.CubicZ5ParentAndWave4Bridge : (by
  classical
  let ZI (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (f : E → ℤ) (x : V) : ℤ :=
    ∑ e : E, ((if t e = x then f e else (0 : ℤ)) - (if h e = x then f e else (0 : ℤ)))
  let IntGood (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (f : E → ℤ) : Prop :=
    (∀ e : E, (1 : ℤ) ≤ |f e| ∧ |f e| ≤ (4 : ℤ)) ∧ ∀ v : V, ZI V E t h f v = (0 : ℤ)
  let BIA (A : Type) [AddCommGroup A] (V E : Type) [Fintype E] [DecidableEq V]
      (t h : E → V) (f : E → A) (x : V) : A :=
    ∑ e : E, ((if t e = x then f e else (0 : A)) - (if h e = x then f e else (0 : A)))
  let GConn (A : Type) [AddCommGroup A] (V E : Type) [Fintype V] [Fintype E] [DecidableEq V]
      (t h : E → V) : Prop :=
    ∀ β : V → A, (∑ v : V, β v) = (0 : A) →
      ∃ f : E → A, (∀ e : E, f e ≠ (0 : A)) ∧ ∀ v : V, BIA A V E t h f v = β v
  let Z5Conn (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (t h : E → V) : Prop :=
    GConn (ZMod 5) V E t h
  let Cut (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (S : Finset V) : Finset E :=
    (Finset.univ : Finset E).filter (fun e : E => ¬ (t e ∈ S ↔ h e ∈ S))
  let KEC (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (r : ℕ) (t h : E → V) : Prop :=
    ∀ S : Finset V, S.Nonempty → (Finset.univ \ S).Nonempty → r ≤ (Cut V E t h S).card
  let Deg (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (v : V) : ℕ :=
    ((Finset.univ : Finset E).filter (fun e : E => t e = v)).card +
    ((Finset.univ : Finset E).filter (fun e : E => h e = v)).card
  let Cubic (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) : Prop :=
    ∀ v : V, Deg V E t h v = 3
  let IsSpanningTree (V E : Type) [Fintype V] (t h : E → V) (T : Finset E) : Prop :=
    T.card + 1 = Fintype.card V ∧
    ∀ u v : V, Relation.ReflTransGen
      (fun x y => ∃ e ∈ T, (t e = x ∧ h e = y) ∨ (h e = x ∧ t e = y)) u v
  let Circ2 (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (g : E → ZMod 2) : Prop :=
    ∀ v : V, (∑ e : E, ((if t e = v then g e else (0 : ZMod 2)) +
      (if h e = v then g e else (0 : ZMod 2)))) = (0 : ZMod 2)
  let GirthGe (V E : Type) [Fintype E] [DecidableEq V] (r : ℕ) (t h : E → V) : Prop :=
    ∀ g : E → ZMod 2, Circ2 V E t h g → (∃ e : E, g e ≠ (0 : ZMod 2)) →
      r ≤ ((Finset.univ : Finset E).filter (fun e : E => g e ≠ (0 : ZMod 2))).card
  let IsCDTheta (V E : Type) (t h : E → V) : Prop :=
    ∃ (u v : V) (k : ℕ) (a : Fin k → ℕ)
      (pe : ∀ i : Fin k, Fin (a i) → E)
      (pv : ∀ i : Fin k, Fin (a i + 1) → V),
      u ≠ v ∧ 2 ≤ k ∧ (∀ i, 1 ≤ a i ∧ a i ≤ 4) ∧ 4 ≤ (∑ i : Fin k, (4 - a i)) ∧
      (∀ i, pv i 0 = u ∧ pv i (Fin.last (a i)) = v) ∧
      (∀ (i : Fin k) (r : Fin (a i)),
        (t (pe i r) = pv i r.castSucc ∧ h (pe i r) = pv i r.succ) ∨
        (h (pe i r) = pv i r.castSucc ∧ t (pe i r) = pv i r.succ)) ∧
      Function.Injective (fun p : Σ i : Fin k, Fin (a i) => pe p.1 p.2) ∧
      (∀ (i : Fin k) (r : Fin (a i + 1)), 0 < r.val → r.val < a i → pv i r ≠ u ∧ pv i r ≠ v) ∧
      (∀ (i₁ i₂ : Fin k) (r₁ : Fin (a i₁ + 1)) (r₂ : Fin (a i₂ + 1)),
        0 < r₁.val → r₁.val < a i₁ → 0 < r₂.val → r₂.val < a i₂ →
        pv i₁ r₁ = pv i₂ r₂ → i₁ = i₂ ∧ r₁.val = r₂.val) ∧
      (∀ w : V, ∃ (i : Fin k) (r : Fin (a i + 1)), pv i r = w)
  let PlMap (V E : Type) [Fintype V] [Fintype E] (t h : E → V) : Prop :=
    let ep : E × Bool → V := fun d => if d.2 then h d.1 else t d.1
    let α : Equiv.Perm (E × Bool) := Equiv.prodCongr (Equiv.refl E) (Equiv.swap false true)
    ∃ (σ : Equiv.Perm (E × Bool)) (nf : ℕ) (face : E × Bool → Fin nf),
      (∀ d : E × Bool, ep (σ d) = ep d) ∧
      (∀ v : V, ∃ d : E × Bool, ep d = v) ∧
      (∀ d₁ d₂ : E × Bool, ep d₁ = ep d₂ → ∃ k : ℕ, (σ ^ k) d₁ = d₂) ∧
      (∀ d₁ d₂ : E × Bool, Relation.ReflTransGen (fun x y => σ x = y ∨ α x = y) d₁ d₂) ∧
      Function.Surjective face ∧
      (∀ d₁ d₂ : E × Bool, (face d₁ = face d₂ ↔ ∃ k : ℕ, ((α * σ) ^ k) d₁ = d₂)) ∧
      (Fintype.card V : ℤ) - (Fintype.card E : ℤ) + (nf : ℤ) = 2
  let TwoTrees (V E : Type) [Fintype V] (t h : E → V) : Prop :=
    ∃ T₁ T₂ : Finset E, Disjoint T₁ T₂ ∧ IsSpanningTree V E t h T₁ ∧ IsSpanningTree V E t h T₂
  let HasCDTheta (V E : Type) (t h : E → V) : Prop :=
    ∃ (S : Finset V) (H : Finset E) (hH : ∀ e ∈ H, t e ∈ S ∧ h e ∈ S),
      IsCDTheta {v : V // v ∈ S} {e : E // e ∈ H}
        (fun e => ⟨t e.1, (hH e.1 e.2).1⟩) (fun e => ⟨h e.1, (hH e.1 e.2).2⟩)
  let Arc (V E : Type) (t h : E → V) (p q : E → Prop) (x y : V) : Prop :=
    ∃ e : E, (p e ∧ t e = x ∧ h e = y) ∨ (q e ∧ h e = x ∧ t e = y)
  let Alt (V E : Type) (t h : E → V) : Prop :=
    ∀ d : E, Relation.ReflTransGen (Arc V E t h (fun e => e ≠ d) (fun e => e ≠ d)) (h d) (t d)
  exact
    ((∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
        2 ≤ Fintype.card V →
        (∀ e : E, t e ≠ h e) →
        (∀ e₁ e₂ : E, (t e₁ = t e₂ ∧ h e₁ = h e₂) ∨ (t e₁ = h e₂ ∧ h e₁ = t e₂) → e₁ = e₂) →
        Cubic V E t h → KEC V E 3 t h → GirthGe V E 5 t h →
        ¬ HasCDTheta V E t h → ¬ PlMap V E t h → Z5Conn V E t h) →
      (∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
        2 ≤ Fintype.card V →
        (∀ e : E, t e ≠ h e) →
        (∀ e₁ e₂ : E, (t e₁ = t e₂ ∧ h e₁ = h e₂) ∨ (t e₁ = h e₂ ∧ h e₁ = t e₂) → e₁ = e₂) →
        KEC V E 3 t h → GirthGe V E 5 t h → ¬ HasCDTheta V E t h →
        (¬ ∃ (S : Finset V) (H : Finset E) (hH : ∀ e ∈ H, t e ∈ S ∧ h e ∈ S),
          2 ≤ S.card ∧
          KEC {v : V // v ∈ S} {e : E // e ∈ H} 3
            (fun e => ⟨t e.1, (hH e.1 e.2).1⟩) (fun e => ⟨h e.1, (hH e.1 e.2).2⟩) ∧
          PlMap {v : V // v ∈ S} {e : E // e ∈ H}
            (fun e => ⟨t e.1, (hH e.1 e.2).1⟩) (fun e => ⟨h e.1, (hH e.1 e.2).2⟩)) →
        Z5Conn V E t h) ∧
      (∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
        Alt V E t h → ∃ r : E → ℤ, IntGood V E t h r)) ∧
    (∀ (V E Q : Type) [Fintype V] [Fintype E] [Fintype Q] [DecidableEq V] [DecidableEq E]
      [DecidableEq Q] (t h : E → V) (q : V → Q),
      Function.Surjective q →
      (∀ x : Q,
        let Sx : Finset V := Finset.univ.filter (fun v : V => q v = x)
        Sx.card = 1 ∨
        ∃ (H : Finset E) (hH : ∀ e ∈ H, t e ∈ Sx ∧ h e ∈ Sx),
          let tS : {e : E // e ∈ H} → {v : V // v ∈ Sx} := fun e => ⟨t e.1, (hH e.1 e.2).1⟩
          let hS : {e : E // e ∈ H} → {v : V // v ∈ Sx} := fun e => ⟨h e.1, (hH e.1 e.2).2⟩
          IsCDTheta {v : V // v ∈ Sx} {e : E // e ∈ H} tS hS ∨
          (KEC {v : V // v ∈ Sx} {e : E // e ∈ H} 3 tS hS ∧
           PlMap {v : V // v ∈ Sx} {e : E // e ∈ H} tS hS) ∨
          TwoTrees {v : V // v ∈ Sx} {e : E // e ∈ H} tS hS ∨
          GConn (ZMod 3) {v : V // v ∈ Sx} {e : E // e ∈ H} tS hS) →
      (KEC Q {e : E // q (t e) ≠ q (h e)} 4 (fun e => q (t e.1)) (fun e => q (h e.1)) ∨
        TwoTrees Q {e : E // q (t e) ≠ q (h e)} (fun e => q (t e.1)) (fun e => q (h e.1))) →
      Z5Conn V E t h ∧ ∃ r : E → ℤ, IntGood V E t h r)) := by
  have splitter := flowSplitterLocal23
  have parent := Conjectures.FiveFlow.Z5ConnectivityParentBridge
  have theta := Conjectures.FiveFlow.Z5ConnectivityContractionAndThetaClosure
  have plane := Conjectures.FiveFlow.PlanarThreeEcZ5Connectivity
  have trees := Conjectures.FiveFlow.JlptTwoTreeGroupConnectivityAndSparsity
  have monotone := Conjectures.FiveFlow.Z3MonotonicityAndThickeningDensityBounds
  have intmod := Conjectures.FiveFlow.IntegerModularEquivalence
  classical
  constructor
  · intro hyp
    have g := splitter.2.2 hyp
    constructor
    · intro V E _ _ _ _ t h _ _ _ c _ _ _
      exact g V E t h c
    · apply parent.1
      intro V E _ _ _ _ t h _ _ _ c _ _ _
      exact g V E t h c
  intro V E Q _ _ _ _ _ _ t h q sur fib base
  let D := {e : E // q (t e) ≠ q (h e)}
  let l : D → Q := fun e => q (t e.1)
  let r : D → Q := fun e => q (h e.1)
  have c5 : 4 ≤ Fintype.card (ZMod 5) := by rw [ZMod.card]; decide
  have qc : Lift23.Z5Conn Q D l r := by
    rcases base with four | pair
    · exact trees.2.1 Q D (ZMod 5) l r c5 four
    · haveI : Nonempty Q := by
        obtain ⟨u,v,_,h,_⟩ := pair
        exact Fintype.card_pos_iff.mp (by rw [← h.1]; omega)
      exact trees.1 Q D (ZMod 5) l r c5 pair
  have main : Lift23.Z5Conn V E t h := by
    intro β hb
    obtain ⟨g,hg,hz⟩ := qc (fun x => ∑ v ∈ Finset.univ.filter (fun v : V => q v = x), β v)
      ((Finset.sum_fiberwise Finset.univ q β).trans hb)
    refine Lift23.fiberLift t h q ?_ β g hg hz
    intro x
    rcases fib x with single | ⟨H,hH,disj⟩
    · exact Or.inl single
    refine Or.inr ⟨H,hH,?_⟩
    obtain ⟨v,hv⟩ := sur x
    haveI : Nonempty {v : V // v ∈ Finset.univ.filter (fun v => q v = x)} :=
      ⟨⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩⟩⟩
    rcases disj with a | ⟨c,p⟩ | d | z
    · exact theta.2.2.1 _ _ _ _ a
    · exact (plane _ _ _ _ c p).1
    · exact trees.1 _ _ (ZMod 5) _ _ c5 d
    · exact (monotone.2.2.1 _ _ _ _ z).2 (ZMod 5) c5
  refine ⟨main,(intmod V E t h).mpr ?_⟩
  obtain ⟨f,hf,hz⟩ := main (fun _ => 0) (by simp)
  exact ⟨f,hz,hf⟩
