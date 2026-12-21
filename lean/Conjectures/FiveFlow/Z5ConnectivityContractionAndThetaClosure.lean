import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.Additive.CauchyDavenport

-- The contraction and path arguments follow the published task brief.
-- The path sumsets use the Cauchy Davenport theorem in Mathlib.

namespace FlowZ
open Finset
abbrev K := ZMod 5
def BI (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (f : E → K) (x : V) : K :=
  ∑ e : E, ((if t e = x then f e else (0 : K)) - (if h e = x then f e else (0 : K)))
def Full (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) : Prop :=
  ∃ f : E → K, (∀ v : V, BI V E t h f v = (0 : K)) ∧ ∀ e : E, f e ≠ (0 : K)
def Z5Conn (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (t h : E → V) : Prop :=
  ∀ β : V → K, (∑ v : V, β v) = (0 : K) →
    ∃ f : E → K, (∀ e : E, f e ≠ (0 : K)) ∧ ∀ v : V, BI V E t h f v = β v
def IsCDTheta (V E : Type) (t h : E → V) : Prop :=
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

end FlowZ

namespace FlowZ
open Finset

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  (t h : E → V)

def feasible (b : V → K) : Prop :=
  ∃ f : E → K, (∀ e, f e ≠ 0) ∧ ∀ x, BI V E t h f x = b x

omit [Fintype V] in
theorem full_iff : Full V E t h ↔ feasible t h (fun _ => 0) := by
  constructor
  · rintro ⟨f,hb,hn⟩
    exact ⟨f,hn,hb⟩
  · rintro ⟨f,hn,hb⟩
    exact ⟨f,hb,hn⟩

theorem div_zero (f : E → K) : ∑ x, BI V E t h f x = 0 := by
  unfold BI
  rw [sum_comm]
  apply sum_eq_zero
  intro e _
  rw [sum_sub_distrib, Fintype.sum_ite_eq, Fintype.sum_ite_eq, sub_self]

omit [Fintype V] in
theorem del_eq (f : E → K) (x : V) :
    BI V E t h f x =
      BI V {e : E // t e ≠ h e} (fun e => t e.1) (fun e => h e.1)
        (fun e => f e.1) x := by
  unfold BI
  rw [← Fintype.sum_subtype_add_sum_subtype (fun e => t e ≠ h e)]
  apply add_eq_left.mpr
  apply sum_eq_zero
  intro e _
  rw [not_not.mp e.2, sub_self]

omit [Fintype V] in
theorem del_iff (b : V → K) :
    feasible t h b ↔
      feasible (fun e : {e : E // t e ≠ h e} => t e.1) (fun e => h e.1) b := by
  constructor
  · rintro ⟨f,hn,hb⟩
    exact ⟨fun e => f e.1, fun e => hn e.1, fun x => (del_eq t h f x).symm.trans (hb x)⟩
  · rintro ⟨g,hn,hb⟩
    let f : E → K := fun e => if he : t e ≠ h e then g ⟨e,he⟩ else 1
    have hfg : (fun e : {e : E // t e ≠ h e} => f e.1) = g := by
      funext e
      simp [f,e.2]
    refine ⟨f, fun e => ?_, fun x => ?_⟩
    · unfold f
      split
      · apply hn
      · decide
    · rw [del_eq, hfg, hb]

theorem dropLoops (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (s d : B → A) :
    (Z5Conn A B s d ↔
      Z5Conn A {e : B // s e ≠ d e} (fun e => s e.1) (fun e => d e.1)) ∧
    (Full A B s d ↔
      Full A {e : B // s e ≠ d e} (fun e => s e.1) (fun e => d e.1)) := by
  refine ⟨⟨fun c b hb => (del_iff s d b).mp (c b hb),
    fun c b hb => (del_iff s d b).mpr (c b hb)⟩, ?_⟩
  rw [full_iff, full_iff, del_iff]

variable (S : Finset V)

def collapse (v : V) : Option {v : V // v ∉ S} :=
  if hv : v ∈ S then none else some ⟨v,hv⟩

omit [Fintype V] in
theorem collapse_some (v : V) (x : {v : V // v ∉ S}) :
    collapse S v = some x ↔ v = x.val := by
  unfold collapse
  split
  · next hv =>
      simp only [reduceCtorEq, false_iff]
      exact fun h => x.property (h ▸ hv)
  · simp [Subtype.ext_iff]

omit [Fintype V] in
theorem outer_eq (f : E → K) (x : {v : V // v ∉ S}) :
    BI V E t h f x.1 =
      BI (Option {v : V // v ∉ S}) {e : E // ¬ (t e ∈ S ∧ h e ∈ S)}
        (fun e => collapse S (t e.1)) (fun e => collapse S (h e.1))
        (fun e => f e.1) (some x) := by
  unfold BI
  rw [← Fintype.sum_subtype_add_sum_subtype (fun e => ¬ (t e ∈ S ∧ h e ∈ S))]
  have hn (e : E) (he : ¬ ¬ (t e ∈ S ∧ h e ∈ S)) :
      (if t e = x.1 then f e else 0) - (if h e = x.1 then f e else 0) = 0 := by
    obtain ⟨hu,hv⟩ := not_not.mp he
    have h1 : t e ≠ x.1 := fun e' => x.property (e' ▸ hu)
    have h2 : h e ≠ x.1 := fun e' => x.property (e' ▸ hv)
    simp [h1,h2]
  rw [sum_eq_zero (s := (univ : Finset {e : E // ¬ ¬ (t e ∈ S ∧ h e ∈ S)})) (fun e _ => hn e.1 e.2), add_zero]
  simp only [collapse_some]

variable [DecidableEq E] (H : Finset E) (hH : ∀ e ∈ H, t e ∈ S ∧ h e ∈ S)
include hH in
theorem repair
    (hc : Z5Conn {v : V // v ∈ S} {e : E // e ∈ H}
      (fun e => ⟨t e.1, (hH e.1 e.2).1⟩) (fun e => ⟨h e.1, (hH e.1 e.2).2⟩))
    (b : V → K) (hb : ∑ v, b v = 0)
    (f : E → K) (hn : ∀ e, f e ≠ 0)
    (hout : ∀ v ∉ S, BI V E t h f v = b v) : feasible t h b := by
  let c : E → K := fun e => if e ∈ H then 0 else f e
  have houter (v : V) (hv : v ∉ S) : BI V E t h c v = b v := by
    rw [← hout v hv]
    unfold BI
    apply sum_congr rfl
    intro e _
    by_cases he : e ∈ H
    · have hu : t e ≠ v := fun h' => hv (h' ▸ (hH e he).1)
      have hw : h e ≠ v := fun h' => hv (h' ▸ (hH e he).2)
      simp [hu,hw]
    · simp [c,he]
  have hsum : ∑ x : {v : V // v ∈ S}, (b x.1 - BI V E t h c x.1) = 0 := by
    have hall : ∑ x : V, (b x - BI V E t h c x) = 0 := by
      rw [sum_sub_distrib,hb,div_zero,sub_self]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun v => v ∈ S),
      sum_eq_zero (s := (univ : Finset {v : V // v ∉ S})) (fun e _ => sub_eq_zero.mpr (houter e.1 e.2).symm), add_zero] at hall
    rw [Subsingleton.elim (Subtype.fintype (fun v => v ∈ S)) (Finset.Subtype.fintype S)] at hall
    exact hall
  obtain ⟨g, hg, hbg⟩ := hc _ hsum
  let w : E → K := fun e => if he : e ∈ H then g ⟨e,he⟩ else f e
  refine ⟨w, fun e => ?_, fun v => ?_⟩
  · unfold w
    split
    · apply hg
    · apply hn
  · have heq : BI V E t h w v - BI V E t h c v = b v - BI V E t h c v := by
      by_cases hv : v ∈ S
      · have ha := hbg ⟨v,hv⟩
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
      · rw [houter v hv, sub_self, sub_eq_zero]
        rw [← hout v hv]
        unfold BI
        apply sum_congr rfl
        intro e _
        by_cases he : e ∈ H
        · have hu : t e ≠ v := fun h' => hv (h' ▸ (hH e he).1)
          have hw : h e ≠ v := fun h' => hv (h' ▸ (hH e he).2)
          simp [hu,hw]
        · simp [w,he]
    exact sub_left_inj.mp heq
end FlowZ

namespace FlowZ
open Finset

theorem outside_iff {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (t h : E → V) (S : Finset V) (H : Finset E) (hH : ∀ e ∈ H, t e ∈ S ∧ h e ∈ S)
    (hc : Z5Conn {v : V // v ∈ S} {e : E // e ∈ H}
      (fun e => ⟨t e.1, (hH e.1 e.2).1⟩) (fun e => ⟨h e.1, (hH e.1 e.2).2⟩))
    (b : V → K) (c : Option {v : V // v ∉ S} → K)
    (hb : ∑ v, b v = 0) (hz : ∑ v, c v = 0)
    (hh : ∀ v : {v : V // v ∉ S}, b v.1 = c (some v)) :
    feasible t h b ↔
      feasible (fun e : {e : E // ¬ (t e ∈ S ∧ h e ∈ S)} => collapse S (t e.1))
        (fun e => collapse S (h e.1)) c := by
  let T := fun e : {e : E // ¬ (t e ∈ S ∧ h e ∈ S)} => collapse S (t e.1)
  let D := fun e : {e : E // ¬ (t e ∈ S ∧ h e ∈ S)} => collapse S (h e.1)
  constructor
  · rintro ⟨f,hn,hb'⟩
    let g := fun e : {e : E // ¬ (t e ∈ S ∧ h e ∈ S)} => f e.1
    have ha (x : {v : V // v ∉ S}) : BI _ _ T D g (some x) = c (some x) :=
      (outer_eq t h S f x).symm.trans ((hb' x.1).trans (hh x))
    refine ⟨g, fun e => hn e.1, ?_⟩
    intro x
    cases x with
    | some v => exact ha v
    | none =>
      have hu := div_zero T D g
      rw [Fintype.sum_option] at hu hz
      simp_rw [ha] at hu
      exact add_right_cancel (hu.trans hz.symm)
  · rintro ⟨g,hn,hg⟩
    let f : E → K := fun e => if he : ¬ (t e ∈ S ∧ h e ∈ S) then g ⟨e,he⟩ else 1
    have hr : (fun e : {e : E // ¬ (t e ∈ S ∧ h e ∈ S)} => f e.1) = g := by
      funext e
      exact dite_eq_left e.2
    apply repair t h S H hH hc b hb f
    · intro e
      unfold f
      split
      · apply hn
      · decide
    · intro v hv
      have he := outer_eq t h S f ⟨v,hv⟩
      rw [hr, hg] at he
      exact he.trans (hh ⟨v,hv⟩).symm

theorem lift_zero {V : Type} [Fintype V] [DecidableEq V]
    (S : Finset V) (hS : S.Nonempty)
    (c : Option {v : V // v ∉ S} → K) (hz : ∑ v, c v = 0) :
    ∃ b : V → K, (∑ v, b v) = 0 ∧ ∀ v : {v : V // v ∉ S}, b v.1 = c (some v) := by
  obtain ⟨u,hu⟩ := hS
  let b : V → K := fun v => if hv : v ∈ S then (if u = v then c none else 0)
    else c (some ⟨v,hv⟩)
  have he (v : {v : V // v ∉ S}) : b v.1 = c (some v) := dite_eq_right v.2
  refine ⟨b, ?_, he⟩
  rw [Fintype.sum_option] at hz
  rw [← Fintype.sum_subtype_add_sum_subtype (fun v => v ∈ S)]
  have hin : ∑ v : {v : V // v ∈ S}, b v.1 = c none := by
    rw [← Fintype.sum_ite_eq (⟨u,hu⟩ : {v : V // v ∈ S}) (fun _ => c none)]
    apply sum_congr rfl
    intro v _
    simp [b,v.2,Subtype.ext_iff]
  rw [Subsingleton.elim (Subtype.fintype (fun v => v ∈ S)) (Finset.Subtype.fintype S),
    hin]
  simp_rw [he]
  exact hz


theorem contract :
(∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V)
      (S : Finset V) (H : Finset E) (_hS : S.Nonempty) (hH : ∀ e ∈ H, t e ∈ S ∧ h e ∈ S),
      Z5Conn {v : V // v ∈ S} {e : E // e ∈ H}
        (fun e => ⟨t e.1, (hH e.1 e.2).1⟩) (fun e => ⟨h e.1, (hH e.1 e.2).2⟩) →
      let Q : Type := Option {v : V // v ∉ S}
      let q : V → Q := fun v => if hv : v ∈ S then none else some ⟨v, hv⟩
      let E' : Type := {e : E // ¬ (t e ∈ S ∧ h e ∈ S)}
      let t' : E' → Q := fun e => q (t e.1)
      let h' : E' → Q := fun e => q (h e.1)
      (Z5Conn V E t h ↔ Z5Conn Q E' t' h') ∧ (Full V E t h ↔ Full Q E' t' h')) := by
  intro V E _ _ _ _ t h S H hS hH hc
  dsimp only
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro hG c hz
    obtain ⟨b, hb, he⟩ := lift_zero S hS c hz
    exact (outside_iff t h S H hH hc b c hb hz he).mp (hG b hb)
  · intro hG b hb
    let c : Option {v : V // v ∉ S} → K :=
      fun x => match x with
      | none => -∑ v : {v : V // v ∉ S}, b v.1
      | some v => b v.1
    have hz : ∑ v, c v = 0 := by rw [Fintype.sum_option]; exact neg_add_cancel _
    exact (outside_iff t h S H hH hc b c hb hz (fun _ => rfl)).mpr (hG c hz)
  · rw [full_iff, full_iff]
    exact outside_iff t h S H hH hc _ _ (by simp) (by simp) (fun _ => rfl)
end FlowZ
namespace FlowZ
open Finset
open scoped Pointwise

theorem pickStarts (k : ℕ) (a : Fin k → ℕ) (ha : ∀ i, 1 ≤ a i ∧ a i ≤ 4)
    (hs : 4 ≤ ∑ i : Fin k, (4 - a i)) (c : ∀ i, Fin (a i) → K) (z : K) :
    ∃ b : Fin k → K, (∑ i, b i) = z ∧ ∀ i r, b i + c i r ≠ 0 := by
  let S : Fin k → Finset K := fun i => univ \ univ.image (fun r => -c i r)
  have hS (i : Fin k) : 1 + (4 - a i) ≤ (S i).card := by
    have hi : (univ.image (fun r => -c i r)).card ≤ a i := by
      simpa only [card_univ, Fintype.card_fin] using
        (card_image_le (s := univ) (f := fun r => -c i r))
    dsimp only [S]
    rw [card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card]
    have hai := (ha i).2
    omega
  have aux (s : Finset (Fin k)) : ∃ T : Finset K,
      min 5 (1 + ∑ i ∈ s, (4 - a i)) ≤ T.card ∧
      ∀ y ∈ T, ∃ b : Fin k → K, (∑ i ∈ s, b i) = y ∧ ∀ i ∈ s, b i ∈ S i := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨{0}, by simp, ?_⟩
      intro y hy
      obtain rfl := mem_singleton.mp hy
      exact ⟨fun _ => 0, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨T, hT, ht⟩ := ih
      refine ⟨S i + T, ?_, ?_⟩
      · have hsi := hS i
        have hd := ZMod.cauchy_davenport (p := 5) (by decide)
          (card_pos.mp (show 0 < (S i).card by omega))
          (card_pos.mp (show 0 < T.card by omega))
        rw [sum_insert hi]
        omega
      · intro y hy
        obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hy
        obtain ⟨b, hb, hbs⟩ := ht v hv
        refine ⟨Function.update b i u, ?_, ?_⟩
        · rw [sum_insert hi, Function.update_self, ← hb]
          congr 1
          exact sum_congr rfl fun j hj =>
            Function.update_of_ne (show j ≠ i from ne_of_mem_of_not_mem hj hi) _ _
        · intro j hj
          rcases mem_insert.mp hj with rfl | hj
          · simpa only [Function.update_self] using hu
          · rw [Function.update_of_ne (show j ≠ i from ne_of_mem_of_not_mem hj hi)]
            exact hbs j hj
  obtain ⟨T, hT, ht⟩ := aux univ
  have hfull : T = univ := by
    apply eq_univ_of_card
    have hle := T.card_le_univ
    rw [ZMod.card] at hle ⊢
    omega
  obtain ⟨b, hb, hbs⟩ := ht z (by rw [hfull]; exact mem_univ _)
  refine ⟨b, hb, fun i r hr => ?_⟩
  exact (mem_sdiff.mp (hbs i (mem_univ _))).2
    (mem_image.mpr ⟨r, mem_univ _, (eq_neg_iff_add_eq_zero.mpr hr).symm⟩)

end FlowZ
namespace FlowZ
open Finset

theorem thTotal {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (t h : E → V) (f : E → K) : (∑ x, BI V E t h f x) = 0 := by
  unfold BI
  rw [sum_comm]
  simp [sum_sub_distrib]

theorem thLast {V : Type} [Fintype V] [DecidableEq V] (v : V) (g : V → K)
    (hz : (∑ x, g x) = 0) (ho : ∀ x, x ≠ v → g x = 0) : ∀ x, g x = 0 := by
  intro x
  by_cases hx : x = v
  · subst x
    rw [sum_eq_single v (fun y _ hy => ho y hy) (by simp)] at hz
    exact hz
  · exact ho x hx

theorem thRestrict {V E P : Type} [Fintype E] [Fintype P] [DecidableEq V]
    (t h : E → V) (e : P → E) (he : Function.Injective e) (d : P → K) (x : V) :
    BI V E t h (Function.extend e d (fun _ => 1)) x -
      BI V E t h (Function.extend e (fun _ => 0) (fun _ => 1)) x =
      ∑ p, ((if t (e p) = x then d p else 0) - (if h (e p) = x then d p else 0)) := by
  classical
  unfold BI
  rw [← sum_sub_distrib, ← sum_subset (subset_univ (univ.image e)), sum_image he.injOn]
  · simp [he.extend_apply]
  · intro b _ hb
    have hn : ¬∃ p, e p = b := by simpa using hb
    simp only [Function.extend_apply' _ _ _ hn, sub_self]

def thMiddle {m : ℕ} (j : Fin (m-1)) : Fin (m+1) :=
  ⟨j.val+1, by omega⟩

def thPref {V : Type} {m : ℕ} (y : Fin (m+1) → V) (δ : V → K) : ℕ → K
  | 0 => 0
  | r+1 => thPref y δ r + if hr : r+1 < m then δ (y ⟨r+1, by omega⟩) else 0

theorem thPath {V : Type} [DecidableEq V] {m : ℕ} (hm : 1 ≤ m)
    (y : Fin (m+1) → V) (δ : V → K) (b : K) (x : V) (hv : y (Fin.last m) ≠ x) :
    (∑ r : Fin m, ((if y r.castSucc = x then b + thPref y δ r.val else 0) -
      (if y r.succ = x then b + thPref y δ r.val else 0))) =
      (if y 0 = x then b else 0) +
      ∑ j : Fin (m-1), if y (thMiddle j) = x then δ x else 0 := by
  cases m with
  | zero => omega
  | succ m =>
    rw [sum_sub_distrib, Fin.sum_univ_succ,
      Fin.sum_univ_castSucc (fun r : Fin (m+1) =>
        if y r.succ = x then b + thPref y δ r.val else 0)]
    have h0 : (0 : Fin (m+1)).castSucc = 0 := rfl
    have hend : (Fin.last m).succ = Fin.last (m+1) := rfl
    simp only [h0, hend, ite_eq_right hv, Fin.val_zero, thPref, add_zero, add_sub_assoc,
      ← sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro j _
    have hj : j.val + 1 < m+1 := by omega
    have hmid : j.succ.castSucc = thMiddle (m := m+1) j := rfl
    have hmid' : j.castSucc.succ = thMiddle (m := m+1) j := rfl
    have heq : (⟨j.val+1, Nat.lt_succ_of_lt hj⟩ : Fin (m+1+1)) =
        thMiddle (m := m+1) j := rfl
    simp only [hmid, hmid', Fin.val_succ, Fin.val_castSucc, thPref, dite_eq_left hj, heq]
    split
    · rename_i h
      rw [h, ← add_assoc, add_sub_cancel_left]
    · exact sub_self _

theorem thMids {V : Type} [DecidableEq V] {u v : V} {k : ℕ} {a : Fin k → ℕ}
    (pv : ∀ i, Fin (a i + 1) → V)
    (hend : ∀ i, pv i 0 = u ∧ pv i (Fin.last (a i)) = v)
    (hin : ∀ (i : Fin k) (r : Fin (a i+1)), 0 < r.val → r.val < a i → pv i r ≠ u ∧ pv i r ≠ v)
    (hd : ∀ (i₁ i₂ : Fin k) (r₁ : Fin (a i₁+1)) (r₂ : Fin (a i₂+1)),
      0 < r₁.val → r₁.val < a i₁ → 0 < r₂.val → r₂.val < a i₂ →
      pv i₁ r₁ = pv i₂ r₂ → i₁ = i₂ ∧ r₁.val = r₂.val)
    (hc : ∀ w : V, ∃ (i : Fin k) (r : Fin (a i+1)), pv i r = w)
    (δ : V → K) (b : Fin k → K) (hb : (∑ i, b i) = δ u) (x : V) (hx : x ≠ v) :
    (∑ i : Fin k, ((if pv i 0 = x then b i else 0) +
      ∑ j : Fin (a i-1), if pv i (thMiddle j) = x then δ x else 0)) = δ x := by
  rw [sum_add_distrib]
  by_cases hu : x = u
  · subst x
    have hn (i : Fin k) (j : Fin (a i-1)) : pv i (thMiddle j) ≠ u :=
      (hin i (thMiddle j) (Nat.succ_pos _) (by simp only [thMiddle]; omega)).1
    simp [fun i => (hend i).1, hn, hb]
  · let M : (Σ i : Fin k, Fin (a i-1)) → V := fun p => pv p.1 (thMiddle p.2)
    have hm : Function.Injective M := by
      rintro ⟨i, r⟩ ⟨j, s⟩ he
      obtain ⟨hij, hrs⟩ := hd i j (thMiddle r) (thMiddle s)
        (Nat.succ_pos _) (by simp only [thMiddle]; omega)
        (Nat.succ_pos _) (by simp only [thMiddle]; omega) he
      subst j
      have h : r = s := Fin.ext (Nat.succ.inj hrs)
      subst s
      rfl
    obtain ⟨i, r, hr⟩ := hc x
    have hr0 : 0 < r.val := by
      by_contra! hn
      have he : r = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      exact hu (hr.symm.trans (he ▸ (hend i).1))
    have hra : r.val < a i := by
      by_contra! hn
      have he : r = Fin.last (a i) := Fin.ext (by simp only [Fin.val_last]; omega)
      exact hx (hr.symm.trans (he ▸ (hend i).2))
    let p : Σ i : Fin k, Fin (a i-1) := ⟨i, ⟨r.val-1, by omega⟩⟩
    have hp : M p = x := by
      change pv i (thMiddle (m := a i) ⟨r.val-1, _⟩) = x
      have he : thMiddle (m := a i) ⟨r.val-1, by omega⟩ = r :=
        Fin.ext (by simp only [thMiddle]; omega)
      exact (congrArg (pv i) he).trans hr
    have hz (q : Σ i : Fin k, Fin (a i-1)) : M q = x ↔ q = p :=
      (iff_of_eq (congrArg (fun z => M q = z) hp.symm)).trans hm.eq_iff
    simp only [fun j => (hend j).1, ite_eq_right (Ne.symm hu), sum_const_zero, zero_add]
    rw [← Fintype.sum_sigma']
    change (∑ q, if M q = x then δ x else 0) = δ x
    simp [hz]

def thSign {V : Type} [DecidableEq V] (s t : V) (z : K) : K :=
  if s = t then z else -z

theorem thSignOk {V : Type} [DecidableEq V] {s t w y : V}
    (hc : (s = w ∧ t = y) ∨ (t = w ∧ s = y)) (z : K) (x : V) :
    (if s = x then thSign s w z else 0) - (if t = x then thSign s w z else 0) =
      (if w = x then z else 0) - (if y = x then z else 0) := by
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [thSign]
  · by_cases he : s = t
    · subst s
      simp
    · simp only [thSign, ite_eq_right he]
      by_cases hs : s = x <;> by_cases ht : t = x <;> simp [hs, ht]

theorem thetaConn (V E : Type) [Fintype V] [Fintype E] [DecidableEq V]
    (t h : E → V) : IsCDTheta V E t h → Z5Conn V E t h := by
  classical
  rintro ⟨u, v, k, a, pe, pv, _, _, ha, hs, hend, hor, he, hin, hd, hc⟩ β hβ
  let e : (Σ i : Fin k, Fin (a i)) → E := fun p => pe p.1 p.2
  let g : E → K := Function.extend e (fun _ => 0) (fun _ => 1)
  let δ : V → K := fun x => β x - BI V E t h g x
  let c : ∀ i, Fin (a i) → K := fun i r => thPref (pv i) δ r.val
  obtain ⟨b, hb, hgood⟩ := pickStarts k a ha hs c (δ u)
  let d : (Σ i : Fin k, Fin (a i)) → K := fun p =>
    thSign (t (e p)) (pv p.1 p.2.castSucc) (b p.1 + c p.1 p.2)
  let f : E → K := Function.extend e d (fun _ => 1)
  refine ⟨f, ?_, ?_⟩
  · intro w
    by_cases hw : ∃ p, e p = w
    · obtain ⟨p, rfl⟩ := hw
      have hi : Function.Injective e := he
      simp only [f, hi.extend_apply, d, thSign]
      split
      · exact hgood _ _
      · exact neg_ne_zero.mpr (hgood _ _)
    · simp only [f, Function.extend_apply' _ _ _ hw]
      exact show (1 : K) ≠ 0 by decide
  · have htot : (∑ x, (BI V E t h f x - β x)) = 0 := by
      rw [sum_sub_distrib, thTotal, hβ, sub_zero]
    have hm : ∀ x, x ≠ v → BI V E t h f x - β x = 0 := by
      intro x hx
      have hdif : BI V E t h f x - BI V E t h g x = δ x := by
        refine (thRestrict t h e he d x).trans ?_
        rw [Fintype.sum_sigma]
        refine Eq.trans ?_ (thMids pv hend hin hd hc δ b hb x hx)
        apply sum_congr rfl
        intro i _
        refine Eq.trans ?_ (thPath (ha i).1 (pv i) δ (b i) x
          (fun h => hx (h.symm.trans (hend i).2)))
        apply sum_congr rfl
        intro r _
        exact thSignOk (hor i r) (b i + c i r) x
      change BI V E t h f x - BI V E t h g x = β x - BI V E t h g x at hdif
      exact sub_eq_zero.mpr (sub_left_injective hdif)
    intro x
    exact sub_eq_zero.mp (thLast v (fun w => BI V E t h f w - β w) htot hm x)

end FlowZ


namespace FlowZ
open Finset

def tPet : Fin 15 → Fin 10 := ![0, 1, 2, 3, 4, 5, 7, 9, 6, 8, 0, 1, 2, 3, 4]
def hPet : Fin 15 → Fin 10 := ![1, 2, 3, 4, 0, 7, 9, 6, 8, 5, 5, 6, 7, 8, 9]

def pt : Fin 8 → Fin 7 := ![0,1,2,3,4,5,0,2]
def ph : Fin 8 → Fin 7 := ![1,2,3,4,0,6,5,6]
def plen : Fin 3 → ℕ := ![2,3,3]
def pedge (i : Fin 3) (j : Fin (plen i)) : Fin 8 :=
  if i = 0 then (if j.val = 0 then 0 else 1)
  else if i = 1 then (if j.val = 0 then 4 else if j.val = 1 then 3 else 2)
  else (if j.val = 0 then 6 else if j.val = 1 then 5 else 7)
def pvert (i : Fin 3) (j : Fin (plen i + 1)) : Fin 7 :=
  if j.val = 0 then 0 else
  if i = 0 then (if j.val = 1 then 1 else 2)
  else if i = 1 then (if j.val = 1 then 4 else if j.val = 2 then 3 else 2)
  else (if j.val = 1 then 5 else if j.val = 2 then 6 else 2)

theorem pTheta : IsCDTheta (Fin 7) (Fin 8) pt ph := by
  refine ⟨0, 2, 3, plen, pedge, pvert, by decide, by decide, by decide,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp
    decide
  · decide
  · decide
  · unfold Function.Injective
    decide
  · decide
  · decide
  · decide

def pickPet (v : K) : K := if v = 1 then 2 else 1

theorem pickPet_ok (v : K) : pickPet v ≠ 0 ∧ pickPet v ≠ v := by
  unfold pickPet
  by_cases hv : v = 1
  · subst v
    decide
  · rw [ite_eq_right hv]
    exact ⟨by decide, Ne.symm hv⟩

theorem pBuild (theta : Z5Conn (Fin 7) (Fin 8) pt ph) :
    Z5Conn (Fin 10) (Fin 15) tPet hPet := by
  intro β hβ
  let u := pickPet (1 + β 6)
  let v := pickPet (β 8 + u)
  let w := pickPet (1 - β 9)
  have hu : u ≠ 0 ∧ u ≠ 1 + β 6 := pickPet_ok _
  have hv : v ≠ 0 ∧ v ≠ β 8 + u := pickPet_ok _
  have hw : w ≠ 0 ∧ w ≠ 1 - β 9 := pickPet_ok _
  let a := u - (1 + β 6)
  let b := v - (β 8 + u)
  let c := (1 - β 9) - w
  have ha : a ≠ 0 := sub_ne_zero.mpr hu.2
  have hb : b ≠ 0 := sub_ne_zero.mpr hv.2
  have hc : c ≠ 0 := sub_ne_zero.mpr hw.2.symm
  let B : Fin 7 → K := ![β 0, β 1 - a, β 2, β 3 - b, β 4 - w, β 5 + v, β 7 - c]
  have hB : (∑ i, B i) = 0 := by
    rw [← hβ]
    simp [B, a, b, c, Fin.sum_univ_succ]
    abel
  obtain ⟨g, hg, hg'⟩ := theta B hB
  let f : Fin 15 → K :=
    ![g 0, g 1, g 2, g 3, g 4, g 5, c, 1, u, v, g 6, a, g 7, b, w]
  refine ⟨f, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [f, hg, ha, hb, hc, hu.1, hv.1, hw.1]
    decide
  · intro i
    fin_cases i
    · simpa [BI, f, tPet, hPet, pt, ph, B, Fin.sum_univ_succ] using hg' 0
    · have e := hg' 1
      simp [BI, f, tPet, hPet, pt, ph, B, Fin.sum_univ_succ] at e ⊢
      refine Eq.trans ?_ (eq_sub_iff_add_eq.mp e)
      abel
    · simpa [BI, f, tPet, hPet, pt, ph, B, Fin.sum_univ_succ] using hg' 2
    · have e := hg' 3
      simp [BI, f, tPet, hPet, pt, ph, B, Fin.sum_univ_succ] at e ⊢
      refine Eq.trans ?_ (eq_sub_iff_add_eq.mp e)
      abel
    · have e := hg' 4
      simp [BI, f, tPet, hPet, pt, ph, B, Fin.sum_univ_succ] at e ⊢
      refine Eq.trans ?_ (eq_sub_iff_add_eq.mp e)
      abel
    · have e := hg' 5
      simp [BI, f, tPet, hPet, pt, ph, B, Fin.sum_univ_succ] at e ⊢
      refine Eq.trans ?_ (sub_eq_iff_eq_add.mpr e)
      abel
    · simp [BI, f, tPet, hPet, a, Fin.sum_univ_succ]
      abel
    · have e := hg' 6
      simp [BI, f, tPet, hPet, pt, ph, B, Fin.sum_univ_succ] at e ⊢
      refine Eq.trans ?_ (eq_sub_iff_add_eq.mp e)
      abel
    · simp [BI, f, tPet, hPet, b, Fin.sum_univ_succ]
      abel
    · simp [BI, f, tPet, hPet, c, Fin.sum_univ_succ]

theorem petConn : Z5Conn (Fin 10) (Fin 15) tPet hPet :=
  pBuild (thetaConn (Fin 7) (Fin 8) pt ph pTheta)

end FlowZ
namespace FlowZ

private theorem flowStep {x y : K} (h : y - x = 1) : y = x + 1 := by
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

theorem notCycle5 :
    ¬ Z5Conn (Fin 5) (Fin 5) (fun e => e) (fun e => e + 1) := by
  intro h
  obtain ⟨f, hn, hf⟩ := h (fun _ => 1) (by decide)
  have h1 : f 1 = f 0 + 1 := flowStep (by simpa [BI] using hf 1)
  have h2 : f 2 = f 1 + 1 := flowStep (by simpa [BI, Fin.sum_univ_succ] using hf 2)
  have h3 : f 3 = f 2 + 1 := flowStep (by simpa [BI, Fin.sum_univ_succ] using hf 3)
  have h4 : f 4 = f 3 + 1 := flowStep (by simpa [BI, Fin.sum_univ_succ] using hf 4)
  have impossible : ∀ x : K, x ≠ 0 → x+1 ≠ 0 → x+1+1 ≠ 0 →
      x+1+1+1 ≠ 0 → x+1+1+1+1 ≠ 0 → False := by decide
  apply impossible (f 0) (hn 0)
  · rw [← h1]
    exact hn _
  · rw [← h1, ← h2]
    exact hn _
  · rw [← h1, ← h2, ← h3]
    exact hn _
  · rw [← h1, ← h2, ← h3, ← h4]
    exact hn _

private theorem threePathStart {x y w : K} (hx : x ≠ 0) (hy : y ≠ 0) (hw : w ≠ 0)
    (hxy : y - x = 1) (hyw : w - y = 1) : x = 1 ∨ x = 2 := by
  have allowed : ∀ a : K, a ≠ 0 → a+1 ≠ 0 → a+1+1 ≠ 0 → a = 1 ∨ a = 2 := by decide
  rw [flowStep hyw, flowStep hxy] at hw
  rw [flowStep hxy] at hy
  exact allowed x hx hy hw

theorem notTh333 :
    ¬ Z5Conn (Fin 8) (Fin 9) ![0, 2, 3, 0, 4, 5, 0, 6, 7]
      ![2, 3, 1, 4, 5, 1, 6, 7, 1] := by
  intro h
  obtain ⟨f, hn, hf⟩ := h ![2, 2, 1, 1, 1, 1, 1, 1] (by decide)
  have h0 : f 0 + (f 3 + f 6) = 2 := by simpa [BI, Fin.sum_univ_succ] using hf 0
  have ha := threePathStart (hn 0) (hn 1) (hn 2)
    (by simpa [BI, Fin.sum_univ_succ] using hf 2)
    (by simpa [BI, Fin.sum_univ_succ] using hf 3)
  have hb := threePathStart (hn 3) (hn 4) (hn 5)
    (by simpa [BI, Fin.sum_univ_succ] using hf 4)
    (by simpa [BI, Fin.sum_univ_succ] using hf 5)
  have hc := threePathStart (hn 6) (hn 7) (hn 8)
    (by simpa [BI, Fin.sum_univ_succ] using hf 6)
    (by simpa [BI, Fin.sum_univ_succ] using hf 7)
  revert h0
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
    rw [ha, hb, hc] <;> decide

end FlowZ

theorem Conjectures.FiveFlow.Z5ConnectivityContractionAndThetaClosure : (by
  classical
  let K : Type := ZMod 5
  let BI (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (f : E → K) (x : V) : K :=
    ∑ e : E, ((if t e = x then f e else (0 : K)) - (if h e = x then f e else (0 : K)))
  let Full (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) : Prop :=
    ∃ f : E → K, (∀ v : V, BI V E t h f v = (0 : K)) ∧ ∀ e : E, f e ≠ (0 : K)
  let Z5Conn (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (t h : E → V) : Prop :=
    ∀ β : V → K, (∑ v : V, β v) = (0 : K) →
      ∃ f : E → K, (∀ e : E, f e ≠ (0 : K)) ∧ ∀ v : V, BI V E t h f v = β v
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
  let tPet : Fin 15 → Fin 10 := ![0, 1, 2, 3, 4, 5, 7, 9, 6, 8, 0, 1, 2, 3, 4]
  let hPet : Fin 15 → Fin 10 := ![1, 2, 3, 4, 0, 7, 9, 6, 8, 5, 5, 6, 7, 8, 9]
  let tTh333 : Fin 9 → Fin 8 := ![0, 2, 3, 0, 4, 5, 0, 6, 7]
  let hTh333 : Fin 9 → Fin 8 := ![2, 3, 1, 4, 5, 1, 6, 7, 1]
  exact
    (∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
      (Z5Conn V E t h ↔
        Z5Conn V {e : E // t e ≠ h e} (fun e => t e.1) (fun e => h e.1)) ∧
      (Full V E t h ↔
        Full V {e : E // t e ≠ h e} (fun e => t e.1) (fun e => h e.1))) ∧
    (∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V)
      (S : Finset V) (H : Finset E) (hS : S.Nonempty) (hH : ∀ e ∈ H, t e ∈ S ∧ h e ∈ S),
      Z5Conn {v : V // v ∈ S} {e : E // e ∈ H}
        (fun e => ⟨t e.1, (hH e.1 e.2).1⟩) (fun e => ⟨h e.1, (hH e.1 e.2).2⟩) →
      let Q : Type := Option {v : V // v ∉ S}
      let q : V → Q := fun v => if hv : v ∈ S then none else some ⟨v, hv⟩
      let E' : Type := {e : E // ¬ (t e ∈ S ∧ h e ∈ S)}
      let t' : E' → Q := fun e => q (t e.1)
      let h' : E' → Q := fun e => q (h e.1)
      (Z5Conn V E t h ↔ Z5Conn Q E' t' h') ∧ (Full V E t h ↔ Full Q E' t' h')) ∧
    (∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (t h : E → V),
      IsCDTheta V E t h → Z5Conn V E t h) ∧
    Z5Conn (Fin 10) (Fin 15) tPet hPet ∧
    (¬ Z5Conn (Fin 5) (Fin 5) (fun e => e) (fun e => e + 1)) ∧
    (¬ Z5Conn (Fin 8) (Fin 9) tTh333 hTh333)) := by
  exact ⟨FlowZ.dropLoops, FlowZ.contract, FlowZ.thetaConn, FlowZ.petConn,
    FlowZ.notCycle5, FlowZ.notTh333⟩
