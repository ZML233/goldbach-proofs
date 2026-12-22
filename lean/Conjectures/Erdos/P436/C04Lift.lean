import Mathlib
import Conjectures.Erdos.P436.C02Clusters

-- SPDX-License-Identifier: Apache-2.0
/- Erdős 436 (ii). Regrouped for v4.36.0, with changes to instances, proofs and names.
Adapted from Brice Pouly, affine correlations, hexagon:2612.02133v2.
https://github.com/Vulkin-prog/affine-elliott-lean/tree/0ab1014590b54c25ad1ccee5bb29ad43281ac785
The Chowla components derive from Vlado Vojdanovski and Codex,
https://github.com/Vlado-V/ordinary-chowla/tree/eb022d3b81880c295389e55757edebb56e03eb8d
including the Goldbach port, Conjectures.Goldbach.ChowlaLiouvilleAllOrders,
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/cc0323672b6c821bdddce95702b9b6b2208d4e3c
Progression and lattice arguments by OpenAI and collaborators from
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1
All these sources are licensed under Apache-2.0. -/

-- Chowla.Paths.Stable
/-! # Adaptive iteration through an arbitrary finite number of lifts -/

noncomputable section
noncomputable section
open Finset
namespace Chowla.Paths

variable {α : Type*} [Fintype α] [DecidableEq α]
  {w C ε t d b B E e σ β : ℝ} {T G H : α → α → ℝ}
  {U W R : Finset α} {V : ℕ → Finset α}

/-- Stability data on the original restricted kernel. The width b is
fixed once for all stages. B is the total permitted outer loss. -/
structure Stable (w C ε t d b B σ β : ℝ) (T : α → α → ℝ)
    (U W : Finset α) (V : ℕ → Finset α) : Prop where
  design : Design w T U W V t d σ (3 * β / 4)
  majorant : Majorant w C ε T
  budget : Budget w C ε d b B
  loss : 16 * (B + 2 * b) ≤ β

namespace Stable

variable (h : Stable w C ε t d b B σ β T U W V)

include h

theorem alive (st : State w d b E T G R) (he : E ≤ B) :
    Design w G (U \ R) (W \ R) (fun i => V i \ R) (t / 2) (d / 2) σ (β / 2) :=
  h.design.survive st
    (by linarith [h.budget.small h.majorant.Cpos, h.budget.bpos, h.design.small])
    (by linarith [h.loss])

theorem advance (st : State w d b E T G R) (hh : Bounds w H) (hle : ∀ x y, H x y ≤ G x y)
    (hc : edges w G univ univ - edges w H univ univ ≤ e) (he : E + e ≤ B) :
    ∃ S : Finset α, R ⊆ S ∧ State w d b (E + e) T (survivors H S) S ∧
      d * mass w S ≤ 8 * (E + e) ∧
      Design w (survivors H S) (U \ S) (W \ S) (fun i => V i \ S)
        (t / 2) (d / 2) σ (β / 2) := by
  obtain ⟨S,hS,hst⟩ := st.update h.design.bounds h.majorant hh hle hc (h.budget.tight he)
  exact ⟨S,hS,hst,hst.sharp,h.alive hst he⟩

/-- The predicate P can carry the frequencies or central comparisons through
the iteration. At a given stage they need only be preserved after arbitrary
further restrictions to subsets of vertices. -/
theorem iterate (P : ℕ → (α → α → ℝ) → Finset α → Prop)
    (h₀ : P 0 T ∅) (n : ℕ) (he : 0 ≤ e) (hn : n * e ≤ B)
    (lift : ∀ j < n, ∀ G R, P j G R →
      Design w G (U \ R) (W \ R) (fun i => V i \ R) (t / 2) (d / 2) σ (β / 2) →
      ∃ H, Bounds w H ∧ (∀ x y, H x y ≤ G x y) ∧
        edges w G univ univ - edges w H univ univ ≤ e ∧
        ∀ S, R ⊆ S → P (j+1) (survivors H S) S) :
    ∃ G R, P n G R ∧ State w d b (n * e) T G R ∧ d * mass w R ≤ 8 * (n * e) ∧
      Design w G (U \ R) (W \ R) (fun i => V i \ R) (t / 2) (d / 2) σ (β / 2) := by
  have cap (j : ℕ) (hj : j ≤ n) : j * e ≤ B :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) he).trans hn
  have aux (j : ℕ) (hj : j ≤ n) : ∃ G R, P j G R ∧ State w d b (j * e) T G R := by
    induction j with
    | zero =>
      refine ⟨T, ∅, h₀, ?_⟩
      simpa using (State.initial h.design.bounds h.budget.dpos.le h.budget.bpos)
    | succ i ih =>
      have hi : i ≤ n := Nat.le_of_succ_le hj
      obtain ⟨G,R,hp,st⟩ := ih hi
      obtain ⟨H,hh,hle,hc,hl⟩ := lift i hj G R hp (h.alive st (cap i hi))
      have hc' := cap (i+1) hj
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hc' ⊢
      obtain ⟨S,hrs,st',_,_⟩ := h.advance st hh hle hc hc'
      exact ⟨_, S, hl S hrs, st'⟩
  obtain ⟨G,R,hp,st⟩ := aux n le_rfl
  exact ⟨G,R,hp,st,st.sharp,h.alive st hn⟩

end Stable
end Chowla.Paths
end
end

-- Chowla.Lift.Kernel
/-! # From labelled edges to normalized kernels -/

noncomputable section

namespace Chowla.Lift

open Finset Chowla.Paths
noncomputable section

variable {α : Type*} {E F : Edges α} {P : Finset ℕ}
  {X φ : α → ℝ} {Y Q ε t d σ β : ℝ} {k : ℕ}
  {W U : Finset α} {V : ℕ → Finset α}

/-- Symmetry including the order of the prime labels. -/
def Balanced (E : Edges α) : Prop :=
  ∀ ⦃x y p q⦄, (p,q) ∈ E x y → (q,p) ∈ E y x

theorem Balanced.card (h : Balanced E) (x y : α) : (E x y).card = (E y x).card := by
  have hle (a b : α) : (E a b).card ≤ (E b a).card := by
    apply card_le_card_of_injOn Prod.swap _ Prod.swap_injective.injOn
    rintro ⟨p,q⟩ hp
    exact h hp
  exact le_antisymm (hle _ _) (hle _ _)

theorem Positions.sub (h : Positions E X P Y Q) (hle : F ≤ E) :
    Positions F X P Y Q :=
  { h with
    labels := fun {x y _ _} hp => h.labels (hle x y hp)
    loc := fun {x y _ _} hp => h.loc (hle x y hp) }

theorem Phase.sub (h : Phase E φ k ε) (hle : F ≤ E) : Phase F φ k ε :=
  fun {x y _ _} hp => h (hle x y hp)

/-- Keep all labels on the indicated induced subgraph. -/
def induced [DecidableEq α] (E : Edges α) (S : Finset α) : Edges α :=
  fun x y => if x ∈ S ∧ y ∈ S then E x y else ∅

@[simp] theorem mem_induced [DecidableEq α] {x y : α} {p q : ℕ} {S : Finset α} :
    (p,q) ∈ induced E S x y ↔ x ∈ S ∧ y ∈ S ∧ (p,q) ∈ E x y := by
  rw [induced, ← and_assoc]
  split <;> simp_all

theorem induced_le [DecidableEq α] (E : Edges α) (S : Finset α) : induced E S ≤ E := by
  rintro x y ⟨p,q⟩ h
  exact (mem_induced.mp h).2.2

theorem Balanced.induced [DecidableEq α] (h : Balanced E) (S : Finset α) :
    Balanced (induced E S) := by
  intro x y p q he
  obtain ⟨hx,hy,hp⟩ := mem_induced.mp he
  exact mem_induced.mpr ⟨hy,hx,h hp⟩

def kernel (Y : ℝ) (P : Finset ℕ) (E : Edges α) (x y : α) : ℝ :=
  (E x y).card * Y / (P.card : ℝ)^2

theorem kernel_mono (hY : 0 ≤ Y) (hle : F ≤ E) (P : Finset ℕ) (x y : α) :
    kernel Y P F x y ≤ kernel Y P E x y := by
  unfold kernel
  gcongr
  exact hle x y

theorem kernel_induced [DecidableEq α] (Y : ℝ) (P : Finset ℕ) (E : Edges α) (S : Finset α) :
    kernel Y P (induced E S) = cut (kernel Y P E) S := by
  funext x y
  by_cases h : x ∈ S ∧ y ∈ S <;> simp [cut,kernel,induced,h]

theorem kernel_degree [DecidableEq α] (hY : 0 < Y)
    (E : Edges α) (P : Finset ℕ) (x : α) (S : Finset α) :
    deg (1/Y) (kernel Y P E) x S = (row E S x).card / (P.card : ℝ)^2 := by
  simp only [deg,avg,kernel,div_eq_mul_inv,← sum_mul,row_card,Nat.cast_sum]
  field_simp

theorem kernel_edges [DecidableEq α] (hY : 0 < Y)
    (E : Edges α) (P : Finset ℕ) (S T : Finset α) :
    edges (1/Y) (kernel Y P E) S T = countEdges E S T / (Y * (P.card : ℝ)^2) := by
  simp only [edges, avg, kernel_degree hY, count_rows]
  simp only [div_eq_mul_inv, ← sum_mul]
  ring

theorem kernel_pos {x y : α} (hY : 0 < Y) (hP : 0 < P.card) :
    0 < kernel Y P E x y ↔ (E x y).Nonempty := by
  rw [kernel,lt_div_iff₀ (by positivity), zero_mul, mul_pos_iff_of_pos_right hY, Nat.cast_pos,
    card_pos]

theorem mass_ge (hY : 0 < Y) {S : Finset α} : t ≤ mass (1/Y) S ↔ t*Y ≤ S.card := by
  rw [mass,one_div,inv_mul_eq_div,le_div_iff₀ hY]

theorem mass_le (hY : 0 < Y) {S : Finset α} : mass (1/Y) S ≤ t ↔ (S.card : ℝ) ≤ t*Y := by
  rw [mass,one_div,inv_mul_eq_div,div_le_iff₀ hY]

variable [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
theorem Positions.mass_bound (h : Positions E X P Y Q) :
    mass (1/Y) (univ : Finset α) ≤ 2 :=
  (mass_le h.ypos).mpr (h.card_bound _)

theorem Positions.bounds (h : Positions E X P Y Q) (hs : Balanced E) (hP : 0 < P.card) :
    Bounds (1/Y) (kernel Y P E) := by
  have hY := h.ypos
  refine ⟨by positivity,fun _ _ => by unfold kernel; positivity,?_,?_⟩
  · intro x y
    rw [kernel,kernel,hs.card x y]
  intro x
  rw [kernel_degree hY,div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast h.labelling.row_le univ x

theorem support_link (hY : 0 < Y) (hP : 0 < P.card)
    (h : Design (1/Y) (kernel Y P E) U W V t d σ β)
    (hle : F ≤ E) (x y : α) (hp : 0 < kernel Y P F x y) :
    Link F (V 4) x y := by
  have hs := h.support x y (hp.trans_le (kernel_mono hY.le hle P x y))
  exact ⟨hs.1,hs.2,(kernel_pos hY hP).mp hp⟩

theorem design_reaches (hY : 0 < Y) (hP : 0 < P.card) (hβ : 0 < β)
    (h : Design (1/Y) (kernel Y P E) U W V t d σ β) :
    Lift.Reaches E (V 4) U (σ * Y) := by
  intro S hS T hT hs ht
  obtain ⟨a,ha,b,c,r,e,he,h1,h2,h3,h4⟩ := exists_path h.bounds
    (hβ.trans_le (h.paths S hS T hT ((mass_ge hY).mpr hs) ((mass_ge hY).mpr ht)))
  have hl := support_link hY hP h (F := E) le_rfl
  exact ⟨a,ha,b,c,r,e,he,hl _ _ h1,hl _ _ h2,hl _ _ h3,hl _ _ h4⟩

theorem design_minimum (hY : 0 < Y) (hP : 0 < P.card)
    (h : Design (1/Y) (kernel Y P E) U W V t d σ β) (x : α) (hx : x ∈ V 4) :
    d * (P.card : ℝ)^2 ≤ (row E (V 4) x).card := by
  have hm := h.minimum hx
  rwa [kernel_degree hY, le_div_iff₀ (by positivity)] at hm

end
end Chowla.Lift
end

-- Chowla.Lift.Starts
/-! # Counting possible starting labels by two-step walks -/

noncomputable section

namespace Chowla.Lift

open Finset Chowla.Paths Chowla.Clusters
noncomputable section

/-- Reindex a finite incidence count by the second coordinate. -/
theorem sum_card_incidence {ι κ : Type*} [DecidableEq κ]
    (I : Finset ι) (J : Finset κ) (f : ι → Finset κ) (h : ∀ i ∈ I, f i ⊆ J) :
    ∑ i ∈ I, ((f i).card : ℝ) =
      ∑ j ∈ J, ((I.filter fun i => j ∈ f i).card : ℝ) := by
  calc
    _ = ∑ i ∈ I, ∑ j ∈ J, if j ∈ f i then (1:ℝ) else 0 := by
      refine sum_congr rfl fun i hi => ?_
      rw [← sum_filter, show (J.filter fun j => j ∈ f i) = f i by
        ext j; simp [and_iff_right_of_imp (show j ∈ f i → j ∈ J from fun hj => h i hi hj)]]
      simp
    _ = _ := by rw [sum_comm]; simp

variable {α : Type*} [Fintype α] [DecidableEq α] (F : Frame α)
  {E : Edges α} {Y σ t : ℝ} {U : Finset α}

def adjacent (E : Edges α) (z : Pt α) : Finset (Pt α) :=
  F.pool.filter (fun a => (z.2,a.2) ∈ E z.1 a.1)

omit [DecidableEq α] in
@[simp] theorem mem_adjacent {a z : Pt α} :
    a ∈ adjacent F E z ↔ a.2 ∈ F.P ∧ (z.2,a.2) ∈ E z.1 a.1 := by
  simp [adjacent]

omit [DecidableEq α] in
theorem adj_unique (he : F.Respects E) {a b z : Pt α}
    (ha : a ∈ adjacent F E z) (hb : b ∈ adjacent F E z) (h : a.2 = b.2) : a = b := by
  have ha' := ((mem_adjacent F).mp ha).2
  rw [h] at ha'
  exact Prod.ext ((F.labelling he).target ha' ((mem_adjacent F).mp hb).2) h

omit [DecidableEq α] in
theorem adj_bound (he : F.Respects E) (z : Pt α) : (adjacent F E z).card ≤ F.P.card := by
  apply card_le_card_of_injOn Prod.snd
  · exact fun _ ha => ((mem_adjacent F).mp ha).1
  exact fun _ ha _ hb h => adj_unique F he ha hb h

theorem row_le_adjacent (he : F.Respects E) (u : α) (S : Finset α) :
    (row E S u).card ≤ ∑ r ∈ F.P, (adjacent F E (u,r)).card := by
  have hp : Set.MapsTo (fun z : State α => z.2.1) (row E S u) F.P := by
    rintro ⟨y,p,q⟩ hy
    exact (he (mem_row.mp hy).2).1
  rw [card_eq_sum_card_fiberwise hp]
  refine sum_le_sum fun r _ => ?_
  apply card_le_card_of_injOn (fun z => (z.1,z.2.2))
  · rintro ⟨y,p,q⟩ hy
    obtain ⟨hy,hp⟩ := mem_filter.mp hy
    change p = r at hp
    subst p
    have h := (mem_row.mp hy).2
    exact (mem_adjacent F).mpr ⟨(he h).2.1,h⟩
  rintro ⟨y,p,q⟩ hy ⟨z,p',q'⟩ hz heq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
  have he1 : p = r := (mem_filter.mp hy).2
  have he2 : p' = r := (mem_filter.mp hz).2
  rw [he1,he2]

def pairs (E : Edges α) (z : Pt α) : Finset (Pt α × Pt α) := (adjacent F E z).offDiag

omit [DecidableEq α] in
theorem pairs_sq (he : F.Respects E) (z : Pt α) :
    ((adjacent F E z).card : ℝ)^2 ≤ ((pairs F E z).card : ℝ) + F.N := by
  have h : (adjacent F E z).card^2 ≤ (pairs F E z).card + F.P.card := by
    rw [pairs,offDiag_card,sq]
    exact (Nat.sub_add_cancel (Nat.le_mul_self _)).symm.le.trans
      (Nat.add_le_add_left (adj_bound F he z) _)
  unfold Frame.N
  exact_mod_cast h

theorem pairs_lower (he : F.Respects E) (hN : 0 < F.N)
    (ht : 0 ≤ t) (u : α) (S : Finset α)
    (hu : t * F.N^2 ≤ (row E S u).card) :
    t^2 * F.N^3 ≤ (∑ r ∈ F.P, ((pairs F E (u,r)).card : ℝ)) + F.N^2 := by
  let D := fun r => ((adjacent F E (u,r)).card : ℝ)
  have hle : t * F.N^2 ≤ ∑ r ∈ F.P, D r := hu.trans
    (by dsimp [D]; exact_mod_cast row_le_adjacent F he u S)
  have hcs : (∑ r ∈ F.P, D r)^2 ≤ F.N * (∑ r ∈ F.P, (D r)^2) := by
    simpa [avg,mass,Frame.N] using avg_sq_le 1 F.P D
  apply le_of_mul_le_mul_left _ hN
  calc
    _ = (t * F.N^2)^2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hle 2
    _ ≤ _ := hcs
    _ ≤ F.N * (∑ r ∈ F.P, (((pairs F E (u,r)).card : ℝ) + F.N)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => pairs_sq F he _) hN.le
    _ = _ := by simp [sum_add_distrib, Frame.N, sq]

def pairPool : Finset (Pt α × Pt α) :=
  F.pool.biUnion (fun a => (F.window (1/5) (F.loc a)).image (Prod.mk a))

theorem pairPool_bound : (pairPool F).card ≤ Fintype.card α * F.P.card^2 := by
  have hw : Clusters.width (1/5) ≤ 1 := by
    unfold Clusters.width
    have h : ⌊2 * ((1:ℝ)/5)⌋₊ = 0 := Nat.floor_eq_zero.mpr (by norm_num)
    rw [h]
  apply (card_biUnion_le).trans
  calc
    _ ≤ ∑ _ ∈ F.pool, F.P.card := by
      refine sum_le_sum fun a _ => card_image_le.trans ((F.card_window _ _).trans ?_)
      simpa using Nat.mul_le_mul_right F.P.card hw
    _ = _ := by simp [sq,mul_assoc]

theorem pairs_subset (he : F.Respects E) (z : Pt α) : pairs F E z ⊆ pairPool F := by
  rintro ⟨a,b⟩ hab
  obtain ⟨ha,hb,_⟩ := mem_offDiag.mp hab
  obtain ⟨hpa,ha⟩ := (mem_adjacent F).mp ha
  obtain ⟨hpb,hb⟩ := (mem_adjacent F).mp hb
  refine mem_biUnion.mpr ⟨a,(F.mem_pool).mpr hpa,mem_image_of_mem (Prod.mk a)
    ((F.mem_window).mpr ⟨hpb,?_⟩)⟩
  apply (abs_sub_le _ (F.loc z) _).trans
  exact (add_le_add (F.symm (he hb).2.2).1 (he ha).2.2.1).trans (le_of_eq (by ring))

theorem common_cluster (he : F.Respects E) (hs : F.Small (1/10))
    (Z : Finset (Pt α)) (ab : Pt α × Pt α) :
    F.Cluster (F.grow (1/10)) (Z.filter fun z => ab ∈ pairs F E z) := by
  let S := Z.filter fun z => ab ∈ pairs F E z
  have rel (z) (hz : z ∈ S) := mem_offDiag.mp (mem_filter.mp hz).2
  refine ⟨fun z hz => (he ((mem_adjacent F).mp (rel z hz).1).2).1,?_⟩
  intro u hu v hv
  obtain ⟨ua,ub,hne⟩ := rel u hu
  obtain ⟨va,vb,_⟩ := rel v hv
  have hdiff : ab.1.2 ≠ ab.2.2 := fun h => hne (adj_unique F he ua ub h)
  have ha := he ((mem_adjacent F).mp ua).2
  have hb := he ((mem_adjacent F).mp ub).2
  have hc := he ((mem_adjacent F).mp va).2
  have hd := he ((mem_adjacent F).mp vb).2
  exact F.common (u := u) (v := v) (a := ab.1) (b := ab.2) hs (by norm_num)
    ha.1 hc.1 ha.2.1 hb.2.1 hdiff ha.2.2 hc.2.2 hb.2.2 hd.2.2

theorem rare_pairs (he : F.Respects E) (hs : F.Small (1/10))
    (hY : (Fintype.card α : ℝ) ≤ 2 * Y) (hσ : 0 ≤ σ)
    (Z : Finset (Pt α))
    (hz : ∀ z ∈ Z, ¬ F.reached z.2 (F.grow (1/10)) (σ*F.N) z.1) :
    ∑ z ∈ Z, ((pairs F E z).card : ℝ) ≤ 2 * σ * Y * F.N^3 := by
  have hN : 0 ≤ F.N := Nat.cast_nonneg _
  rw [sum_card_incidence Z (pairPool F) (pairs F E) (fun z _ => pairs_subset F he z)]
  calc
    _ ≤ ∑ _ ∈ pairPool F, σ*F.N := by
      refine sum_le_sum fun ab _ => ?_
      by_contra! h
      obtain ⟨z,hz'⟩ := card_pos.mp (Nat.cast_pos.mp ((mul_nonneg hσ hN).trans_lt h))
      exact hz z (mem_filter.mp hz').1 ⟨_,common_cluster F he hs Z ab,hz',h.le⟩
    _ = ((pairPool F).card : ℝ) * (σ * F.N) := by simp
    _ ≤ (2 * Y * F.N^2) * (σ * F.N) := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg hσ hN)
      exact (Nat.cast_le.mpr (pairPool_bound F)).trans
        (by push_cast; exact mul_le_mul_of_nonneg_right hY (sq_nonneg _))
    _ = _ := by ring

open scoped Classical

def seeds (U : Finset α) (σ : ℝ) (r : ℕ) : Finset α :=
  U.filter fun u => F.reached r (F.grow (1/10)) (σ*F.N) u

def available (U : Finset α) (σ Y : ℝ) : Finset ℕ :=
  F.P.filter fun r => 4 * σ * Y ≤ ((seeds F U σ r).card : ℝ)

omit [Fintype α] [DecidableEq α] in
theorem seeds_sum (U : Finset α) (σ : ℝ) :
    (( (U ×ˢ F.P).filter fun z => F.reached z.2 (F.grow (1/10)) (σ*F.N) z.1).card : ℝ) =
      ∑ r ∈ F.P, ((seeds F U σ r).card : ℝ) := by
  simp only [seeds,card_filter,sum_product,Nat.cast_sum]
  rw [sum_comm]

omit [Fintype α] [DecidableEq α] in
theorem seeds_upper (hY : 0 ≤ Y) (hu : (U.card : ℝ) ≤ 2*Y) (hσ : 0 ≤ σ) :
    ∑ r ∈ F.P, ((seeds F U σ r).card : ℝ) ≤
      2*Y*((available F U σ Y).card : ℝ) + 4*σ*Y*F.N := by
  let f := fun r => ((seeds F U σ r).card : ℝ)
  let s := available F U σ Y
  rw [← sum_filter_add_sum_filter_not F.P (fun r => r ∈ s) f]
  apply add_le_add
  · have hs : s ⊆ F.P := filter_subset _ _
    have h : (F.P.filter fun r => r ∈ s) = s := by
      ext r; simp [and_iff_right_of_imp (show r ∈ s → r ∈ F.P from fun hr => hs hr)]
    rw [h]
    exact (sum_le_sum (g := fun _ => 2*Y) (fun r _ =>
      (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans hu)).trans
        (le_of_eq (by simp [s,mul_comm]))
  · calc
      _ ≤ ∑ _ ∈ F.P.filter (fun r => r ∉ s), 4*σ*Y := by
        refine sum_le_sum fun r hr => ?_
        obtain ⟨hp,hn⟩ := mem_filter.mp hr
        exact le_of_not_ge (fun h => hn (mem_filter.mpr ⟨hp,h⟩))
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,mul_comm]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity)

theorem total_lower (he : F.Respects E) (hN : 0 < F.N)
    (hU : t*Y ≤ U.card) (hu : (U.card : ℝ) ≤ 2*Y) (ht : 0 ≤ t)
    (W : Finset α) (hdeg : ∀ u ∈ U, t * F.N^2 ≤ (row E W u).card) :
    t^3 * Y * F.N^3 ≤
      (∑ z ∈ U ×ˢ F.P, ((pairs F E z).card : ℝ)) + 2*Y*F.N^2 := by
  rw [sum_product]
  calc
    _ = t*Y * (t^2*F.N^3) := by ring
    _ ≤ (U.card : ℝ) * (t^2*F.N^3) := mul_le_mul_of_nonneg_right hU (by positivity)
    _ = ∑ _ ∈ U, t^2 * F.N^3 := by simp
    _ ≤ ∑ u ∈ U, ((∑ r ∈ F.P, ((pairs F E (u,r)).card : ℝ)) + F.N^2) :=
      sum_le_sum fun u h => pairs_lower F he hN ht u W (hdeg u h)
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hu (sq_nonneg _))

theorem total_upper (he : F.Respects E) (hs : F.Small (1/10))
    (hY : (Fintype.card α : ℝ) ≤ 2 * Y) (hσ : 0 ≤ σ) (U : Finset α) :
    ∑ z ∈ U ×ˢ F.P, ((pairs F E z).card : ℝ) ≤
      (2 * Y * ((available F U σ Y).card : ℝ) + 4 * σ * Y * F.N) * F.N^2 +
        2 * σ * Y * F.N^3 := by
  let good := fun z : Pt α => F.reached z.2 (F.grow (1/10)) (σ * F.N) z.1
  have hY0 : 0 ≤ Y := by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card α)]
  have hu : (U.card : ℝ) ≤ 2*Y := (Nat.cast_le.mpr (card_le_univ U)).trans hY
  rw [← sum_filter_add_sum_filter_not (U ×ˢ F.P) good]
  apply add_le_add _ (rare_pairs F he hs hY hσ _ (fun z hz => (mem_filter.mp hz).2))
  calc
    _ ≤ ∑ _ ∈ (U ×ˢ F.P).filter good, F.N^2 := by
      apply sum_le_sum
      intro z _
      have h : (pairs F E z).card ≤ F.P.card^2 := by
        rw [pairs,offDiag_card,sq]
        exact (Nat.sub_le _ _).trans (Nat.mul_le_mul (adj_bound F he _) (adj_bound F he _))
      unfold Frame.N
      exact_mod_cast h
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul, seeds_sum F]
      exact mul_le_mul_of_nonneg_right (seeds_upper F hY0 hu hσ) (sq_nonneg _)

/-- The labels from which one may start at at least 4σY vertices.
The loss t³/4 is measured against the current, already pruned, graph. -/
theorem many_starts (he : F.Respects E) (hs : F.Small (1/10))
    (hY : (Fintype.card α : ℝ) ≤ 2 * Y) (hY0 : 0 < Y)
    (hN : 0 < F.N) (hσ : 0 ≤ σ) (ht : 0 ≤ t) (hU : t*Y ≤ U.card)
    (W : Finset α) (hdeg : ∀ u ∈ U, t * F.N^2 ≤ (row E W u).card)
    (hsmall : 24 * σ ≤ t^3) (hlarge : 8 ≤ t^3 * F.N) :
    (t^3/4)*F.N ≤ ((available F U σ Y).card : ℝ) := by
  have hu : (U.card : ℝ) ≤ 2*Y := (Nat.cast_le.mpr (card_le_univ U)).trans hY
  have hlo := total_lower F he hN hU hu ht W hdeg
  have hhi := total_upper F he hs hY hσ U
  have h1 := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ Y * F.N^3 by positivity)
  have h2 := mul_le_mul_of_nonneg_right hlarge (show 0 ≤ Y * F.N^2 by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < Y * F.N^2 by positivity)
  linarith only [hlo,hhi,h1,h2]

end
end Chowla.Lift
end

-- Chowla.Lift.Centers
/-! # Local coordinates on the two ends of a labelled edge -/

noncomputable section

namespace Chowla.Lift

namespace Poly

variable {α : Type*} {E : Edges α} {X : α → ℝ} {P : Finset ℕ}
  {Y Q h m t : ℝ} {x y : α} {p q : ℕ}

theorem align (hp : Positions E X P Y Q) (he : (p,q) ∈ E x y) (hh : 0 < h) :
    |h*X x/q - h*X y/p| ≤ h/Q := by
  obtain ⟨h1,h2⟩ := hp.labels he
  have hQ := hp.qpos
  have hp0 := hQ.trans_le (hp.band _ h1).1
  have hq0 := hQ.trans_le (hp.band _ h2).1
  have hs : h*X x/q - h*X y/p = h / (p*q:ℝ) * (p * X x - q * X y) := by
    field_simp
  rw [hs,abs_mul,abs_of_pos (by positivity : 0 < h/(p*q:ℝ))]
  have hl : |p * X x - q * X y| ≤ Q := (hp.loc he).trans (by linarith)
  have hmul := mul_le_mul (hp.band _ h1).1 (hp.band _ h2).1 hQ.le hp0.le
  exact (mul_le_mul (div_le_div_of_nonneg_left hh.le (by positivity) hmul) hl
    (abs_nonneg _) (by positivity)).trans (le_of_eq (by field_simp))

theorem two_centers (hp : Positions E X P Y Q) (he : (p,q) ∈ E x y) (hh : 0 < h)
    (hm : |m - h*X x/q| ≤ h/Q) (ht : |t-m| ≤ h/Q) :
    |q*t - h*X x| ≤ 6*h ∧ |p*t - h*X y| ≤ 6*h := by
  obtain ⟨h1,h2⟩ := hp.labels he
  have hQ := hp.qpos
  have hdiv := div_pos hh hQ
  have hl := (abs_sub_le t m (h*X x/q)).trans (add_le_add ht hm)
  have hr := (abs_sub_le t (h*X x/q) (h*X y/p)).trans (add_le_add hl (align hp he hh))
  have aux (r : ℕ) (hr : r ∈ P) (u : ℝ) (hle : |t-h*u/r| ≤ 3*(h/Q)) :
      |r*t-h*u| ≤ 6*h := by
    have h0 := hQ.trans_le (hp.band _ hr).1
    rw [← mul_div_cancel₀ (h*u) h0.ne', ← mul_sub,abs_mul,abs_of_pos h0]
    exact (mul_le_mul (hp.band _ hr).2 hle (abs_nonneg _) (by positivity)).trans
      (le_of_eq (by field_simp; ring))
  exact ⟨aux q h2 _ (by linarith),aux p h1 _ (by linarith)⟩

end Poly
end Chowla.Lift
end

-- Chowla.Lift.PolyStatement
/-! # Polynomial phase comparison and the logarithmic conclusion -/

noncomputable section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

open Filter Chowla.PrimeTwist

variable {α : Type*}

/-- Edge polynomial before translation to the common integral center. -/
def edge (f : α → ℝ[X]) (x y : α) (p q : ℕ) : ℝ[X] :=
  (f x).comp (C (q:ℝ) * X) - (f y).comp (C (p:ℝ) * X)

/-- On each prescribed edge, one integral center works simultaneously
for all coefficients of positive order. -/
def Compatible (E : Edges α) (x : α → ℝ) (f : α → ℝ[X]) (k b : ℕ) (Q h L : ℝ) : Prop :=
  ∀ ⦃a b' p q⦄, (p,q) ∈ E a b' → ∃ m : ℤ, |(m:ℝ) - h*x a / q| ≤ h / Q ∧
    ∀ i : ℕ, 0 < i → i ≤ k →
      Near ((b:ℝ) * (taylor (m:ℝ) (edge f a b' p q)).coeff i) (L*(Q/h)^i)

def integerPart (R : ℤ[X]) : ℝ[X] := R.map (Int.castRingHom ℝ)

/-- One local decomposition, with an explicit Lipschitz bound. -/
def Local (p : ℝ[X]) (k b : ℕ) (z h T M : ℝ) : Prop :=
  ∃ (c : ℝ) (R : ℤ[X]) (F : ℝ → ℝ), R.natDegree ≤ k ∧
    (∀ t : ℝ, |t-z| ≤ h → p.eval t = c + (integerPart R).eval t / b +
      T * Real.log (t/z) + F t ∧ |F t| ≤ M) ∧
    ∀ u v : ℝ, |u-z| ≤ h → |v-z| ≤ h → |F v - F u| ≤ M * |v-u| / h

/-- The form with Lipschitz control on the original interval. -/
def LipschitzConclusion [Fintype α] (E : Edges α) (x : α → ℝ) (f : α → ℝ[X])
    (P : Finset ℕ) (k : ℕ) (Y h L M : ℝ) : Prop :=
  ∃ (S : Finset α) (b : ℕ) (T : ℝ), Y * (P.card:ℝ)^2 / M ≤ countEdges E S S ∧
    0 < b ∧ (b:ℝ) ≤ M ∧ |T| ≤ M * L * Y^(k+1) ∧
    ∀ a ∈ S, Local (f a) k b (h*x a) h T (M*L)

/-- Uniform over vertex sets, intervals, edge subcollections and polynomials. -/
def LipschitzTheorem (k D : ℕ) : Prop :=
  ∃ (A : ℝ) (L : ℕ) (a : ℝ), 1 ≤ A ∧ 0 < a ∧
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y →
      let P := dyadicPrimes Q
      ∀ {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
        {E : Edges α} {x : α → ℝ} {f : α → ℝ[X]} {h δ E₀ : ℝ} {b₀ : ℕ},
        Positions E x P Y Q → Balanced E → 1 ≤ E₀ → Q^5 * E₀ ≤ h →
        (P.card : ℝ)^(-a) ≤ δ → δ ≤ 1 →
        δ * (Fintype.card α : ℝ) * (P.card : ℝ)^2 ≤ countEdges E univ univ →
        0 < b₀ → (b₀:ℝ) ≤ 1/δ^D → (∀ i, (f i).natDegree ≤ k) →
        Compatible E x f k b₀ Q h E₀ →
        LipschitzConclusion E x f P k Y h E₀ (A/δ^L)

end Poly
end
end Chowla.Lift
end

-- Chowla.Lift.Arcs
/-! # Deleting a labelled exceptional set in both directions -/

noncomputable section

namespace Chowla.Lift

open Finset Chowla.Paths Chowla.Clusters
noncomputable section

variable {α : Type*} [DecidableEq α] {E : Edges α} {D : Finset (Arc α)}
  {p q : ℕ} {x y : α}

def flip (e : Arc α) : Arc α := (e.2.1,e.1,e.2.2.2,e.2.2.1)

/-- Symmetric deletion, retaining exactly the pairs which pass both tests. -/
def remove (E : Edges α) (D : Finset (Arc α)) : Edges α :=
  fun x y => (E x y).filter fun pq => (x,y,pq) ∉ D ∧ (y,x,pq.2,pq.1) ∉ D

@[simp] theorem mem_remove :
    (p,q) ∈ remove E D x y ↔ (p,q) ∈ E x y ∧ (x,y,p,q) ∉ D ∧ (y,x,q,p) ∉ D :=
  mem_filter

theorem remove_le (E : Edges α) (D : Finset (Arc α)) : remove E D ≤ E :=
  fun _ _ => filter_subset _ _

theorem Balanced.remove (h : Balanced E) (D : Finset (Arc α)) : Balanced (remove E D) := by
  intro x y p q hp
  obtain ⟨hh,h1,h2⟩ := mem_remove.mp hp
  exact mem_remove.mpr ⟨h hh,h2,h1⟩

variable [Fintype α]

def arcs (E : Edges α) : Finset (Arc α) :=
  univ.biUnion (fun x => (row E univ x).image (Prod.mk x))

@[simp] theorem mem_arcs : (x,y,p,q) ∈ arcs E ↔ (p,q) ∈ E x y := by
  simp [arcs]

theorem card_arcs (E : Edges α) : ((arcs E).card : ℝ) = countEdges E univ univ := by
  rw [arcs,card_biUnion,count_rows,Nat.cast_sum]
  · exact sum_congr rfl fun _ _ =>
      congrArg Nat.cast (card_image_of_injective _ (Prod.mk_right_injective _))
  intro i _ j _ hij
  refine disjoint_left.mpr ?_
  intro z hi hj
  obtain ⟨u,_,rfl⟩ := mem_image.mp hi
  obtain ⟨v,_,he⟩ := mem_image.mp hj
  exact hij (congrArg Prod.fst he.symm)

theorem remove_cost (E : Edges α) (D : Finset (Arc α)) :
    countEdges E univ univ - countEdges (remove E D) univ univ ≤ 2 * (D.card : ℝ) := by
  have hsub : arcs E ⊆ arcs (remove E D) ∪ (D ∪ D.image flip) := by
    rintro ⟨x,y,p,q⟩ hp
    by_cases h : (x,y,p,q) ∈ D
    · exact mem_union_right _ (mem_union_left _ h)
    by_cases h' : (y,x,q,p) ∈ D
    · exact mem_union_right _ (mem_union_right _ (mem_image_of_mem flip h'))
    exact mem_union_left _ (mem_arcs.mpr (mem_remove.mpr ⟨mem_arcs.mp hp,h,h'⟩))
  have hle := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add le_rfl ((card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le))))
  rw [← card_arcs,← card_arcs,sub_le_iff_le_add',two_mul]
  exact_mod_cast hle

theorem remove_edges {Y : ℝ} {P : Finset ℕ} (hY : 0 < Y) (hP : 0 < P.card)
    (E : Edges α) (D : Finset (Arc α)) :
    edges (1/Y) (kernel Y P E) univ univ -
      edges (1/Y) (kernel Y P (remove E D)) univ univ ≤
        2 * (D.card : ℝ) / (Y * (P.card : ℝ)^2) := by
  rw [kernel_edges hY,kernel_edges hY,← sub_div]
  exact div_le_div_of_nonneg_right (remove_cost E D) (by positivity)

end
end Chowla.Lift
end

-- Chowla.Lift.Average
/-! # Simultaneous averaging of the two edge losses and one vertex loss -/

noncomputable section

namespace Chowla.Lift

open Finset Chowla.Clusters
noncomputable section

variable {P A : Finset ℕ} {a N d Y θ w c : ℝ}

/-- One member of A simultaneously controls all three nonnegative functions. -/
theorem three_costs (f g h : ℕ → ℝ) (hA : A ⊆ P) (ha : 0 < a) (hn : 0 < N)
    (hs : a*N ≤ (A.card : ℝ))
    (h₀ : ∀ r, 0 ≤ f r ∧ 0 ≤ g r ∧ 0 ≤ h r)
    (hf : ∑ r ∈ P, f r ≤ d*N) (hg : ∑ r ∈ P, g r ≤ d*N) (hh : ∑ r ∈ P, h r ≤ d*N) :
    ∃ r ∈ A, f r ≤ 3*d/a ∧ g r ≤ 3*d/a ∧ h r ≤ 3*d/a := by
  let cost := fun r => f r + g r + h r
  have hnn : ∀ r, 0 ≤ cost r := fun r =>
    (add_nonneg) (add_nonneg (h₀ r).1 (h₀ r).2.1) (h₀ r).2.2
  have hex := card_pos.mp (Nat.cast_pos.mp ((mul_pos ha hn).trans_le hs))
  obtain ⟨r,hr,hmin⟩ := exists_min_image A cost hex
  have hbd : cost r ≤ 3*d/a := by
    rw [le_div_iff₀ ha]
    apply le_of_mul_le_mul_right _ hn
    calc
      _ = (a*N) * cost r := by ring
      _ ≤ (A.card : ℝ) * cost r := mul_le_mul_of_nonneg_right hs (hnn r)
      _ = ∑ _ ∈ A, cost r := by simp
      _ ≤ ∑ i ∈ A, cost i := sum_le_sum hmin
      _ ≤ ∑ i ∈ P, cost i := sum_le_sum_of_subset_of_nonneg hA fun i _ _ => hnn i
      _ ≤ _ := by unfold cost; rw [sum_add_distrib,sum_add_distrib]; linarith
  unfold cost at hbd
  obtain ⟨h1,h2,h3⟩ := h₀ r
  exact ⟨r,hr,by linarith,by linarith,by linarith⟩

theorem normalized_count (f : ℕ → ℝ) (hθ : 0 < θ) (hn : 0 < N)
    (hs : ∑ r ∈ P, f r ≤ c * θ * d * N^3) :
    ∑ r ∈ P, f r / (θ * N^2) ≤ (c*d)*N := by
  simp only [div_eq_mul_inv,← sum_mul]
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  exact hs.trans (le_of_eq (by ring))

variable {α : Type*} [Fintype α]

/-- Choose one available prime with simultaneous loss bounds. The same proof
works for a grouped collection of supply sets by changing c. -/
theorem choose_label (Ds Dw : ℕ → Finset (Arc α)) (B : ℕ → Finset α)
    (hA : A ⊆ P) (ha : 0 < a) (hn : 0 < N) (hθ : 0 < θ) (hw : 0 < w) (hc : 0 ≤ c)
    (hY : (Fintype.card α : ℝ) ≤ 2 * Y) (hs : a*N ≤ (A.card : ℝ))
    (hst : ∑ r ∈ P, ((Ds r).card : ℝ) ≤ c * θ * Fintype.card α * N^3)
    (hwk : ∑ r ∈ P, ((Dw r).card : ℝ) ≤ c * w * Fintype.card α * N^3)
    (hb : ∑ r ∈ P, ((B r).card : ℝ) ≤ c * w * Fintype.card α * N) :
    ∃ r ∈ A, 2 * ((Ds r).card : ℝ) ≤ (12*c*θ/a) * (Y*N^2) ∧
      2 * ((Dw r).card : ℝ) ≤ (12*c*w/a) * (Y*N^2) ∧
      2 * ((B r).card : ℝ) ≤ (12*c*w/a) * Y := by
  have hb' : ∑ r ∈ P, ((B r).card : ℝ) / w ≤ c * Fintype.card α * N := by
    simp only [div_eq_mul_inv,← sum_mul]
    rw [← div_eq_mul_inv, div_le_iff₀ hw]
    exact hb.trans (le_of_eq (by ring))
  obtain ⟨r,hr,h1,h2,h3⟩ := three_costs _ _ _ hA ha hn hs (fun _ => by
    exact ⟨by positivity,by positivity,by positivity⟩)
    (normalized_count _ hθ hn hst) (normalized_count _ hw hn hwk) hb'
  have hle : 3*(c*Fintype.card α)/a ≤ 6*c*Y/a :=
    div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY hc)
        (by norm_num : (0:ℝ) ≤ 3)).trans (le_of_eq (by ring))) ha.le
  have h1' := (div_le_iff₀ (mul_pos hθ (pow_pos hn 2))).mp (h1.trans hle)
  have h2' := (div_le_iff₀ (mul_pos hw (pow_pos hn 2))).mp (h2.trans hle)
  have h3' := (div_le_iff₀ hw).mp (h3.trans hle)
  refine ⟨r,hr,?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left h1' (by norm_num : (0:ℝ) ≤ 2)).trans (le_of_eq (by ring))
  · exact (mul_le_mul_of_nonneg_left h2' (by norm_num : (0:ℝ) ≤ 2)).trans (le_of_eq (by ring))
  · exact (mul_le_mul_of_nonneg_left h3' (by norm_num : (0:ℝ) ≤ 2)).trans (le_of_eq (by ring))

end
end Chowla.Lift
end

-- Chowla.Lift.Failures
/-! # Charging failures of cluster transport to useful points -/

noncomputable section

namespace Chowla.Lift

open Finset Chowla.Clusters Chowla.Clusters.Frame
open scoped Classical
noncomputable section

/-- Summation over all choices of prime label commutes with the bound for
the cardinality of a finite union. -/
theorem sum_biUnion_card {ι κ γ : Type*} [DecidableEq γ]
    (I : Finset ι) (J : Finset κ) (f : ι → κ → Finset γ) :
    ∑ i ∈ I, ((J.biUnion (f i)).card : ℝ) ≤ ∑ j ∈ J, ∑ i ∈ I, ((f i j).card : ℝ) := by
  rw [sum_comm (s := J)]
  exact sum_le_sum fun i _ => by exact_mod_cast card_biUnion_le

variable {α : Type*} [DecidableEq α] [Fintype α] {E : Edges α} {P : Finset ℕ}
  {ξ : ℝ} {r p q : ℕ} {x y : α} {S : Finset (Pt α)}

/-- Arcs failing the usefulness test in a fixed cluster at a fixed label pair. -/
def underused (E : Edges α) (S : Finset (Pt α)) (ξ : ℝ) (r : ℕ) (pq : ℕ × ℕ) :=
  if ((useful E pq.1 pq.2 S).card : ℝ) < ξ * S.card then
    (arcs E).filter (fun e => e.2.2 = pq ∧ (e.1,r) ∈ S)
  else ∅

@[simp] theorem mem_underused {u v : ℕ} :
    (x,y,p,q) ∈ underused E S ξ r (u,v) ↔
      ((useful E u v S).card : ℝ) < ξ*S.card ∧ (p,q) ∈ E x y ∧
      (p,q) = (u,v) ∧ (x,r) ∈ S := by
  unfold underused
  split <;> simp_all

/-- The arcs counted here are injectively determined by the useful source
point after fixing the two labels. -/
theorem underused_count (he : Labelling E P) (hξ : 0 ≤ ξ) (S : Finset (Pt α))
    (pq : ℕ × ℕ) :
    ∑ r ∈ P, ((underused E S ξ r pq).card : ℝ) ≤ ξ * S.card := by
  obtain ⟨p,q⟩ := pq
  by_cases h : ((useful E p q S).card : ℝ) < ξ * S.card
  · have hle (r) : (underused E S ξ r (p,q)).card ≤
        ((useful E p q S).filter fun a => a.2 = r).card := by
      apply card_le_card_of_injOn (fun e => (e.1,r))
      · rintro ⟨x,y,u,v⟩ ha
        obtain ⟨_,hp,heq,hx⟩ := mem_underused.mp ha
        rw [heq] at hp
        exact mem_filter.mpr ⟨mem_useful.mpr ⟨hx,y,hp⟩,rfl⟩
      rintro ⟨x,y,u,v⟩ ha ⟨x',y',u',v'⟩ hb heq
      have hxx : x = x' := (Prod.mk.inj heq).1
      subst x'
      obtain ⟨_,ha',heqa,_⟩ := mem_underused.mp ha
      obtain ⟨_,hb',heqb,_⟩ := mem_underused.mp hb
      rw [heqa] at ha' ⊢
      rw [heqb] at hb' ⊢
      rw [he.target ha' hb']
    have hsum := sum_le_sum (s := P) (fun r _ => hle r)
    rw [sum_card_fiberwise_eq_card_filter _ _ Prod.snd] at hsum
    exact (show ∑ r ∈ P, ((underused E S ξ r (p,q)).card : ℝ) ≤
      (useful E p q S).card by exact_mod_cast hsum.trans (card_filter_le _ _)).trans h.le
  · simp [underused,h,mul_nonneg hξ]

def failed (E : Edges α) (P : Finset ℕ) (K : Finset (Finset (Pt α))) (ξ : ℝ) (r : ℕ) :=
  K.biUnion fun S => (P ×ˢ P).biUnion (underused E S ξ r)

theorem useful_of_not_failed {K : Finset (Finset (Pt α))} (he : Labelling E P)
    (hpq : (p,q) ∈ E x y) (h : (x,y,p,q) ∉ failed E P K ξ r)
    (S : Finset (Pt α)) (hS : S ∈ K) (hx : (x,r) ∈ S) :
    ξ * S.card ≤ ((useful E p q S).card : ℝ) := by
  by_contra! hlt
  exact h (mem_biUnion.mpr ⟨S,hS,mem_biUnion.mpr ⟨(p,q),mem_product.mpr (he.labels hpq),
    mem_underused.mpr ⟨hlt,hpq,rfl,hx⟩⟩⟩)

theorem failed_count (he : Labelling E P) (hξ : 0 ≤ ξ)
    (K : Finset (Finset (Pt α)))
    (hk : (∑ S ∈ K, S.card) ≤ 3 * Fintype.card α * P.card) :
    ∑ r ∈ P, ((failed E P K ξ r).card : ℝ) ≤ 3 * ξ * Fintype.card α * (P.card : ℝ)^3 := by
  unfold failed
  apply (sum_biUnion_card P K _).trans
  calc
    _ ≤ ∑ S ∈ K, ∑ _ ∈ P ×ˢ P, ξ * S.card := by
      refine sum_le_sum fun S _ => (sum_biUnion_card P (P ×ˢ P) (underused E S ξ)).trans ?_
      exact sum_le_sum fun pq _ => underused_count he hξ S pq
    _ = ((P.card : ℝ)^2 * ξ) * (↑(∑ S ∈ K, S.card) : ℝ) := by
      simp only [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul,Nat.cast_sum,← mul_sum]
      ring
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) (by positivity)).trans
      push_cast
      exact le_of_eq (by ring)

end
end Chowla.Lift
end

-- Chowla.Lift.Output
/-! # A common polynomial denominator and a logarithmic approximation -/

noncomputable section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

variable {α : Type*} {E : Edges α} {x : α → ℝ} {f : α → ℝ[X]}
  {P : Finset ℕ} {k b : ℕ} {S V : Finset α} {Y h T M M' L : ℝ}

def Approx (p : ℝ[X]) (k b : ℕ) (z h T K : ℝ) : Prop :=
  ∃ (c : ℝ) (R : ℤ[X]), R.natDegree ≤ k ∧
    ∀ t : ℝ, |t-z| ≤ h →
      |p.eval t - (c + (integerPart R).eval t / b + T * Real.log (t/z))| ≤ K

/-- The input L bounds the edge error. M measures the accumulated losses. -/
def Result (E : Edges α) (x : α → ℝ) (f : α → ℝ[X]) (P : Finset ℕ)
    (k : ℕ) (Y h L M : ℝ) : Prop :=
  ∃ (S : Finset α) (b : ℕ) (T : ℝ), Y * (P.card:ℝ)^2 / M ≤ countEdges E S S ∧
    0 < b ∧ (b:ℝ) ≤ M ∧ |T| ≤ M * L * Y^(k+1) ∧
    ∀ a ∈ S, Approx (f a) k b (h*x a) h T (M*L)

theorem Result.mono (hr : Result E x f P k Y h L M) (hy : 0 < Y)
    (hl : 0 < L) (hm : 0 < M) (hle : M ≤ M') : Result E x f P k Y h L M' := by
  obtain ⟨S,b,T,hc,hb,hb',ht,hf⟩ := hr
  refine ⟨S,b,T,(div_le_div_of_nonneg_left (by positivity) hm hle).trans hc,hb,
    hb'.trans hle,ht.trans ?_,?_⟩
  · gcongr
  intro a ha
  obtain ⟨c,R,hR,h⟩ := hf a ha
  exact ⟨c,R,hR,fun t ht => (h t ht).trans (mul_le_mul_of_nonneg_right hle hl.le)⟩

theorem count_induced [DecidableEq α] (E : Edges α) (S V : Finset α) :
    countEdges (induced E S) V V = countEdges E (V ∩ S) (V ∩ S) := by
  have hx : V ∩ S = V.filter fun z => z ∈ S := by ext z; simp
  rw [countEdges,countEdges,hx]
  congr 1
  rw [sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : x ∈ S
  · rw [sum_filter,ite_eq_left h]
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : y ∈ S <;> simp [induced,h,hy]
  simp [induced,h]

theorem count_mono {S' V' : Finset α} (E : Edges α) (hs : S ⊆ S') (hv : V ⊆ V') :
    countEdges E S V ≤ countEdges E S' V' := by
  unfold countEdges
  apply Nat.cast_le.mpr
  exact (sum_le_sum (fun x _ => sum_le_sum_of_subset hv)).trans
    (sum_le_sum_of_subset hs)

theorem next_density [Fintype α] [DecidableEq α]
    (hsize : (Fintype.card α : ℝ) ≤ 2 * Y) (hm : 0 < M)
    (hedge : Y * (P.card : ℝ)^2 / M ≤ countEdges E S S) :
    (1/(2*M)) * (Fintype.card α : ℝ) * (P.card : ℝ)^2 ≤
      countEdges (induced E S) univ univ := by
  rw [count_induced,univ_inter]
  apply le_trans _ hedge
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsize (by positivity : 0 ≤ 1/(2*M)))
    (sq_nonneg _)).trans (le_of_eq (by field_simp))

end Poly
end
end Chowla.Lift
end

-- Chowla.Lift.Clear
/-! # Clearing a common denominator before degree descent -/

noncomputable section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

variable {α : Type*} {f : α → ℝ[X]} {E : Edges α} {x : α → ℝ}
  {Y Q h L M T δ : ℝ} {P : Finset ℕ} {k b b₀ : ℕ}

def clear (b : ℕ) (f : α → ℝ[X]) := fun a => C (b:ℝ) * f a

theorem clear_degree (hf : ∀ r, (f r).natDegree ≤ k) (b : ℕ) :
    ∀ r, (clear b f r).natDegree ≤ k :=
  fun r => (natDegree_C_mul_le _ _).trans (hf r)

theorem clear_input (hc : Compatible E x f k b₀ Q h L) :
    Compatible E x (clear b₀ f) k 1 Q h L := by
  intro a l p q he
  obtain ⟨m,hm,hcoeff⟩ := hc he
  refine ⟨m,hm,?_⟩
  intro i hi hik
  have h : edge (clear b₀ f) a l p q = C (b₀:ℝ) * edge f a l p q := by
    rw [edge,edge,clear,clear,C_mul_comp,C_mul_comp,mul_sub]
  rw [h,taylor_mul,taylor_C,coeff_C_mul,Nat.cast_one,one_mul]
  exact hcoeff i hi hik

theorem clear_output (hb : 0 < b₀) (hy : 0 < Y) (hl : 0 < L) (hm : 0 < M)
    (hr : Result E x (clear b₀ f) P k Y h L M) :
    Result E x f P k Y h L (M*b₀) := by
  obtain ⟨S,b,T,hedge,hb',hle,ht,hf⟩ := hr
  have hnn : |(b₀:ℝ)| = (b₀:ℝ) := abs_of_nonneg (Nat.cast_nonneg b₀)
  have hb1 : (1:ℝ) ≤ b₀ := by exact_mod_cast hb
  have hle' := le_mul_of_one_le_right hm.le hb1
  refine ⟨S,b*b₀,T/b₀,(div_le_div_of_nonneg_left (by positivity) hm hle').trans hedge,
    Nat.mul_pos hb' hb,?_,?_,?_⟩
  · rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)
  · rw [abs_div,hnn]
    exact ((div_le_self (abs_nonneg _) hb1).trans ht).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle' hl.le) (by positivity))
  intro a ha
  obtain ⟨c,R,hR,herr⟩ := hf a ha
  refine ⟨c/b₀,R,hR,?_⟩
  intro t ht'
  specialize herr t ht'
  rw [clear,eval_mul,eval_C] at herr
  rw [Nat.cast_mul,show (f a).eval t -
      (c/b₀+(integerPart R).eval t/((b:ℝ)*b₀)+T/b₀*Real.log (t/(h*x a))) =
      (b₀*(f a).eval t-(c+(integerPart R).eval t/b+T*Real.log (t/(h*x a))))/b₀ by
        field_simp,abs_div,hnn]
  exact ((div_le_self (abs_nonneg _) hb1).trans herr).trans
    (mul_le_mul_of_nonneg_right hle' hl.le)

end Poly
end
end Chowla.Lift
end

-- Chowla.Lift.Interpolate
/-! # Interpolation on arbitrary real intervals -/

noncomputable section

namespace Chowla.Lift

open Polynomial Finset Chowla.PrimeTwist.Spectrum
noncomputable section
namespace Poly

/-- A single interpolation constant for all coefficients of order ≤ d. -/
def interpolation (d : ℕ) : ℝ :=
  1 + ∑ i ∈ range (d+1), rowWeight d i * ((d:ℝ)+1)^i

theorem interpolation_ge (d : ℕ) : 1 ≤ interpolation d :=
  le_add_of_nonneg_right (sum_nonneg fun i _ =>
    mul_nonneg (rowWeight_nonneg _ _) (by positivity))

theorem row_le {d i : ℕ} (hi : i ≤ d) :
    rowWeight d i * ((d:ℝ)+1)^i ≤ interpolation d := by
  refine (single_le_sum (f := fun i => rowWeight d i * ((d:ℝ)+1)^i)
    (fun j _ => mul_nonneg (rowWeight_nonneg _ _) (by positivity))
    (mem_range.mpr (Nat.lt_succ_of_le hi))).trans ?_
  exact le_add_of_nonneg_left zero_le_one

variable {p : ℝ[X]} {d i : ℕ} {c R K : ℝ}

theorem dilation_degree (p : ℝ[X]) (s : ℝ) : (p.comp (C s * X)).natDegree ≤ p.natDegree := by
  apply natDegree_comp_le.trans
  exact (Nat.mul_le_mul_left _ (natDegree_C_mul_le _ _)).trans (by simp)

theorem translated_bound (hd : p.natDegree ≤ d) (hR : 0 < R)
    (h : ∀ t : ℝ, |t-c| ≤ R → |p.eval t| ≤ K) (hi : i ≤ d) :
    |(taylor c p).coeff i| * R^i ≤ interpolation d * K := by
  let s := R / (d+1 : ℝ)
  have hs : 0 < s := by unfold s; positivity
  let q := (taylor c p).comp (C s * X)
  have hq : q.natDegree ≤ d := (dilation_degree _ _).trans (by rwa [natDegree_taylor])
  have hK : 0 ≤ K := (abs_nonneg _).trans (h c (by simpa using hR.le))
  have hval (j : ℕ) (hj : j ∈ range (d+1)) : |q.eval (j : ℝ)| ≤ K := by
    rw [show q = _ from rfl, eval_comp,eval_mul,eval_C,eval_X,taylor_eval]
    apply h
    rw [add_sub_cancel_right,abs_of_nonneg (by positivity : 0 ≤ s*(j:ℝ)),mul_comm]
    have hj' : (j:ℝ) ≤ d+1 := by exact_mod_cast (mem_range.mp hj).le
    exact (mul_le_mul_of_nonneg_right hj' hs.le).trans
      (le_of_eq (mul_div_cancel₀ _ (by positivity : (d:ℝ)+1 ≠ 0)))
  have hcoef := interpolate_coeff hq hval i
  unfold q at hcoef
  rw [comp_C_mul_X_coeff,abs_mul,abs_of_pos (pow_pos hs _)] at hcoef
  calc
    _ = |(taylor c p).coeff i| * s^i * ((d:ℝ)+1)^i := by
      rw [mul_assoc,← mul_pow,show s*((d:ℝ)+1) = R from div_mul_cancel₀ _ (by positivity)]
    _ ≤ rowWeight d i * K * ((d:ℝ)+1)^i := mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ ≤ _ := by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (row_le hi) hK

theorem top_bound (hd : p.natDegree ≤ d) (hR : 0 < R)
    (h : ∀ t : ℝ, |t-c| ≤ R → |p.eval t| ≤ K) :
    |p.coeff d| * R^d ≤ interpolation d * K := by
  simpa only [shift_top hd] using translated_bound hd hR h (i := d) le_rfl

end Poly
end
end Chowla.Lift
end

-- Chowla.Lift.EdgePoly
/-! # Edge bounds for leading coefficients and local logarithms -/

noncomputable section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

variable {α : Type*} {E : Edges α} {x : α → ℝ} {f g : α → ℝ[X]}
  {P : Finset ℕ} {k b p q i : ℕ} {a l : α} {m t y h Y Q L K T : ℝ}

theorem edge_degree (hf : ∀ r, (f r).natDegree ≤ k) (a l : α) (p q : ℕ) :
    (edge f a l p q).natDegree ≤ k :=
  (natDegree_sub_le _ _).trans (max_le ((dilation_degree _ _).trans (hf a))
    ((dilation_degree _ _).trans (hf l)))

theorem edge_eval (f : α → ℝ[X]) (a l : α) (p q : ℕ) (t : ℝ) :
    (edge f a l p q).eval t = (f a).eval (q*t) - (f l).eval (p*t) := by
  simp [edge]

theorem top_phase (hk : 0 < k) (hf : ∀ r, (f r).natDegree ≤ k)
    (hc : Compatible E x f k 1 Q h L) :
    Phase E (fun r => (f r).coeff k) k (L * (Q/h)^k) := by
  intro a l p q he
  obtain ⟨m,_,hm⟩ := hc he
  have h1 := hm k hk le_rfl
  rw [Nat.cast_one,one_mul,Chowla.PrimeTwist.Spectrum.shift_top (edge_degree hf _ _ _ _),
    edge,coeff_sub,comp_C_mul_X_coeff,comp_C_mul_X_coeff,
    mul_comm _ ((q:ℝ)^k),mul_comm _ ((p:ℝ)^k)] at h1
  exact h1

theorem dilated_logs (hp : Positions E x P Y Q) (he : (p,q) ∈ E a l)
    (hy : 12 ≤ Y) (hh : 0 < h) (ht : |q*t-h*x a| ≤ 6*h) :
    Real.log (q*t/(h*x a)) - Real.log (p*t/(h*x l)) =
      Real.log (q*x l/(p*x a)) := by
  have ha := hp.xpos a
  have hl := hp.xpos l
  have hq := hp.qpos.trans_le (hp.band _ (hp.labels he).2).1
  have hr := hp.qpos.trans_le (hp.band _ (hp.labels he).1).1
  have ht' : 0 < t := by
    have h1 : 12 ≤ x a := hy.trans (hp.scale a).1
    have h2 := (abs_le.mp ht).1
    have h3 : 0 < q*t := by nlinarith
    exact pos_of_mul_pos_right h3 hq.le
  rw [← Real.log_div (by positivity) (by positivity)]
  congr 1
  field_simp

/-- If each correction agrees locally with a common multiple of log, its edge
has tiny positive coefficients about any allowed integral center. -/
theorem error_edge (hp : Positions E x P Y Q) (he : (p,q) ∈ E a l)
    (hy : 12 ≤ Y) (hh : 0 < h)
    (hg : ∀ r, (g r).natDegree ≤ k)
    (ha : ∀ t : ℝ, |t-h*x a| ≤ 6*h → |(g a).eval t - T * Real.log (t/(h*x a))| ≤ K)
    (hl : ∀ t : ℝ, |t-h*x l| ≤ 6*h → |(g l).eval t - T * Real.log (t/(h*x l))| ≤ K)
    (hm : |m-h*x a/q| ≤ h/Q) (hi : 0 < i) (hik : i ≤ k) :
    |(taylor m (edge g a l p q)).coeff i| ≤ (interpolation k * (2*K)) * (Q/h)^i := by
  let c := T * Real.log (q*x l/(p*x a))
  let r := edge g a l p q - C c
  have hd : r.natDegree ≤ k :=
    (natDegree_sub_le _ _).trans (max_le (edge_degree hg _ _ _ _) (by simp))
  have hr (t : ℝ) (ht : |t-m| ≤ h/Q) : |r.eval t| ≤ 2*K := by
    obtain ⟨h1,h2⟩ := two_centers hp he hh hm ht
    have hc : c = T*Real.log (q*t/(h*x a)) - T*Real.log (p*t/(h*x l)) := by
      rw [← mul_sub,dilated_logs hp he hy hh h1]
    rw [show r = _ from rfl,eval_sub,eval_C,edge_eval,hc,sub_sub_sub_comm]
    exact (abs_sub _ _).trans ((add_le_add (ha _ h1) (hl _ h2)).trans_eq (two_mul _).symm)
  have hQ := hp.qpos
  have hval := translated_bound hd (div_pos hh hQ) hr hik
  unfold r at hval
  rw [map_sub,taylor_C,coeff_sub,coeff_C,ite_eq_right hi.ne',sub_zero] at hval
  rw [show (Q/h)^i = ((h/Q)^i)⁻¹ by rw [← inv_pow,inv_div], ← div_eq_mul_inv]
  exact (le_div_iff₀ (by positivity)).mpr hval

end Poly
end
end Chowla.Lift
end

-- Chowla.Lift.Rigidity
/-! # Rigidity of an integral polynomial on a long interval -/

noncomputable section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

variable {p : ℝ[X]} {d i : ℕ} {c R K B : ℝ}

/-- If B^i clears each coefficient of positive order i, a bounded polynomial
on an interval of length much larger than BK is constant. -/
theorem const_of_clear (hd : p.natDegree ≤ d) (hB : 0 < B)
    (hc : ∀ i, 0 < i → i ≤ d → ∃ z : ℤ, p.coeff i * B^i = z)
    (h : ∀ t : ℝ, |t-c| ≤ R → |p.eval t| ≤ K)
    (hr : B * max 1 (interpolation d * K) < R) : p.natDegree = 0 := by
  have hr' := (lt_div_iff₀' hB).mpr hr
  have h1 := (le_max_left _ _).trans_lt hr'
  have hR := (mul_pos hB (zero_lt_one.trans_le (le_max_left _ _))).trans hr
  by_contra hne
  have hp : p ≠ 0 := by
    rintro rfl
    exact hne natDegree_zero
  have hn : 1 ≤ p.natDegree := Nat.pos_of_ne_zero hne
  obtain ⟨z,hz⟩ := hc p.natDegree hn hd
  have hz0 : z ≠ 0 := by
    intro he
    rw [he,Int.cast_zero] at hz
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hp) (pow_ne_zero _ hB.ne') hz
  have hz1 : (1:ℝ) ≤ |(z:ℝ)| := by
    have h1 : (1:ℤ) ≤ |z| := by simpa using Int.add_one_le_of_lt (abs_pos.mpr hz0)
    exact_mod_cast h1
  rw [← hz,abs_mul,abs_of_pos (pow_pos hB _)] at hz1
  have hu := translated_bound hd hR h hd
  rw [coeff_taylor_natDegree, ← coeff_natDegree] at hu
  have hlt := (le_max_right _ _).trans_lt hr'
  exact hlt.not_ge (calc
    R/B ≤ (R/B)^p.natDegree := by
      simpa only [pow_one] using pow_le_pow_right₀ h1.le hn
    _ ≤ |p.coeff p.natDegree| * B^p.natDegree * (R/B)^p.natDegree :=
      le_mul_of_one_le_left (by positivity) hz1
    _ = |p.coeff p.natDegree| * R^p.natDegree := by rw [div_pow]; field_simp
    _ ≤ _ := hu)

theorem pos_coeff_zero (hd : p.natDegree ≤ d) (hB : 0 < B)
    (hc : ∀ i, 0 < i → i ≤ d → ∃ z : ℤ, p.coeff i * B^i = z)
    (h : ∀ t : ℝ, |t-c| ≤ R → |p.eval t| ≤ K)
    (hr : B * max 1 (interpolation d * K) < R) (hi : 0 < i) :
    p.coeff i = 0 :=
  coeff_eq_zero_of_natDegree_lt ((const_of_clear hd hB hc h hr).trans_lt hi)

end Poly
end
end Chowla.Lift
end

-- Chowla.Lift.Reduce
/-! # Exact removal of a rational leading term -/

noncomputable section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

variable {α : Type*} {f g : α → ℝ[X]} {a : α → ℤ} {k b p q i : ℕ}
  {u v : α} {m : ℤ} {S : Finset α}

def mono (k : ℕ) (z : ℤ) : ℤ[X] := C z * X^k

theorem mono_degree (k : ℕ) (z : ℤ) : (mono k z).natDegree ≤ k :=
  (natDegree_C_mul_le _ _).trans (by simp)

@[simp] theorem integer_mono (k : ℕ) (z : ℤ) :
    integerPart (mono k z) = C (z:ℝ) * X^k := by
  simp [integerPart,mono]

@[simp] theorem eval_mono (k : ℕ) (z : ℤ) (t : ℝ) :
    (integerPart (mono k z)).eval t = (z:ℝ) * t^k := by simp

theorem integer_comp (R : ℤ[X]) (q : ℕ) :
    integerPart (R.comp (C (q:ℤ)*X)) = (integerPart R).comp (C (q:ℝ) * X) := by
  simp [integerPart,map_comp]

theorem integer_taylor (R : ℤ[X]) (m : ℤ) (i : ℕ) :
    (taylor (m:ℝ) (integerPart R)).coeff i = ((taylor m R).coeff i : ℝ) := by
  have h := coeff_map (p := taylor m R) (Int.castRingHom ℝ) i
  simpa [integerPart,map_taylor] using h

theorem integral_edge (R : α → ℤ[X]) (u v : α) (p q : ℕ) (m : ℤ) (i : ℕ) :
    Near ((taylor (m:ℝ) (edge (fun x => integerPart (R x)) u v p q)).coeff i) 0 := by
  rw [edge,← integer_comp,← integer_comp,map_sub,coeff_sub,integer_taylor,integer_taylor]
  exact Near.of_eq ((taylor m ((R u).comp (C (q:ℤ) * X))).coeff i -
    (taylor m ((R v).comp (C (p:ℤ) * X))).coeff i) (by push_cast; rfl)

/-- Lower-degree polynomial after clearing the common denominator. -/
def reduced [DecidableEq α] (S : Finset α) (k b : ℕ)
    (f g : α → ℝ[X]) (a : α → ℤ) (u : α) :=
  if u ∈ S then C (b:ℝ) * (f u - g u) - integerPart (mono k (a u)) else 0

variable [DecidableEq α]

theorem reduced_degree (hf : ∀ u, (f u).natDegree ≤ k+1)
    (hg : ∀ u, (g u).natDegree ≤ k+1)
    (ht : ∀ u ∈ S, (b:ℝ)*((f u).coeff (k+1) - (g u).coeff (k+1)) = a u) (u : α) :
    (reduced S (k+1) b f g a u).natDegree ≤ k := by
  unfold reduced
  split
  · rename_i hu
    rw [integer_mono]
    have hdeg := (natDegree_sub_le _ _).trans (max_le
      ((natDegree_C_mul_le (b:ℝ) _).trans ((natDegree_sub_le _ _).trans
        (max_le (hf u) (hg u))))
      ((natDegree_C_mul_le (a u:ℝ) (X^(k+1))).trans (by simp)))
    exact natDegree_le_pred hdeg (by simp [ht u hu])
  · simp

theorem reduced_edge (hu : u ∈ S) (hv : v ∈ S) (p q k b : ℕ)
    (f g : α → ℝ[X]) (a : α → ℤ) :
    edge (reduced S k b f g a) u v p q =
      C (b:ℝ) * (edge f u v p q - edge g u v p q) -
        edge (fun r => integerPart (mono k (a r))) u v p q := by
  simp only [edge,reduced,ite_eq_left hu,ite_eq_left hv,sub_comp,C_mul_comp]
  ring

theorem reduced_near {L M : ℝ} (hu : u ∈ S) (hv : v ∈ S) (k b : ℕ) (a : α → ℤ)
    (hf : Near ((taylor (m:ℝ) (edge f u v p q)).coeff i) L)
    (hg : |(taylor (m:ℝ) (edge g u v p q)).coeff i| ≤ M) :
    Near ((taylor (m:ℝ) (edge (reduced S k b f g a) u v p q)).coeff i) (b*(L+M)) := by
  have hr := integral_edge (fun r => mono k (a r)) u v p q m i
  have h := ((hf.sub (Near.of_abs hg)).nat_mul b).sub hr
  rw [reduced_edge hu hv, map_sub,taylor_mul,taylor_C,map_sub,coeff_sub,coeff_C_mul,coeff_sub]
  rwa [add_zero] at h

theorem reduced_eval (hu : u ∈ S) (k b : ℕ) (f g : α → ℝ[X]) (a : α → ℤ) (t : ℝ) :
    (reduced S k b f g a u).eval t =
      b * ((f u).eval t - (g u).eval t) - (a u:ℝ) * t^k := by
  simp [reduced,hu]

end Poly
end
end Chowla.Lift
end

-- Chowla.Lift.Correction
/-! # Logarithmic and monomial corrections for the leading coefficient -/

noncomputable section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

variable {d : ℕ} {h x Y B L τ T e z t : ℝ}

def drift (d : ℕ) (τ h : ℝ) := (-1:ℝ)^d * (d+1:ℝ) * τ * h^(d+1)

def correction (k : ℕ) (z T e : ℝ) : ℝ[X] :=
  C T * jet z k + C e * (X - C z)^k

theorem correction_degree (k : ℕ) (z T e : ℝ) :
    (correction k z T e).natDegree ≤ k := by
  apply (natDegree_add_le _ _).trans
  exact max_le ((natDegree_C_mul_le _ _).trans (jet_degree _ _))
    ((natDegree_C_mul_le _ _).trans (by simp [natDegree_pow]))

theorem correction_top (d : ℕ) (τ e : ℝ) (hh : 0 < h) (hx : 0 < x) :
    (correction (d+1) (h*x) (drift d τ h) e).coeff (d+1) = τ / x^(d+1) + e := by
  have hm := ((monic_X_sub_C (h*x)).pow (d+1)).coeff_natDegree
  rw [natDegree_pow,natDegree_X_sub_C,mul_one] at hm
  rw [correction,coeff_add,coeff_C_mul,jet_top,coeff_C_mul,hm,mul_one]
  congr 1
  unfold drift
  rw [mul_pow]
  have hsign : ((-1:ℝ)^d)^2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  field_simp
  linear_combination τ * hsign

theorem drift_bound (hh : 0 < h)
    (ht : |τ| ≤ B * Y^((d+1)+1) * (L/h^(d+1))) :
    |drift d τ h| ≤ (d+1:ℝ) * B * L * Y^((d+1)+1) := by
  unfold drift
  rw [abs_mul,abs_mul,abs_mul,abs_pow,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_nonneg (by positivity : 0 ≤ (d:ℝ)+1),abs_of_pos hh]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht
    (by positivity : 0 ≤ (d:ℝ)+1)) (pow_pos hh _).le).trans (le_of_eq (by field_simp))

theorem relative_shift {s : ℝ} (hh : 0 < h) (hy : 0 < Y)
    (hx : Y ≤ x) (hs : 0 ≤ s) (ht : |t-h*x| ≤ s*h) :
    |(t-h*x)/(h*x)| ≤ s/Y := by
  have hx0 := hy.trans_le hx
  rw [abs_div,abs_of_pos (mul_pos hh hx0)]
  calc
    _ ≤ s*h / (h*Y) := by gcongr
    _ = _ := by field_simp

theorem scaled_log_error {s : ℝ} (d : ℕ) (hh : 0 < h) (hy : 0 < Y)
    (hx : Y ≤ x) (hs : 0 ≤ s) (hs' : 2*s ≤ Y)
    (hB : 0 ≤ B) (hT : |T| ≤ B * Y^(d+1)) (ht : |t-h*x| ≤ s*h) :
    |T * (jet (h*x) d).eval t - T * Real.log (t/(h*x))| ≤ 2 * B * s^(d+1) := by
  have hz := mul_pos hh (hy.trans_le hx)
  have hr := relative_shift hh hy hx hs ht
  have hr' : s/Y ≤ 1/2 := (div_le_iff₀ hy).mpr (by linarith)
  rw [← mul_sub,abs_mul]
  calc
    _ ≤ (B * Y^(d+1)) * (2 * |(t-h*x)/(h*x)|^(d+1)) :=
      mul_le_mul hT (jet_error hz d (hr.trans hr')) (abs_nonneg _) (by positivity)
    _ ≤ (B * Y^(d+1)) * (2 * (s/Y)^(d+1)) := by gcongr
    _ = _ := by rw [div_pow]; field_simp

def localCost (d : ℕ) : ℝ := 2 * (d:ℝ) * 6^(d+1) + 6^d

theorem localCost_pos (d : ℕ) : 0 < localCost d := by unfold localCost; positivity

theorem correction_bound (hh : 0 < h) (hy : 12 ≤ Y) (hx : Y ≤ x)
    (hB : 0 < B) (hL : 0 < L)
    (hT : |T| ≤ (d:ℝ) * B * L * Y^(d+1)) (he : |e| ≤ B * (L/h^d))
    (ht : |t-h*x| ≤ 6*h) :
    |(correction d (h*x) T e).eval t - T * Real.log (t/(h*x))| ≤ localCost d * B * L := by
  rw [correction,eval_add,eval_mul,eval_C,eval_mul,eval_C,eval_pow,eval_sub,eval_X,eval_C,
    (add_sub_right_comm)]
  apply (abs_add_le _ _).trans
  have h1 := scaled_log_error d hh (by linarith : 0 < Y) hx (by norm_num : (0:ℝ) ≤ 6)
    (by linarith) (by positivity) hT ht
  rw [abs_mul e,abs_pow]
  apply (add_le_add h1 (mul_le_mul he (pow_le_pow_left₀ (abs_nonneg _) ht d)
    (by positivity) (by positivity))).trans
  unfold localCost
  exact le_of_eq (by rw [mul_pow]; field_simp)

end Poly
end
end Chowla.Lift
end

-- Chowla.Lift.Enlargement
/-! # All derivatives of logarithmic polynomial remainders on larger intervals -/

noncomputable section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

section

open Filter Topology

def deviation (p : ℝ[X]) (T z s : ℝ) := p.eval s - T * Real.log (s/z)

def formal (p : ℝ[X]) (T : ℝ) (n : ℕ) (s : ℝ) :=
  (derivative^[n+1] p).eval s - T * ((-1:ℝ)^n * n.factorial / s^(n+1))

variable {s z : ℝ}

theorem deviation_first (p : ℝ[X]) (T : ℝ) (hz : 0 < z) (hs : 0 < s) :
    HasDerivAt (deviation p T z) (formal p T 0 s) s := by
  have hlog : HasDerivAt (fun u => Real.log (u/z)) (1/s) s := by
    convert ((hasDerivAt_id' s).div_const z).log (div_pos hs hz).ne' using 1
    field_simp
  simpa only [deviation,formal,Nat.zero_add,Function.iterate_one,pow_zero,Nat.factorial_zero,Nat.cast_one,
    one_mul,pow_one] using! ((p.hasDerivAt s).sub (hlog.const_mul T))

theorem formal_next (p : ℝ[X]) (T : ℝ) (n : ℕ) (hs : 0 < s) :
    HasDerivAt (formal p T n) (formal p T (n+1) s) s := by
  have hpow :
      HasDerivAt (fun u : ℝ => (-1:ℝ)^n * n.factorial / u^(n+1))
        ((-1:ℝ)^(n+1) * (n+1).factorial / s^((n+1)+1)) s := by
    convert (hasDerivAt_const s ((-1:ℝ)^n * n.factorial)).fun_div
      ((hasDerivAt_id' s).pow (n+1)) (pow_ne_zero _ hs.ne') using 1
    simp only [Pi.pow_apply,Nat.cast_succ,Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul,pow_succ,
      zero_mul,zero_sub,mul_one]
    field_simp
  have h := ((derivative^[n+1] p).hasDerivAt s).sub (hpow.const_mul T)
  unfold formal
  rw [Function.iterate_succ_apply' derivative (n+1)]
  exact h

theorem deviation_iterate (p : ℝ[X]) (T : ℝ) (n : ℕ) (hz : 0 < z) (hs : 0 < s) :
    iteratedDeriv (n+1) (deviation p T z) s = formal p T n s := by
  induction n generalizing s with
  | zero =>
    rw [iteratedDeriv_succ,iteratedDeriv_zero]
    exact (deviation_first p T hz hs).deriv
  | succ n ih =>
    have he : iteratedDeriv (n+1) (deviation p T z) =ᶠ[𝓝 s] formal p T n := by
      filter_upwards [lt_mem_nhds hs] with t ht
      exact ih ht
    rw [iteratedDeriv_succ,he.deriv_eq]
    exact (formal_next p T n hs).deriv

theorem eval_formal (p : ℝ[X]) (n : ℕ) (s : ℝ) :
    (derivative^[n] p).eval s = n.factorial * (taylor s p).coeff n := by
  rw [← factorial_smul_hasseDeriv,LinearMap.smul_apply,nsmul_eq_mul,eval_natCast_mul,taylor_coeff]

theorem jet_coeff (s : ℝ) {d n : ℕ} (hd : n+1 ≤ d) :
    (taylor s (jet s d)).coeff (n+1) = (-1:ℝ)^n / ((n+1:ℝ)*s^(n+1)) := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [jet,map_add (taylor s),taylor_mul,taylor_C,taylor_pow,map_sub,taylor_X,taylor_C,
      (add_sub_cancel_right),coeff_add,coeff_C_mul,coeff_X_pow]
    by_cases h : n = d
    · subst d
      have hl : (taylor s (jet s n)).natDegree ≤ n := by
        rw [natDegree_taylor]
        exact jet_degree _ _
      rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hl),ite_eq_left rfl,mul_one,zero_add]
    rw [ite_eq_right (show n+1 ≠ d+1 by omega),mul_zero,add_zero]
    exact ih (by omega)

def localJet (p : ℝ[X]) (T z t : ℝ) (d : ℕ) :=
  p - C (T * Real.log (t/z)) - C T * jet t d

theorem localJet_degree {p : ℝ[X]} {d : ℕ} (hp : p.natDegree ≤ d) (T z t : ℝ) :
    (localJet p T z t d).natDegree ≤ d :=
  (natDegree_sub_le _ _).trans (max_le
    ((natDegree_sub_le _ _).trans (max_le hp (by rw [natDegree_C]; omega)))
    ((natDegree_C_mul_le _ _).trans (jet_degree _ _)))

theorem deviation_coefficient (p : ℝ[X]) (T : ℝ) {d i : ℕ}
    (hi : i ≤ d) (hz : 0 < z) (hs : 0 < s) :
    iteratedDeriv i (deviation p T z) s =
      i.factorial * (taylor s (localJet p T z s d)).coeff i := by
  cases i with
  | zero =>
    simp [localJet,iteratedDeriv_zero,taylor_coeff_zero,deviation,jet_eval]
  | succ n =>
    rw [deviation_iterate p T n hz hs,formal,eval_formal,localJet,map_sub,map_sub,taylor_C,
      taylor_mul,taylor_C,coeff_sub,coeff_sub,coeff_C,ite_eq_right (Nat.succ_ne_zero _),
      sub_zero,coeff_C_mul,jet_coeff _ hi,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    field_simp

end

section

open Chowla.PrimeTwist.Spectrum

def windowFactor (k : ℕ) (Z : ℝ) :=
  windowCost k * 3 * (((k:ℝ)+1)*Z)^k + 2*Z^(k+1)

def smoothCost (k i : ℕ) (C : ℝ) :=
  let d := max k i
  i.factorial * interpolation d * (windowFactor k (C+1) + 2*2^(d+1))

variable {p : ℝ[X]} {T z h B x Y s t Z R : ℝ} {k d i : ℕ}

theorem window_pos (k : ℕ) (hz : 0 < Z) : 0 < windowFactor k Z := by
  have := windowCost_pos k
  unfold windowFactor
  positivity

theorem smooth_pos (k i : ℕ) (hR : 0 ≤ R) : 0 < smoothCost k i R := by
  have := window_pos k (by positivity : 0 < R+1)
  have := zero_lt_one.trans_le (interpolation_ge (max k i))
  have := Nat.factorial_pos i
  unfold smoothCost
  positivity

/-- Subtracting the Taylor polynomial at the original center permits
polynomial extrapolation from the unit window. -/
theorem enlarge_error (hp : p.natDegree ≤ k)
    (hh : 0 < h) (hz : 1 ≤ Z) (hy : 2*Z ≤ Y) (hx : Y ≤ x) (hb : 0 < B)
    (hT : |T| ≤ B * Y^(k+1))
    (hs : ∀ t : ℝ, |t-h*x| ≤ h → |deviation p T (h*x) t| ≤ B)
    (ht : |t-h*x| ≤ Z*h) :
    |deviation p T (h*x) t| ≤ windowFactor k Z * B := by
  have hy' : 0 < Y := by linarith
  let q := p - C T * jet (h*x) k
  have hq : q.natDegree ≤ k :=
    (natDegree_sub_le _ _).trans (max_le hp ((natDegree_C_mul_le _ _).trans (jet_degree _ _)))
  have he (u : ℝ) :
      deviation p T (h*x) u = q.eval u +
        (T * (jet (h*x) k).eval u - T * Real.log (u/(h*x))) := by
    simp only [deviation,q,eval_sub,eval_mul,eval_C]
    ring
  have hsmall (u) (hu : |u-h*x| ≤ h) : |q.eval u| ≤ 3*B := by
    have hj := scaled_log_error k hh hy' hx zero_le_one (by linarith) hb.le hT
      (by simpa only [one_mul] using hu : |u-h*x| ≤ 1*h)
    rw [one_pow,mul_one] at hj
    rw [eq_sub_of_add_eq (he u).symm]
    exact (abs_sub _ _).trans ((add_le_add (hs u hu) hj).trans (le_of_eq (by ring)))
  have hlarge := window_extension hq (by positivity) hh hsmall ht hz
  have hj := scaled_log_error k hh hy' hx (zero_le_one.trans hz) hy hb.le hT ht
  rw [he]
  exact (abs_add_le _ _).trans ((add_le_add hlarge hj).trans
    (le_of_eq (by unfold windowFactor; ring)))

/-- Near t we may compare with a higher Taylor polynomial at t itself. -/
theorem local_eval (hh : 0 < h) (hy : 4 ≤ Y) (hz : 0 < z) (hb : 0 < B)
    (ht : h*(Y/2) ≤ t) (hs : |s-t| ≤ h) (hT : |T| ≤ B * Y^(d+1)) :
    |(localJet p T z t d).eval s - deviation p T z s| ≤ 2 * (B * 2^(d+1)) := by
  have hy0 : 0 < Y := by linarith
  have ht0 := (by positivity : 0 < h*(Y/2)).trans_le ht
  have hs0 : 0 < s := by nlinarith [(abs_le.mp hs).1]
  have hratio : Y/2 ≤ t/h := (le_div_iff₀ hh).mpr (by linarith)
  have ht' : h * (t/h) = t := mul_div_cancel₀ _ hh.ne'
  have hT' : |T| ≤ (B * 2^(d+1)) * (Y/2)^(d+1) := by
    rw [mul_assoc,← mul_pow,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact hT
  have he := scaled_log_error d hh (by linarith : 0 < Y/2) hratio zero_le_one
    (by linarith) (by positivity) hT' (by simpa only [ht',one_mul] using hs :
      |s-h*(t/h)| ≤ 1*h)
  rw [ht',one_pow,mul_one] at he
  rw [abs_sub_comm] at he
  apply le_trans (le_of_eq _) he
  congr 1
  simp only [localJet,eval_sub,eval_C,eval_mul,deviation,
    Real.log_div ht0.ne' hz.ne',Real.log_div hs0.ne' hz.ne',Real.log_div hs0.ne' ht0.ne']
  ring

theorem abs_add_back (u v : ℝ) : |u| ≤ |u-v|+|v| := by
  simpa only [sub_add_cancel] using abs_add_le (u-v) v

/-- All derivatives have polynomial losses on every fixed enlargement,
including orders above the original degree. -/
theorem smooth (hp : p.natDegree ≤ k) (hh : 0 < h) (hr : 0 ≤ R) (hy : 2*(R+2) ≤ Y)
    (hx : Y ≤ x) (hb : 0 < B) (hT : |T| ≤ B * Y^(k+1))
    (hs : ∀ s : ℝ, |s-h*x| ≤ h → |deviation p T (h*x) s| ≤ B)
    (ht : |t-h*x| ≤ R*h) (i : ℕ) :
    h^i * |iteratedDeriv i (deviation p T (h*x)) t| ≤ smoothCost k i R * B := by
  let d := max k i
  have hj : k ≤ d := le_max_left _ _
  have hi : i ≤ d := le_max_right _ _
  have hy1 : 1 ≤ Y := by linarith
  have hY := zero_lt_one.trans_le hy1
  have hz := mul_pos hh (hY.trans_le hx)
  have h1 : h*(Y/2) ≤ t := by nlinarith [(abs_le.mp ht).1]
  have ht0 := (by positivity : 0 < h*(Y/2)).trans_le h1
  have hT' := hT.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hy1 (Nat.succ_le_succ hj)) hb.le)
  have he (s : ℝ) (hs' : |s-t| ≤ h) : |(localJet p T (h*x) t d).eval s| ≤
      (windowFactor k (R+1) + 2*2^(d+1))*B := by
    have hl := local_eval (p := p) hh (by linarith) hz hb h1 hs' hT'
    have hs'' : |s-h*x| ≤ (R+1)*h :=
      (abs_sub_le _ t _).trans ((add_le_add hs' ht).trans (le_of_eq (by ring)))
    have hu := enlarge_error hp hh (by linarith : 1 ≤ R+1) (by linarith) hx hb hT hs hs''
    exact (abs_add_back _ _).trans ((add_le_add hl hu).trans (le_of_eq (by ring)))
  rw [deviation_coefficient p T hi hz ht0,abs_mul,abs_of_nonneg (Nat.cast_nonneg i.factorial)]
  have hv := translated_bound (localJet_degree (hp.trans hj) T (h*x) t) hh he hi
  exact (le_of_eq (by ring : h^i * ((i.factorial:ℝ) * |(taylor t (localJet p T (h*x) t d)).coeff i|) =
    i.factorial * (|(taylor t (localJet p T (h*x) t d)).coeff i| * h^i))).trans
    ((mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg i.factorial)).trans
      (le_of_eq (by unfold smoothCost; dsimp [d]; ring)))

end

section

variable {p : ℝ[X]} {k b : ℕ} {Y x T h K : ℝ}

/-- Subtracting the rational and constant terms keeps the degree bound. -/
def resid (p : ℝ[X]) (c : ℝ) (R : ℤ[X]) (b : ℕ) : ℝ[X] :=
  p - C c - C (1/(b:ℝ)) * integerPart R

theorem resid_degree (c : ℝ) (b : ℕ) (hp : p.natDegree ≤ k)
    {R : ℤ[X]} (hR : R.natDegree ≤ k) : (resid p c R b).natDegree ≤ k :=
  (natDegree_sub_le _ _).trans (max_le
    ((natDegree_sub_le _ _).trans (max_le hp (by simp)))
    ((natDegree_C_mul_le _ _).trans (natDegree_map_le.trans hR)))

theorem resid_formula (p : ℝ[X]) (c : ℝ) (R : ℤ[X]) (b : ℕ) (T z s : ℝ) :
    deviation (resid p c R b) T z s =
      p.eval s - (c + (integerPart R).eval s/b + T * Real.log (s/z)) := by
  simp only [deviation,resid,eval_sub,eval_mul,eval_C]
  ring

/-- One and the same function works for every order and enlargement.
The condition on Y makes the interval stay in the positive half-line. -/
def Smooth (p : ℝ[X]) (k b : ℕ) (z h Y T K : ℝ) : Prop :=
  ∃ (c : ℝ) (R : ℤ[X]) (F : ℝ → ℝ), R.natDegree ≤ k ∧
    (∀ t : ℝ, p.eval t = c + (integerPart R).eval t / b + T * Real.log (t/z) + F t) ∧
    (∀ t : ℝ, |t-z| ≤ h → |F t| ≤ K) ∧
    (∀ t : ℝ, 0 < t → DifferentiableAt ℝ F t) ∧
    ∀ (C : ℝ) (i : ℕ) (t : ℝ), 0 ≤ C → 2*(C+2) ≤ Y → |t-z| ≤ C*h →
      h^i * |iteratedDeriv i F t| ≤ smoothCost k i C * K

theorem Approx.toSmooth (ha : Approx p k b (h*x) h T K) (hd : p.natDegree ≤ k)
    (hh : 0 < h) (hy : 0 < Y) (hx : Y ≤ x) (hk : 0 < K) (ht : |T| ≤ K*Y^(k+1)) :
    Smooth p k b (h*x) h Y T K := by
  obtain ⟨c,R,hR,he⟩ := ha
  let q := resid p c R b
  have hsmall (t : ℝ) (hlt : |t-h*x| ≤ h) : |deviation q T (h*x) t| ≤ K := by
    unfold q
    rw [resid_formula]
    exact he _ hlt
  refine ⟨c,R,deviation q T (h*x),hR,?_,hsmall,?_,?_⟩
  · intro t
    unfold q
    rw [resid_formula]
    ring
  · intro t ht'
    exact (deviation_first q T (mul_pos hh (hy.trans_le hx)) ht').differentiableAt
  intro C i t hC hy' hlt
  exact smooth (resid_degree c b hd hR) hh hC hy' hx hk ht hsmall hlt i

def lipFactor (k : ℕ) := max 1 (smoothCost k 1 1)

theorem Smooth.toLocal (ha : Smooth p k b (h*x) h Y T K)
    (hh : 0 < h) (hy : 6 ≤ Y) (hx : Y ≤ x) (hk : 0 < K) :
    Local p k b (h*x) h T (lipFactor k * K) := by
  obtain ⟨c,R,F,hR,he,hsmall,hd,hs⟩ := ha
  refine ⟨c,R,F,hR,fun t ht => ⟨he t,(hsmall t ht).trans
    (le_mul_of_one_le_left hk.le (le_max_left _ _))⟩,?_⟩
  intro u v hu hv
  let S := Set.Icc (h*x-h) (h*x+h)
  have hS (t : ℝ) : t ∈ S ↔ |t-h*x| ≤ h := by
    unfold S
    rw [Set.mem_Icc,abs_le]
    exact and_congr (by constructor <;> intro <;> linarith) (by constructor <;> intro <;> linarith)
  have hd' (t) (ht : t ∈ S) := hd t (by nlinarith [ht.1])
  have hbound (t) (ht : t ∈ S) : ‖deriv F t‖ ≤ lipFactor k * K / h := by
    have hb := hs 1 1 t zero_le_one (by linarith) (by rw [one_mul]; exact (hS t).mp ht)
    rw [pow_one,iteratedDeriv_succ,iteratedDeriv_zero] at hb
    rw [Real.norm_eq_abs,le_div_iff₀ hh,mul_comm]
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hk.le)
  have hm := Convex.norm_image_sub_le_of_norm_deriv_le hd' hbound (convex_Icc _ _)
    ((hS _).mpr hu) ((hS _).mpr hv)
  simpa only [Real.norm_eq_abs,div_mul_eq_mul_div] using hm

end

end Poly
end
end Chowla.Lift
end
