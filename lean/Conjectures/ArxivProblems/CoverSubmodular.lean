import Conjectures.ArxivProblems.CoverSubmodular.Generators

namespace LegalLinks
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
open scoped Classical
noncomputable section

open Real
def atom (z : ℝ) (X : Finset α) :=
  (1-exp (-z))^X.card * (1-(1-exp (-z)))^(Fintype.card α-X.card)
def mu (K : Finset (Finset α)) (z : ℝ) (D : Finset (Finset α)) :=
  (∑ X ∈ D, atom z X) / (∑ X ∈ K, atom z X)
lemma atom_eq {z : ℝ} (hz : 0 ≤ z) (X : Finset α) :
    atom z X = (1-pick z)^(Fintype.card α) * odds z^X.card := by
  unfold atom
  rw [← pick_eq hz,← Nat.add_sub_of_le (card_le_univ X)]
  rw [Nat.add_sub_cancel_left,pow_add]
  conv_lhs => lhs; rw [← pick_odds z,mul_pow]
  ring
lemma atom_nn {z : ℝ} (hz : 0 ≤ z) (X : Finset α) : 0 ≤ atom z X := by
  rw [atom_eq hz]
  exact mul_nonneg (pow_nonneg (sub_nonneg.mpr (pick_lt z).le) _) (pow_nonneg (odds_nn _) _)
lemma normal_pos {K : Finset (Finset α)} (hk : ∅ ∈ K) {z : ℝ} (hz : 0 ≤ z) :
    0 < ∑ X ∈ K, atom z X := by
  apply lt_of_lt_of_le _ (single_le_sum (fun X _ => atom_nn hz X) hk)
  simp only [atom_eq hz,card_empty,pow_zero,mul_one]
  exact pow_pos (sub_pos.mpr (pick_lt _)) _
def law (K : Finset (Finset α)) (z : ℝ) (hz : 0 ≤ z) : Law (Finset α) where
  w X := atom z X / (∑ Y ∈ K, atom z Y)
  nn X := div_nonneg (atom_nn hz X) (sum_nonneg fun Y _ => atom_nn hz Y)
lemma law_bal (K : Finset (Finset α)) (z : ℝ) (hz : 0 ≤ z) :
    (law K z hz).Balanced z := by
  intro X T hd
  simp only [law,atom_eq hz,card_union_of_disjoint hd,pow_add]
  ring
lemma law_mass (K : Finset (Finset α)) (z : ℝ) (hz : 0 ≤ z)
    (P : Finset α → Prop) : (law K z hz).mass P = mu K z (grp P) := by
  simp only [Law.mass,law,mu,sum_div]
lemma law_K {K : Finset (Finset α)} (hk : ∅ ∈ K) (z : ℝ) (hz : 0 ≤ z) :
    (law K z hz).mass (fun X => X ∈ K) = 1 := by
  rw [law_mass, show grp (fun X => X ∈ K) = K by ext; simp,mu]
  exact div_self (normal_pos hk hz).ne'
def Lower (D : Finset (Finset α)) := D.Nonempty ∧ ∀ X ∈ D, ∀ Y ⊆ X, Y ∈ D
def NewEdges (K D : Finset (Finset α)) :=
  (univ.filter fun x => insert x ∅ ∉ D) \ (univ.filter fun x => insert x ∅ ∉ K)
def Hyp (K : Finset (Finset α)) (p t : ℝ) :=
  ∀ D ⊆ K, Lower D → mu K t D * exp (p/8 * ((NewEdges K D).card:ℝ)) ≤ mu K (p/8) D ^ 2

end
end LegalLinks

namespace LegalLinks
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
open scoped Classical
noncomputable section

open Real
variable {K : Finset (Finset α)} {p t : ℝ}
lemma Lower.empty (hk : Lower K) : ∅ ∈ K := by
  obtain ⟨X,hX⟩ := hk.1
  exact hk.2 X hX _ (empty_subset _)
lemma Lower.down (hk : Lower K) : Down (fun X => X ∈ K) :=
  fun X Y h hy => hk.2 Y hy X h
lemma Hyp.lift (h : Hyp K p t) (hp : 0 ≤ p/8) (ht : 0 ≤ t)
    {D : Finset α → Prop} (hd : Down D) (hs : ∀ X, D X → X ∈ K) :
    (law K t ht).mass D * exp (p/8 * ((NewEdges K (grp D)).card:ℝ)) ≤
      (law K (p/8) hp).mass D ^ 2 := by
  rw [law_mass, law_mass]
  by_cases hn : (grp D).Nonempty
  · exact h _ (fun X hx => hs X (mem_grp.mp hx)) ⟨hn,
      fun X hx Y hy => mem_grp.mpr (hd hy (mem_grp.mp hx))⟩
  · simp [not_nonempty_iff_eq_empty.mp hn,mu]
lemma Hyp.no_hit (h : Hyp K p t) (hk : Lower K) (hp : 0 ≤ p/8) (ht : 0 ≤ t)
    (A : Finset α) (ha : ∀ x ∈ A, ({x} : Finset α) ∈ K) :
    (law K t ht).mass (fun X => X ∈ K ∧ Disjoint A X) ≤ exp (-(p/8)*A.card) := by
  let D := fun X => X ∈ K ∧ Disjoint A X
  have hd : Down D := fun X Y hxy hy => ⟨hk.down hxy hy.1,Disjoint.mono_right hxy hy.2⟩
  have hs : ∀ X, D X → X ∈ K := fun X hX => hX.1
  have h0 := h.lift hp ht hd hs
  have h1 : A ⊆ NewEdges K (grp D) := by
    intro x hx
    have hj : insert x (∅ : Finset α) ∈ K := ha x hx
    simp [NewEdges,D,hj,hx,ha x hx]
  have h2 := mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card h1)) hp))
    ((law K t ht).pos D)
  have h3 := ((law K (p/8) hp).mono hs).trans_eq (law_K hk.empty _ hp)
  have h4 := (h2.trans h0).trans (pow_le_pow_left₀ ((law K (p/8) hp).pos D) h3 2)
  rw [neg_mul,exp_neg,← one_div,le_div_iff₀ (exp_pos _)]
  simpa using h4
def from_link_data (K : Finset (Finset α)) (p t : ℝ) (hk : Lower K) (hp : 0 < p)
    (hp' : p ≤ 1) (hl : p/2 < t) (ht : t ≤ p) (h : Hyp K p t) : Link α :=
  let ha := show 0 ≤ p/8 by linarith
  let hb := show 0 ≤ t by linarith
  { p := p, t := t, K := fun X => X ∈ K, pos := hp, cap := hp', lo := hl, hi := ht,
    nil := hk.empty, down := hk.down, a := law K (p/8) ha, b := law K t hb,
    law_a := law_bal _ _ _, law_b := law_bal _ _ _,
    unit_a := law_K hk.empty _ _, unit_b := law_K hk.empty _ _,
    decay := fun D hd hs => by
      have h0 := h.lift ha hb hd hs
      exact (le_mul_of_one_le_right ((law K t hb).pos D) (one_le_exp_iff.mpr
        (mul_nonneg ha (Nat.cast_nonneg _)))).trans h0
    avoid := h.no_hit hk ha hb }

end
end LegalLinks

namespace LegalLinks
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
open scoped Classical
noncomputable section

open Real
def Hit (I : Finset (Finset α)) (X : Finset α) := ∃ T ∈ I, T ⊆ X
def PriceSet (H : Finset (Finset α)) (q : ℝ) :=
  {w : ℝ | ∃ G ∈ (univ : Finset α).powerset.powerset,
    ∅ ∉ G ∧ (∀ E ∈ H, Hit G E) ∧ w = ∑ T ∈ G, q^T.card}
lemma tau_upper {H I : Finset (Finset α)} {q : ℝ} (hq : 0 < q)
    (he : ∅ ∉ I) (h : ∀ E ∈ H, Hit I E) :
    sInf (PriceSet H q) ≤ ∑ T ∈ I, q^T.card := by
  have hb : BddBelow (PriceSet H q) := by
    refine ⟨0,?_⟩
    rintro w ⟨G,_,_,_,rfl⟩
    exact sum_nonneg fun T _ => pow_nonneg hq.le _
  exact csInf_le hb ⟨I,mem_powerset.mpr
    (fun T _ => mem_powerset.mpr (subset_univ _)),he,h,rfl⟩
lemma hit_full {r : Rank α} {X : Finset α} {H : Finset (Finset α)}
    (h : ∀ E, E ∈ H ↔ r.Gen E) : Hit H X ↔ r.Full X := by
  constructor
  · rintro ⟨T,ht,hs⟩
    exact ((h T).mp ht).1.mono hs
  · intro hx
    obtain ⟨T,ht,hg⟩ := hx.extract
    exact ⟨T,(h T).mpr hg,ht⟩
set_option maxRecDepth 8192 in
lemma raw_result (K H : Finset (Finset α)) (p q t : ℝ) (hk : Lower K)
    (hq : 0 < q) (hp : 0 < p) (hp' : p ≤ 1) (hl : p/2 < t) (ht : t ≤ p)
    (h : Hyp K p t) {m d : ℕ} (hm : 2 ≤ m) (hd : 1 ≤ d)
    (r : Rank α) (hz : r ∅ = 0) (hh : ∀ x, r {x} ≤ d)
    (hb : 2^310 * (d:ℝ)*q*log (2^20*(d:ℝ)*m) ≤ p)
    (he : ∀ E, E ∈ H ↔ r.Gen E) (hs : H ⊆ K) (hc : ∀ E ∈ H, E.card ≤ m-1) :
    min 1 (sInf (PriceSet H q)) ≤ 2 * mu K t (K.filter (Hit H)) := by
  let l := from_link_data K p t hk hp hp' hl ht h
  let s : Scale := ⟨2^20*(d:ℝ)*m, by
    have a : (1:ℝ) ≤ d := by exact_mod_cast hd
    have b : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    exact (le_mul_of_one_le_right (by norm_num) a).trans
      (le_mul_of_one_le_right (by positivity) b)⟩
  have hr : s.Room r := Rank.gen_room hm hd hh hz (fun E hg => hc E ((he E).mpr hg))
  have hlaw : l.b.mass (fun X => r.Full X ∧ l.K X) = mu K t (K.filter (Hit H)) := by
    change (law K t (by linarith)).mass (fun X => r.Full X ∧ X ∈ K) = _
    rw [law_mass]
    congr 1
    ext X
    simp only [mem_grp,mem_filter,hit_full he,and_comm]
  rw [← hlaw]
  rcases l.cover hr (fun E hg => hs ((he E).mpr hg)) hd hh hq hb with ha|⟨I,hn,hhit,hc⟩
  · exact (min_le_left _ _).trans ha
  · exact (min_le_right _ _).trans ((tau_upper hq hn
      (fun E hE => hhit E ((he E).mp hE))).trans hc)

end
end LegalLinks
/- We split off the small generators by a tight-set argument. On the
remaining support we count labelled closures by weighted contraction.
Random partitions give the dense comparison. The weighted maximum in
the peeling step and repeated pruning of rare obstructions give a
conditional success bound for every small generator. Finally, charge
pairs of generators in order of increasing size. -/
open Finset
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem Conjectures.ArxivProblems.CoverSubmodular : (∀ n : ℕ,
letI := Classical.propDecidable
let U := (Finset.univ : Finset (Fin n))
let S := U.powerset
let hit := fun (H : Finset (Finset (Fin n))) (X : Finset (Fin n)) => ∃ E ∈ H, E ⊆ X
let mass := fun (x : ℝ) (X : Finset (Fin n)) => x ^ X.card * (1-x) ^ (n-X.card)
let rho := fun z : ℝ => 1 - Real.exp (-z)
let tau := fun (q : ℝ) (H : Finset (Finset (Fin n))) =>
  sInf {w : ℝ | ∃ G ∈ S.powerset, ∅ ∉ G ∧ (∀ E ∈ H, hit G E) ∧ w = ∑ T ∈ G, q ^ T.card}
let rankLE := fun (H : Finset (Finset (Fin n))) (r : ℕ) => ∀ E ∈ H, E.card ≤ r
let down := fun D : Finset (Finset (Fin n)) => D.Nonempty ∧ ∀ X ∈ D, ∀ Y ⊆ X, Y ∈ D
let bd := fun (D : Finset (Finset (Fin n))) (X : Finset (Fin n)) => U.filter (fun v => insert v X ∉ D)
∀ (K : Finset (Finset (Fin n))) (p q t : ℝ), down K → 0 < q → 0 < p → p ≤ 1 → p/2 < t → t ≤ p →
let mu := fun (z : ℝ) (D : Finset (Finset (Fin n))) =>
  (∑ X ∈ D, mass (rho z) X) / (∑ X ∈ K, mass (rho z) X)
let bound := fun H : Finset (Finset (Fin n)) =>
  min 1 (tau q H) ≤ 2 * mu t (K.filter (hit H))
(∀ D ⊆ K, down D → mu t D * Real.exp (p/8 * ((bd D ∅ \ bd K ∅).card : ℝ)) ≤ mu (p/8) D ^ 2) →
∀ r : ℕ, 2 ≤ r →
∀ (d : ℕ) (g : Finset (Fin n) → ℕ), 1 ≤ d → g ∅ = 0 → 0 < g U →
(∀ v ∈ U, g {v} ≤ d) → (∀ X Y, X ⊆ Y → g X ≤ g Y) →
(∀ X Y, g (X ∪ Y) + g (X ∩ Y) ≤ g X + g Y) →
2^310 * (d:ℝ)*q*Real.log (2^20*(d:ℝ)*r) ≤ p →
let H := S.filter (fun E => g E = g U ∧ ∀ T ⊂ E, g T < g U)
H ⊆ K → rankLE H (r-1) → bound H) := by
  classical
  intro n U S hit mass rho tau rankLE down bd K p q t hk hq hp hp' hl ht mu bound hyp m hm
    d g hd hz _hpos hh hmon hsub hb H hs hc
  letI := Classical.propDecidable
  let r : LegalLinks.Rank (Fin n) := ⟨g,fun {X Y} => hmon X Y,hsub⟩
  have em (z : ℝ) (D : Finset (Finset (Fin n))) : LegalLinks.mu K z D = mu z D := by
    simp only [LegalLinks.mu,LegalLinks.atom,Fintype.card_fin,mu,mass,rho]
  have h : LegalLinks.Hyp K p t := by
    intro D hD hl
    have eq : LegalLinks.NewEdges K D = bd D ∅ \ bd K ∅ := by
      ext x
      simp [LegalLinks.NewEdges,bd,U]
    rw [em,em,eq]
    exact hyp D hD hl
  have he : ∀ E, E ∈ H ↔ r.Gen E := by
    intro E
    simp only [H,mem_filter,S,U,mem_powerset,subset_univ,true_and]
    rfl
  have res := LegalLinks.raw_result K H p q t hk hq hp hp' hl ht h hm hd r hz
    (fun x => hh x (mem_univ _)) hb he hs hc
  rw [em] at res
  exact res
