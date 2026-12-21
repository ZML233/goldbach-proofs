import Mathlib
import Conjectures.ArxivProblems.CoverSubmodular

/- We use our earlier legal-link estimates with a tighter final price.
Exchange makes the maximum overlap rank submodular: nested sets share
a common maximizer by keeping as many elements of an outer maximizing
basis as possible while optimizing on the inner set. -/

namespace LegalLinks
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
open scoped Classical
noncomputable section

namespace BasisCover
variable (H : Finset (Finset α))
def exchange := ∀ X ∈ H, ∀ Y ∈ H, X.card = Y.card ∧
  ∀ v ∈ X \ Y, ∃ w ∈ Y \ X, insert w (X.erase v) ∈ H
def height (X : Finset α) := H.sup fun E => (E ∩ X).card
variable {H}
lemma lower {E : Finset α} (he : E ∈ H) (X : Finset α) :
    (E ∩ X).card ≤ height H X := le_sup (f := fun E => (E ∩ X).card) he
lemma maximizer (h : H.Nonempty) (X : Finset α) :
    ∃ E ∈ H, height H X = (E ∩ X).card := exists_mem_eq_sup _ h _
lemma nested (h : H.Nonempty) (he : exchange H) {X Y : Finset α} (hxy : X ⊆ Y) :
    ∃ E ∈ H, height H X = (E ∩ X).card ∧ height H Y = (E ∩ Y).card := by
  obtain ⟨A,ha,hea⟩ := maximizer h Y
  obtain ⟨B,hb,heb⟩ := maximizer h X
  let I := H.filter fun E => height H X = (E ∩ X).card
  obtain ⟨E,hE,hmax⟩ := exists_max_image I (fun E => (E ∩ A).card)
    ⟨B,mem_filter.mpr ⟨hb,heb⟩⟩
  obtain ⟨he',hm⟩ := mem_filter.mp hE
  refine ⟨E,he',hm,?_⟩
  by_contra hn
  have hlt := lt_of_le_of_ne (lower he' Y) (Ne.symm hn)
  have hcard := (he E he' A ha).1
  have ht : ¬ E \ Y ⊆ A := by
    intro hs
    have hh : E \ Y ⊆ A \ Y := by grind
    have := card_le_card hh
    have := card_sdiff_add_card_inter E Y
    have := card_sdiff_add_card_inter A Y
    omega
  obtain ⟨v,hv,hva⟩ := not_subset.mp ht
  obtain ⟨hve,hvy⟩ := mem_sdiff.mp hv
  obtain ⟨w,hw,hw'⟩ := (he E he' A ha).2 v (mem_sdiff.mpr ⟨hve,hva⟩)
  obtain ⟨hwa,hwe⟩ := mem_sdiff.mp hw
  have hx : E ∩ X ⊆ insert w (E.erase v) ∩ X := by grind
  have hi : insert w (E.erase v) ∈ I := mem_filter.mpr
    ⟨hw',le_antisymm (hm.le.trans (card_le_card hx)) (lower hw' _)⟩
  have hs : E ∩ A ⊂ insert w (E.erase v) ∩ A := by
    refine ⟨by grind,fun hc => hwe ?_⟩
    exact (mem_inter.mp (hc (mem_inter.mpr ⟨mem_insert_self ..,hwa⟩))).1
  exact (card_lt_card hs).not_ge (hmax _ hi)
def matroid (h : H.Nonempty) (he : exchange H) : Rank α where
  val := height H
  mono := by
    intro X Y hxy
    exact Finset.sup_le (s := H) (f := fun E => (E ∩ X).card) fun E hE =>
      (card_le_card (inter_subset_inter Subset.rfl hxy)).trans (lower hE Y)
  subm X Y := by
    obtain ⟨E,hE,hi,hu⟩ := nested h he
      (show X ∩ Y ⊆ X ∪ Y from inter_subset_left.trans subset_union_left)
    rw [hi,hu,inter_union_distrib_left,
      show E ∩ (X ∩ Y) = E ∩ X ∩ (E ∩ Y) by grind,card_union_add_card_inter]
    exact Nat.add_le_add (lower hE X) (lower hE Y)
lemma is_gen (h : H.Nonempty) (he : exchange H) (E : Finset α) :
    E ∈ H ↔ (matroid h he).Gen E := by
  let r := matroid h he
  have hf (B : Finset α) (hb : B ∈ H) : r univ = B.card := by
    obtain ⟨A,ha,ha'⟩ := maximizer h univ
    exact ha'.trans (by rw [inter_univ,(he A ha B hb).1])
  have hl (X : Finset α) : r X ≤ X.card :=
    Finset.sup_le (s := H) (f := fun E => (E ∩ X).card) fun E hE => card_le_card inter_subset_right
  have hs (B : Finset α) (hb : B ∈ H) : r.Full B := by
    rw [Rank.Full,hf B hb]
    exact le_antisymm (hl _) (by have h := lower hb B; rw [inter_self] at h; exact h)
  constructor
  · intro hE
    refine ⟨hs _ hE,fun T ht => (hl T).trans_lt ?_⟩
    rw [show matroid h he univ = E.card from hf E hE]
    exact card_lt_card ht
  intro hE
  obtain ⟨B,hB,hv⟩ := maximizer h E
  have hbe : B ⊆ E := by
    have eq : (B ∩ E).card = B.card := hv.symm.trans (hE.1.trans (hf B hB))
    exact (eq_of_subset_of_card_le inter_subset_left eq.ge) ▸
      (inter_subset_right : B ∩ E ⊆ E)
  rwa [hE.sub hbe (hs B hB)]
end BasisCover

end
end LegalLinks


namespace LegalLinks
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
open scoped Classical
noncomputable section
open Real
set_option maxRecDepth 8192 in
lemma tight_budget {q d L p t : ℝ} (hq : 0 < q) (hd : 1 ≤ d) (hl : 1 ≤ L)
    (ht : 0 < t) (hp : p ≤ 4*t) (hm : t ≤ p)
    (hb : 2^270 * d*q*L ≤ p) :
    ∃ x w : ℝ, 0 < x ∧ x ≤ 1 ∧ 0 ≤ w ∧ w ≤ x ∧
      w/x * 8 ≤ ((2:ℝ)^80)⁻¹ ∧ w*t*((2:ℝ)^80)⁻¹ = q ∧
      ∀ a k B : ℝ, 0 ≤ k → 0 ≤ B → a ≤ B*d*k → p*B ≤ 2^101*L → a*(x*t) ≤ k := by
  let c := 2^101*d*L
  have hd' : 0 < d := by linarith
  have hl' : 0 < L := by linarith
  have h1 : 1 ≤ c := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hd) hl
  have hc : 0 < c := by linarith
  let w := 2^80*q/t
  have h2 : w/c⁻¹ * 8 ≤ ((2:ℝ)^80)⁻¹ := by
    unfold w c
    rw [div_inv_eq_mul,← one_div]
    field_simp
    have hn : (2:ℝ)^266 * (d*q*L) ≤ 2^270 * d*q*L := by
      rw [← mul_assoc,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by decide : 266 ≤ 270))
          hd'.le) hq.le) hl'.le
    have ee : (2:ℝ)^266 * (d*q*L) = 4*(2^261*q*d*L*8) := by
      rw [show 266 = 261+5 by rfl,pow_add]
      ring
    rw [ee] at hn
    linarith only [hn,hb,hp]
  refine ⟨c⁻¹,w,inv_pos.mpr hc,(inv_le_one₀ hc).mpr h1,
    by unfold w; positivity,?_,h2,?_,?_⟩
  · apply (div_le_one (inv_pos.mpr hc)).mp
    linarith [(inv_le_one₀ (show 0 < (2:ℝ)^80 by positivity)).mpr (by norm_num)]
  · unfold w
    field_simp
  intro a k B hk hB ha hbp
  apply (mul_le_mul_of_nonneg_right ha (mul_nonneg (inv_pos.mpr hc).le ht.le)).trans
  have he : t*B ≤ 2^101*L := (mul_le_mul_of_nonneg_right hm hB).trans hbp
  have hle : B * d * t ≤ c := by unfold c; linarith [mul_le_mul_of_nonneg_right he hd'.le]
  field_simp
  linarith [mul_le_mul_of_nonneg_right hle hk]

namespace Link
variable (l : Link α) {s : Scale} {r : Rank α}
set_option maxRecDepth 8192 in
lemma tight_cover {d : ℕ} (hr : s.Room r) (hk : ∀ E, r.Gen E → l.K E)
    (hd : 1 ≤ d) (hh : ∀ x, r {x} ≤ d) {q : ℝ} (hq : 0 < q)
    (hb : 2^270 * (d:ℝ) * q * Real.log s.R ≤ l.p) :
    1 ≤ 2*l.b.mass (fun X => r.Full X ∧ l.K X) ∨
    ∃ I : Finset (Finset α), ∅ ∉ I ∧ (∀ E, r.Gen E → ∃ T ∈ I, T ⊆ E) ∧
      (∑ T ∈ I, q^T.card) ≤ 2*l.b.mass (fun X => r.Full X ∧ l.K X) := by
  obtain ⟨S,hc,hs⟩ := r.split_core (s.B l.p)
  let I := grp ((r.contract S).Gen)
  by_cases hi : ∅ ∈ I
  · exact Or.inl (l.no_seed hr hk hs (mem_grp.mp hi))
  right
  refine ⟨I,hi,?_,?_⟩
  · intro E hE
    obtain ⟨T,ht,hg⟩ := Rank.Full.extract
      ((r.contract_full S E).mpr (hE.1.mono subset_union_left))
    exact ⟨T,mem_grp.mpr hg,ht⟩
  obtain ⟨x,w,hx,hx',hw,hw',hp,he,hmax⟩ :=
    tight_budget hq (by exact_mod_cast hd : (1:ℝ) ≤ d) s.logs.le l.bp
      (by linarith [l.lo,pick_bottom l.tp.le l.tcap]) ((pick_top l.tp.le).trans l.hi) hb
  have hI : I ⊆ (univ \ S).powerset := fun Y hy =>
    mem_powerset.mpr (Rank.Gen.outside (mem_grp.mp hy))
  apply l.total_price hI hx hx' hw hw' hp he _ r.Full
  · exact fun Y hY => l.seed hr hk hs (mem_grp.mp hY)
      (card_pos.mpr (nonempty_iff_ne_empty.mpr (fun hh => hi (hh ▸ hY))))
  intro Y hy
  have hY : (r.contract S).Gen Y := mem_grp.mp hy
  have ha := hc.trans (Nat.mul_le_mul_left _ (hY.price_size hh))
  rw [← Nat.mul_assoc] at ha
  exact hmax _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast ha)
    (s.base_up l.pos l.cap)
end Link

set_option maxRecDepth 8192 in
lemma tight_result (K H : Finset (Finset α)) (p q t : ℝ) (hk : Lower K)
    (hq : 0 < q) (hp : 0 < p) (hp' : p ≤ 1) (hl : p/2 < t) (ht : t ≤ p)
    (h : Hyp K p t) {m d : ℕ} (hm : 2 ≤ m) (hd : 1 ≤ d)
    (r : Rank α) (hz : r ∅ = 0) (hh : ∀ x, r {x} ≤ d)
    (hb : 2^270 * (d:ℝ)*q*log (2^20*(d:ℝ)*m) ≤ p)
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
  rcases l.tight_cover hr (fun E hg => hs ((he E).mpr hg)) hd hh hq hb with ha|⟨I,hn,hhit,hc⟩
  · exact (min_le_left _ _).trans ha
  · exact (min_le_right _ _).trans ((tau_upper hq hn
      (fun E hE => hhit E ((he E).mp hE))).trans hc)

end
end LegalLinks


namespace LegalLinks
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
open scoped Classical
noncomputable section

namespace BasisCover
open Real
variable {H : Finset (Finset α)}
lemma zero (h : H.Nonempty) (he : exchange H) : matroid h he ∅ = 0 := by
  obtain ⟨E,_,ee⟩ := maximizer h ∅
  exact ee.trans (by simp)
lemma one (h : H.Nonempty) (he : exchange H) (x : α) :
    matroid h he {x} ≤ 1 :=
  Finset.sup_le (s := H) (f := fun E => (E ∩ {x}).card)
    (fun E _ => (card_le_card inter_subset_right).trans (by simp))
set_option maxRecDepth 8192 in
lemma small_log {q p : ℝ} (hq : 0 < q) {m : ℕ} (hm : 2 ≤ m)
    (h : 2^300*q*log (2*m) ≤ p) :
    2^270*((1:ℕ):ℝ)*q*log (2^20*((1:ℕ):ℝ)*m) ≤ p := by
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have h2 : 0 < (m:ℝ) := by linarith
  have he : log (2^20*(m:ℝ)) ≤ 20 * log (2*m) := by
    rw [log_mul (by positivity) h2.ne',log_pow,log_mul (by norm_num) h2.ne']
    push_cast
    linarith [log_nonneg h1]
  have hf : 2^270 * q * 20 ≤ 2^300 * q := by
    rw [mul_right_comm]
    have hh : (2:ℝ)^270 * 20 ≤ 2^300 := by
      rw [show 300=270+30 by rfl,pow_add]
      exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
    exact mul_le_mul_of_nonneg_right hh hq.le
  rw [Nat.cast_one,mul_one,mul_one]
  apply le_trans _ h
  apply le_trans _ (mul_le_mul_of_nonneg_right hf (log_nonneg (by linarith)))
  rw [mul_assoc _ (20:ℝ)]
  exact mul_le_mul_of_nonneg_left he (by positivity)
end BasisCover

end
end LegalLinks

open Finset LegalLinks
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem Conjectures.ArxivProblems.CoverBases : (∀ n : ℕ,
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
2^300 * q * Real.log (2*(r:ℝ)) ≤ p →
∀ H ⊆ K, H.Nonempty → ∅ ∉ H → rankLE H (r-1) →
(∀ X ∈ H, ∀ Y ∈ H, X.card = Y.card ∧
  ∀ v ∈ X \ Y, ∃ w ∈ Y \ X, insert w (X.erase v) ∈ H) → bound H) := by
  classical
  intro n U S hit mass rho tau rankLE down bd K p q t hk hq hp hp' hl ht mu bound hyp m hm
    hb H hs hn _h0 hc he
  letI := Classical.propDecidable
  have em (z : ℝ) (D : Finset (Finset (Fin n))) : LegalLinks.mu K z D = mu z D := by
    simp only [LegalLinks.mu,atom,Fintype.card_fin,mu,mass,rho]
  have h : Hyp K p t := by
    intro D hD hlo
    have eq : NewEdges K D = bd D ∅ \ bd K ∅ := by
      ext x
      simp [NewEdges,bd,U]
    rw [em,em,eq]
    exact hyp D hD hlo
  have hh : BasisCover.exchange H := he
  have res := tight_result K H p q t hk hq hp hp' hl ht h hm (d := 1) le_rfl
    (BasisCover.matroid hn hh) (BasisCover.zero hn hh) (BasisCover.one hn hh)
    (BasisCover.small_log hq hm hb) (BasisCover.is_gen hn hh) hs hc
  rw [em] at res
  exact res
