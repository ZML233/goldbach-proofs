import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace CoverSharedProof

open Finset

lemma greedy {n : ℕ} (H : Finset (Finset (Fin n))) (hH : ∅ ∉ H) :
    ∃ M : Finset (Fin n) → Finset (Finset (Fin n)),
      (∀ X, M X ⊆ H.filter (· ⊆ X) ∧
        (∀ E ∈ M X, ∀ F ∈ M X, E ≠ F → Disjoint E F)) ∧
      ∀ Y E, E ∈ H → ∃ T ⊆ E, T.Nonempty ∧ ∃ F ∈ M (Y ∪ T), T ⊆ F := by
  classical
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    rcases H.eq_empty_or_nonempty with rfl | ⟨A, hA⟩
    · exact ⟨fun _ => ∅, by simp⟩
    let R := H.filter (Disjoint A)
    have hR : R ⊂ H := by
      refine filter_ssubset.mpr ⟨A, hA, fun h => ?_⟩
      exact hH ((disjoint_self_iff_empty A).mp h ▸ hA)
    obtain ⟨M, hm, cm⟩ := ih R hR (fun h => hH (hR.1 h))
    obtain ⟨N, hn, cn⟩ := ih (H.erase A) (erase_ssubset hA)
      (fun h => hH (mem_erase.mp h).2)
    -- If A is available, keep it and restrict the remaining edges to those disjoint from A.
    refine ⟨fun X => if A ⊆ X then insert A (M X) else N X, ?_, ?_⟩
    · intro X
      by_cases hx : A ⊆ X
      · simp only [ite_eq_left hx]
        have apart {E : Finset (Fin n)} (h : E ∈ M X) : Disjoint A E :=
          (mem_filter.mp (mem_filter.mp ((hm X).1 h)).1).2
        constructor
        · intro E he
          rcases mem_insert.mp he with rfl | he
          · exact mem_filter.mpr ⟨hA, hx⟩
          obtain ⟨hr, hs⟩ := mem_filter.mp ((hm X).1 he)
          exact mem_filter.mpr ⟨hR.1 hr, hs⟩
        · intro E he F hf ne
          rcases mem_insert.mp he with rfl | hme
          · rcases mem_insert.mp hf with rfl | hmf
            · exact (ne rfl).elim
            · exact apart hmf
          rcases mem_insert.mp hf with rfl | hmf
          · exact (apart hme).symm
          · exact (hm X).2 E hme F hmf ne
      · simp only [ite_eq_right hx]
        refine ⟨?_, (hn X).2⟩
        intro E he
        obtain ⟨hr, hs⟩ := mem_filter.mp ((hn X).1 he)
        exact mem_filter.mpr ⟨(mem_erase.mp hr).2, hs⟩
    · intro Y E he
      by_cases ha : A ⊆ Y ∪ E
      · by_cases hd : Disjoint A E
        · have hay : A ⊆ Y := by
            intro x hx
            exact (mem_union.mp (ha hx)).resolve_right (disjoint_left.mp hd hx)
          obtain ⟨T, hte, ht, F, hf, htf⟩ := cm Y E (mem_filter.mpr ⟨he, hd⟩)
          refine ⟨T, hte, ht, F, ?_, htf⟩
          simp only [ite_eq_left (hay.trans (subset_union_left (s₂ := T)))]
          exact mem_insert_of_mem hf
        · have hat : A ⊆ Y ∪ (A ∩ E) := by
            intro x hx
            exact mem_union.mpr ((mem_union.mp (ha hx)).imp_right
              (fun h => mem_inter.mpr ⟨hx, h⟩))
          refine ⟨A ∩ E, inter_subset_right, nonempty_iff_ne_empty.mpr
            (fun h => hd (disjoint_iff_inter_eq_empty.mpr h)), A, ?_, inter_subset_left⟩
          simp only [ite_eq_left hat]
          exact mem_insert_self _ _
      · have ne : E ≠ A := by
          rintro rfl
          exact ha subset_union_right
        obtain ⟨T, hte, ht, F, hf, htf⟩ := cn Y E (mem_erase.mpr ⟨ne, he⟩)
        have hat : ¬ A ⊆ Y ∪ T := fun h => ha (h.trans (union_subset_union_right hte))
        refine ⟨T, hte, ht, F, ?_, htf⟩
        simp only [ite_eq_right hat]
        exact hf

end CoverSharedProof

namespace CoverSharedProof

open Finset
noncomputable section

def mass {n : ℕ} (b : ℝ) (X : Finset (Fin n)) : ℝ :=
  b ^ X.card * (1-b) ^ (n-X.card)

lemma mass_total {n : ℕ} (b : ℝ) :
    ∑ X ∈ (Finset.univ : Finset (Fin n)).powerset, mass b X = 1 := by
  simpa [mass, show b + (1-b) = 1 by ring] using
    Finset.sum_pow_mul_eq_add_pow b (1-b) (Finset.univ : Finset (Fin n))

private lemma mass_insert {n : ℕ} (b : ℝ) (i : Fin n) (g : Finset (Fin n) → ℝ) :
    (∑ Y ∈ (Finset.univ : Finset (Fin n)).powerset, mass b Y * b * g (insert i Y)) =
      ∑ X ∈ (Finset.univ : Finset (Fin n)).powerset,
        mass b X * (if i ∈ X then g X else 0) := by
  have hi := Finset.mem_univ i
  rw [← insert_erase hi, sum_powerset_insert (notMem_erase _ _),
    sum_powerset_insert (notMem_erase _ _), ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun Y hY => ?_
  have hiY : i ∉ Y := notMem_mono (mem_powerset.mp hY) (notMem_erase _ _)
  have hcard : Y.card < n := by
    have h := card_le_card (subset_univ (insert i Y))
    rw [card_insert_of_notMem hiY, card_univ, Fintype.card_fin] at h
    exact h
  simp only [mass, insert_idem, hiY, ite_false, mem_insert_self, ite_true,
    card_insert_of_notMem hiY]
  rw [show n - Y.card = n - (Y.card + 1) + 1 by omega, pow_succ, pow_succ]
  ring

lemma mass_union {n : ℕ} (b : ℝ) (T : Finset (Fin n)) (f : Finset (Fin n) → ℝ) :
    (∑ Y ∈ (Finset.univ : Finset (Fin n)).powerset, mass b Y * b ^ T.card * f (Y ∪ T)) =
      ∑ X ∈ (Finset.univ : Finset (Fin n)).powerset,
        mass b X * (if T ⊆ X then f X else 0) := by
  induction T using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i T hi ih =>
    let g : Finset (Fin n) → ℝ := fun X => if T ⊆ X then f X else 0
    rw [card_insert_of_notMem hi, pow_succ]
    refine Eq.trans ?_ ((ih (fun X => b * f (insert i X))).trans ?_)
    · refine sum_congr rfl fun Y _ => ?_
      rw [union_insert]
      ring
    refine Eq.trans ?_ ((mass_insert b i g).trans ?_)
    · refine sum_congr rfl fun Y _ => ?_
      simp only [g, subset_insert_iff_of_notMem hi]
      by_cases h : T ⊆ Y <;> simp [h, mul_assoc]
    refine sum_congr rfl fun X _ => ?_
    by_cases h : i ∈ X <;> simp [g, insert_subset_iff, h]

end
end CoverSharedProof

namespace CoverSharedProof

open scoped Classical

lemma cost {n : ℕ} (H : Finset (Finset (Fin n)))
    (M : Finset (Fin n) → Finset (Finset (Fin n))) (q b : ℝ)
    (hq : 0 < q) (hb : q ≤ b)
    (hh : ∀ Y E : Finset (Fin n), E ∈ H →
      ∃ T ⊆ E, T.Nonempty ∧ ∃ F ∈ M (Y ∪ T), T ⊆ F)
    (Y : Finset (Fin n)) :
    let U := (Finset.univ : Finset (Fin n))
    let S := U.powerset
    let hit := fun (H : Finset (Finset (Fin n))) (X : Finset (Fin n)) => ∃ E ∈ H, E ⊆ X
    let tau := fun (q : ℝ) (H : Finset (Finset (Fin n))) =>
      sInf {w : ℝ | ∃ G ∈ S.powerset, ∅ ∉ G ∧ (∀ E ∈ H, hit G E) ∧ w = ∑ T ∈ G, q ^ T.card}
    tau q H ≤ q / b * ∑ T ∈ S, b ^ T.card *
      (if T.Nonempty ∧ ∃ F ∈ M (Y ∪ T), T ⊆ F then (1 : ℝ) else 0) := by
  intro U S hit tau
  let P := fun T : Finset (Fin n) => T.Nonempty ∧ ∃ F ∈ M (Y ∪ T), T ⊆ F
  let G := S.filter P
  have hG : G ∈ S.powerset := Finset.mem_powerset.mpr (Finset.filter_subset P S)
  have hne : ∅ ∉ G := by
    intro h
    exact Finset.not_nonempty_empty ((Finset.mem_filter.mp h).2.1)
  have hcover : ∀ E ∈ H, hit G E := by
    intro E hE
    obtain ⟨T, hTE, hT⟩ := hh Y E hE
    have hTS : T ∈ S := Finset.mem_powerset.mpr (Finset.subset_univ T)
    exact ⟨T, Finset.mem_filter.mpr ⟨hTS, hT⟩, hTE⟩
  calc
    tau q H ≤ ∑ T ∈ G, q ^ T.card := by
      unfold tau
      refine csInf_le ?_ ?_
      · refine ⟨0, ?_⟩
        rintro w ⟨A, _, _, _, rfl⟩
        exact Finset.sum_nonneg fun _ _ => pow_nonneg hq.le _
      · exact ⟨G, hG, hne, hcover, rfl⟩
    _ ≤ ∑ T ∈ G, q / b * b ^ T.card := by
      refine Finset.sum_le_sum fun T hT => ?_
      have hpos : 0 < T.card := Finset.card_pos.mpr (Finset.mem_filter.mp hT).2.1
      obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      rw [hr, pow_succ', pow_succ', ← mul_assoc, div_mul_cancel₀ _ (hq.trans_le hb).ne']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.le hb r) hq.le
    _ = _ := by
      rw [← Finset.mul_sum]
      unfold G
      rw [Finset.sum_filter]
      refine congrArg (fun x : ℝ => q / b * x) (Finset.sum_congr rfl fun T _ => ?_)
      by_cases hT : T.Nonempty ∧ ∃ F ∈ M (Y ∪ T), T ⊆ F
      · rw [ite_eq_left (show P T from hT), ite_eq_left hT, mul_one]
      · rw [ite_eq_right (show ¬ P T from hT), ite_eq_right hT, mul_zero]

end CoverSharedProof

namespace CoverSharedProof

open scoped Classical

lemma count {n : ℕ} (M : Finset (Finset (Fin n))) (k : ℕ)
    (hk : ∀ E ∈ M, E.card ≤ k) :
    (∑ T ∈ (Finset.univ : Finset (Fin n)).powerset,
      if T.Nonempty ∧ ∃ F ∈ M, T ⊆ F then (1 : ℝ) else 0) ≤
      4 ^ k * (M.card : ℝ) := by
  let A := (Finset.univ : Finset (Fin n)).powerset.filter
    (fun T => T.Nonempty ∧ ∃ F ∈ M, T ⊆ F)
  have sub : A ⊆ M.biUnion Finset.powerset := by
    intro T hT
    obtain ⟨F, hF, hTF⟩ := (Finset.mem_filter.mp hT).2.2
    exact Finset.mem_biUnion.mpr ⟨F, hF, Finset.mem_powerset.mpr hTF⟩
  have bound : A.card ≤ 4 ^ k * M.card := by
    calc
      A.card ≤ (M.biUnion Finset.powerset).card := Finset.card_le_card sub
      _ ≤ ∑ F ∈ M, F.powerset.card := Finset.card_biUnion_le
      _ ≤ ∑ _F ∈ M, 4 ^ k := by
        refine Finset.sum_le_sum fun F hF => ?_
        rw [Finset.card_powerset]
        exact (Nat.pow_le_pow_right (by decide : 0 < 2) (hk F hF)).trans
          (Nat.pow_le_pow_left (by decide : 2 ≤ 4) k)
      _ = 4 ^ k * M.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  rw [Finset.sum_boole]
  exact_mod_cast bound

end CoverSharedProof

theorem Conjectures.ArxivProblems.CoverShared : (∀ n : ℕ,
letI := Classical.propDecidable
let U := (Finset.univ : Finset (Fin n))
let S := U.powerset
let hit := fun (H : Finset (Finset (Fin n))) (X : Finset (Fin n)) => ∃ E ∈ H, E ⊆ X
let mass := fun (x : ℝ) (X : Finset (Fin n)) => x ^ X.card * (1-x) ^ (n-X.card)
let tau := fun (q : ℝ) (H : Finset (Finset (Fin n))) =>
  sInf {w : ℝ | ∃ G ∈ S.powerset, ∅ ∉ G ∧ (∀ E ∈ H, hit G E) ∧ w = ∑ T ∈ G, q ^ T.card}
let rankLE := fun (H : Finset (Finset (Fin n))) (r : ℕ) => ∀ E ∈ H, E.card ≤ r
let pack := fun M : Finset (Finset (Fin n)) => ∀ E ∈ M, ∀ F ∈ M, E ≠ F → Disjoint E F
let nu := fun H : Finset (Finset (Fin n)) => (H.powerset.filter pack).sup Finset.card
∀ (H : Finset (Finset (Fin n))) (k : ℕ) (q b : ℝ), ∅ ∉ H → rankLE H k → 0 < q → q ≤ b → b ≤ 1 →
tau q H ≤ q/b * 4^k * ∑ X ∈ S, mass b X * (nu (H.filter (fun E => E ⊆ X)) : ℝ)) := by
  classical
  intro n
  intro U S hit mass tau rankLE pack nu H k q b hH hk hq hqb hb
  have hb0 : 0 < b := hq.trans_le hqb
  have hqb0 := (div_pos hq hb0).le
  obtain ⟨M, hM, hhit⟩ := CoverSharedProof.greedy H hH
  let mark := fun T X : Finset (Fin n) =>
    if T.Nonempty ∧ ∃ F ∈ M X, T ⊆ F then (1 : ℝ) else 0
  have hm (X : Finset (Fin n)) : 0 ≤ mass b X :=
    mul_nonneg (pow_nonneg hb0.le _) (pow_nonneg (sub_nonneg.mpr hb) _)
  have total : ∑ X ∈ S, mass b X = 1 := CoverSharedProof.mass_total b
  have cover (Y : Finset (Fin n)) :
      tau q H ≤ q / b * ∑ T ∈ S, b ^ T.card * mark T (Y ∪ T) :=
    CoverSharedProof.cost H M q b hq hqb hhit Y
  have point (X : Finset (Fin n)) :
      (∑ T ∈ S, if T ⊆ X then mark T X else 0) ≤
      4^k * (nu (H.filter (fun E => E ⊆ X)) : ℝ) := by
    have hsize : ∀ F ∈ M X, F.card ≤ k := fun F hf =>
      hk F (Finset.mem_filter.mp ((hM X).1 hf)).1
    have hnu : (M X).card ≤ nu (H.filter (fun E => E ⊆ X)) := by
      unfold nu
      letI : DecidablePred pack := fun a => Classical.propDecidable (pack a)
      apply Finset.le_sup (f := Finset.card)
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_powerset.mpr (hM X).1, (hM X).2⟩
    calc
      _ ≤ ∑ T ∈ S, mark T X := by
        refine Finset.sum_le_sum fun T _ => ?_
        by_cases hh : T ⊆ X
        · rw [if_pos hh]
        · rw [if_neg hh]
          unfold mark
          split <;> simp
      _ ≤ 4^k * ((M X).card : ℝ) := CoverSharedProof.count (M X) k hsize
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hnu) (pow_nonneg (by norm_num) _)
  calc
    tau q H = ∑ Y ∈ S, mass b Y * tau q H := by rw [← Finset.sum_mul, total, one_mul]
    _ ≤ ∑ Y ∈ S, mass b Y * (q / b * ∑ T ∈ S, b ^ T.card * mark T (Y ∪ T)) :=
      Finset.sum_le_sum fun Y _ => mul_le_mul_of_nonneg_left (cover Y) (hm Y)
    _ = q / b * ∑ T ∈ S, ∑ Y ∈ S, mass b Y * b ^ T.card * mark T (Y ∪ T) := by
      rw [Finset.sum_comm (s := S) (t := S) (f := fun T Y => mass b Y * b ^ T.card * mark T (Y ∪ T))]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun T _ => ?_
      ring
    _ = q / b * ∑ T ∈ S, ∑ X ∈ S, mass b X * (if T ⊆ X then mark T X else 0) := by
      exact congrArg (fun z => q / b * z) (Finset.sum_congr rfl fun T _ =>
        CoverSharedProof.mass_union b T (mark T))
    _ = q / b * ∑ X ∈ S, mass b X * (∑ T ∈ S, if T ⊆ X then mark T X else 0) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ q / b * ∑ X ∈ S, mass b X * (4^k * (nu (H.filter (fun E => E ⊆ X)) : ℝ)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun X _ =>
        mul_le_mul_of_nonneg_left (point X) (hm X)) hqb0
    _ = _ := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun X _ => ?_
      ring_nf
      congr 6
