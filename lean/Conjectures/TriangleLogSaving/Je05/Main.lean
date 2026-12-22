import Conjectures.TriangleLogSaving.Je05.Core0
import Conjectures.TriangleLogSaving.Je05.Inj

namespace Je05
open Finset

/-- CORE1 (δ ≠ 0), proved in `Core1` -/
def Core1Prop : Prop := ∀ (e : ℕ), e < 173 → ∀ (Bad : Finset ℕ), Bad ⊆ range 173 → e ∉ Bad →
    (∀ i ∈ Bad, ∀ j ∈ Bad, i ≠ j → (cellT i ∩ cellT j).Nonempty) → ∀ (d : ℕ → ℝ) (δ : ℝ), δ ≠ 0 →
    ∑ x ∈ range 171, d x = 2*δ → (∀ i < 173, i ≠ e → i ∉ Bad → ∑ x ∈ cellT i, d x = δ) →
    ((range 171).filter (fun x => d x = 0)).card ≤ 3

lemma signed_sum {U : Finset ℕ} (hU : U ⊆ range 171) (f : ℕ → ℝ) :
    ∑ x ∈ range 171, (if x ∈ U then -f x else f x) =
      ∑ x ∈ range 171, f x - 2 * ∑ x ∈ U, f x := by
  have h1 : ∑ x ∈ range 171, (if x ∈ U then -f x else f x) =
      ∑ x ∈ range 171, f x - 2 * ∑ x ∈ range 171, (if x ∈ U then f x else 0) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  rw [h1, ← sum_filter, filter_mem_eq_inter, inter_eq_right.2 hU]

lemma read_split {U : Finset ℕ} (hU : U ⊆ range 171) {w v : ℕ → ℝ}
    (h : (∑ x ∈ range 171, if x ∈ U then -w x else w x)^2 =
      (∑ x ∈ range 171, if x ∈ U then -v x else v x)^2) :
    (∑ x ∈ range 171, (w x - v x) - 2 * ∑ x ∈ U, (w x - v x)) *
      (∑ x ∈ range 171, (w x + v x) - 2 * ∑ x ∈ U, (w x + v x)) = 0 := by
  rw [signed_sum hU, signed_sum hU] at h
  simp only [sum_sub_distrib, sum_add_distrib]
  have := sq_eq_sq_iff_eq_or_eq_neg.1 h
  rcases this with h' | h'
  · apply mul_eq_zero_of_left; linarith
  · apply mul_eq_zero_of_right; linarith

theorem main (h1 : Core1Prop) : (
open scoped Classical in
let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let D := Finset.range 171
let tape : ℕ := 28909130065363589940378769380178242605963801500926375613279547741418311631938536238484260256027709690487399551283567147631629599043244397044646018938410129130422655221269790849745482387284177593992302011068400732346266456358572011624251469484379390577978019585792297794639172766306851433070970475199572450327100560581036369836931443663009823367666850489308542227658522616775960384338823771191503617273436925122836687897686165554685600295902662276055705833424102417353514153707000572002419421512369303731723071612667607976469312121512504160129159566222391732301699881804105496446245435927708787532072497141480383066235272006951654883818677244287573591876463442064544908689820725566321042813635790525023862872384984365209477469437552654082761542477326312394415300299280180614928859466523451196042438867661999573601358591046384559313589118685010791612177482690644788289325223573316624396764286956961629049078217186946810653386496001580964013947879229216984358693247100468101063043582858396585539198682652298622385859279541183047032969598932969369527645500652730495078761210960920143389025359258407414598973709643983404715123951543338266742966989763628411500861998516474815607682134607238429772363992932177672668267064324983964187801249230449871069150028
let cell := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 3, (tape / 2^(24*i + 8*j)) % 256 = x+1
let base := (Finset.range 173).image cell
base.card = 173 ∧
  ∀ E ∈ base, ∀ w v : ℕ → ℝ, good D w → good D v →
    (∃ i ∈ D, w i ≠ v i) →
    (∀ U ∈ base.erase E, sq D U w = sq D U v) →
    let r := (D.filter fun x => 0 < w x + v x).card
    r ≤ 6 ∨ 168 ≤ r) := by
  intro good sq D tape cell base
  have hcell : ∀ i < 173, cell i = cellT i := by
    intro i hi
    ext x
    simp only [cell, D, mem_filter, mem_range]
    constructor
    · rintro ⟨hx, j, hj, hb⟩
      exact ((cells_facts hi).2 x hx).2 ⟨j, hj, hb⟩
    · intro hx
      have hx' := (cells_facts hi).1 x hx
      obtain ⟨j, hj, hb⟩ := ((cells_facts hi).2 x hx').1 hx
      exact ⟨hx', j, hj, hb⟩
  have hinj : Set.InjOn cell (range 173) := by
    intro i hi j hj h
    have hi' := mem_range.1 hi
    have hj' := mem_range.1 hj
    rw [hcell i hi', hcell j hj'] at h
    exact cellT_inj hi' hj' h
  have hcard : base.card = 173 := by
    show ((range 173).image cell).card = 173
    rw [card_image_of_injOn hinj, card_range]
  refine ⟨hcard, ?_⟩
  intro E hE w v hw hv hne hread
  show ((range 171).filter fun x => 0 < w x + v x).card ≤ 6 ∨
    168 ≤ ((range 171).filter fun x => 0 < w x + v x).card
  obtain ⟨e, he, rfl⟩ := mem_image.1 hE
  have he' := mem_range.1 he
  set dT := ∑ x ∈ range 171, (w x - v x) with hdT
  set mT := ∑ x ∈ range 171, (w x + v x) with hmT
  have hcond : ∀ i < 173, i ≠ e →
      (dT - 2 * ∑ x ∈ cellT i, (w x - v x)) * (mT - 2 * ∑ x ∈ cellT i, (w x + v x)) = 0 := by
    intro i hi hie
    have hmem : cellT i ∈ base.erase (cell e) := by
      rw [mem_erase]
      refine ⟨?_, ?_⟩
      · rw [← hcell i hi]
        intro h
        exact hie (hinj (mem_range.2 hi) he h)
      · exact mem_image.2 ⟨i, mem_range.2 hi, hcell i hi⟩
    exact read_split (cellT_sub hi) (hread _ hmem)
  have hw0 : ∀ x ∈ range 171, 0 ≤ w x := hw.1
  have hv0 : ∀ x ∈ range 171, 0 ≤ v x := hv.1
  set Bad := (range 173).filter (fun i => i ≠ e ∧ dT - 2 * ∑ x ∈ cellT i, (w x - v x) ≠ 0)
    with hBad
  have hBm : ∀ i ∈ Bad, mT = 2 * ∑ x ∈ cellT i, (w x + v x) := by
    intro i hi
    rw [mem_filter, mem_range] at hi
    have := hcond i hi.1 hi.2.1
    have h2 := (mul_eq_zero.1 this).resolve_left hi.2.2
    linarith
  by_cases hdisj : ∃ i ∈ Bad, ∃ j ∈ Bad, i ≠ j ∧ Disjoint (cellT i) (cellT j)
  · left
    obtain ⟨i, hi, j, hj, hij, hd⟩ := hdisj
    have hi' : i < 173 := mem_range.1 (mem_filter.1 hi).1
    have hj' : j < 173 := mem_range.1 (mem_filter.1 hj).1
    have hsub : cellT i ∪ cellT j ⊆ range 171 := union_subset (cellT_sub hi') (cellT_sub hj')
    have hU : ∑ x ∈ cellT i ∪ cellT j, (w x + v x) = mT := by
      rw [sum_union hd]
      have := hBm i hi
      have := hBm j hj
      linarith
    have hrest : ∑ x ∈ range 171 \ (cellT i ∪ cellT j), (w x + v x) = 0 := by
      have := sum_sdiff hsub (f := fun x => w x + v x)
      linarith
    have hz := (sum_eq_zero_iff_of_nonneg (fun x hx => add_nonneg
      (hw0 x (mem_sdiff.1 hx).1) (hv0 x (mem_sdiff.1 hx).1))).1 hrest
    calc ((range 171).filter fun x => 0 < w x + v x).card
        ≤ (cellT i ∪ cellT j).card := by
          apply card_le_card
          intro x hx
          rw [mem_filter] at hx
          by_contra hxn
          have := hz x (mem_sdiff.2 ⟨hx.1, hxn⟩)
          linarith [hx.2]
      _ ≤ (cellT i).card + (cellT j).card := card_union_le _ _
      _ ≤ 6 := by linarith [cellT_card hi', cellT_card hj']
  · right
    have hpw : ∀ i ∈ Bad, ∀ j ∈ Bad, i ≠ j → (cellT i ∩ cellT j).Nonempty := by
      intro i hi j hj hij
      rw [← not_disjoint_iff_nonempty_inter]
      intro hd
      exact hdisj ⟨i, hi, j, hj, hij, hd⟩
    have hBsub : Bad ⊆ range 173 := filter_subset _ _
    have heB : e ∉ Bad := by
      intro h
      exact (mem_filter.1 h).2.1 rfl
    have hc : ∀ i < 173, i ≠ e → i ∉ Bad → ∑ x ∈ cellT i, (w x - v x) = dT / 2 := by
      intro i hi hie hib
      have : ¬ (i ≠ e ∧ dT - 2 * ∑ x ∈ cellT i, (w x - v x) ≠ 0) := by
        intro h
        exact hib (mem_filter.2 ⟨mem_range.2 hi, h⟩)
      have h2 : dT - 2 * ∑ x ∈ cellT i, (w x - v x) = 0 := by
        by_contra h3
        exact this ⟨hie, h3⟩
      linarith
    have hzeros : (∀ x ∈ range 171, w x - v x = 0) ∨
        ((range 171).filter (fun x => w x - v x = 0)).card ≤ 3 := by
      by_cases hδ : dT / 2 = 0
      · apply core0 e he' Bad hBsub heB hpw (fun x => w x - v x)
        · show dT = 0
          linarith
        · intro i hi hie hib
          rw [hc i hi hie hib, hδ]
      · right
        exact h1 e he' Bad hBsub heB hpw (fun x => w x - v x) (dT / 2) hδ (by ring) hc
    rcases hzeros with h0 | h3
    · exfalso
      obtain ⟨i, hi, hwv⟩ := hne
      exact hwv (by linarith [h0 i hi])
    · have hsub : (range 171).filter (fun x => ¬ (w x - v x = 0)) ⊆
          (range 171).filter (fun x => 0 < w x + v x) := by
        intro x hx
        rw [mem_filter] at hx ⊢
        refine ⟨hx.1, ?_⟩
        have a := hw0 x hx.1
        have b := hv0 x hx.1
        by_contra hn
        apply hx.2
        linarith
      have htot := card_filter_add_card_filter_not (s := range 171)
        (fun x => w x - v x = 0)
      rw [card_range] at htot
      have := card_le_card hsub
      omega

end Je05
