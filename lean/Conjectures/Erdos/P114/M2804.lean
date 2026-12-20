import Conjectures.Erdos.P114.M2800
import Conjectures.Erdos.P114.M0097
noncomputable section
open Polynomial MeasureTheory Set Finset
open scoped ENNReal
open EHP.Certificates.QuinticPaired
namespace EHP.HeightBands
def ordered (cap previous : ℕ) : List Band → Bool
  | [] => true
  | w::ws => decide (previous≤w.lo ∧ w.lo<w.hi ∧ w.hi≤cap) && ordered cap w.hi ws
def cells : List Band → Finset ℕ
  | [] => ∅
  | w::ws => Finset.Ico w.lo w.hi ∪ cells ws
theorem mem_cells {j : ℕ} {ws : List Band} (hj : j∈cells ws) :
    ∃ w∈ws, w.lo≤j ∧ j<w.hi := by
  induction ws with
  | nil => simp [cells] at hj
  | cons w ws ih =>
    rcases Finset.mem_union.mp hj with head|tail
    · exact ⟨w,List.mem_cons_self,Finset.mem_Ico.mp head⟩
    · obtain ⟨u,hu,hit⟩ := ih tail
      exact ⟨u,List.mem_cons_of_mem w hu,hit⟩
private theorem bounds (cap : ℕ) (ws : List Band) (previous : ℕ)
    (ok : ordered cap previous ws=true) :
    (cells ws ⊆ Finset.Ico previous cap) ∧ (cells ws).card=bandUnits ws := by
  induction ws generalizing previous with
  | nil => simp [cells,bandUnits]
  | cons w ws ih =>
    obtain ⟨⟨lo,hw,hi⟩,rest⟩ : (previous≤w.lo ∧ w.lo<w.hi ∧ w.hi≤cap) ∧ ordered cap w.hi ws=true := by
      simpa only [ordered,Bool.and_eq_true,decide_eq_true_eq] using ok
    obtain ⟨sub,card⟩ := ih w.hi rest
    have disj : Disjoint (Finset.Ico w.lo w.hi) (cells ws) := by
      apply Finset.disjoint_left.mpr
      intro j a b
      exact (not_lt_of_ge (Finset.mem_Ico.mp (sub b)).1) (Finset.mem_Ico.mp a).2
    constructor
    · intro j hj
      rcases Finset.mem_union.mp hj with h|h
      · obtain ⟨l,r⟩ := Finset.mem_Ico.mp h
        exact Finset.mem_Ico.mpr ⟨lo.trans l,r.trans_le hi⟩
      · obtain ⟨l,r⟩ := Finset.mem_Ico.mp (sub h)
        exact Finset.mem_Ico.mpr ⟨lo.trans (hw.le.trans l),r⟩
    · simp only [cells,Finset.card_union_of_disjoint disj,Nat.card_Ico,card,
        bandUnits,List.map_cons,List.sum_cons]
theorem sum_hits (cap : ℕ) (ws : List Band) (ok : ordered cap 0 ws=true) :
    ∑ j ∈ range cap, (if j∈cells ws then 1 else 0 : ℕ) = bandUnits ws := by
  obtain ⟨sub,card⟩ := bounds cap ws 0 ok
  have s : cells ws ⊆ range cap := fun j hj => mem_range.mpr (Finset.mem_Ico.mp (sub hj)).2
  rw [Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr s]
  exact card
end EHP.HeightBands
namespace EHP
theorem lineDeficit_ge_height_bands (p : ℂ[X]) (hp : p.Monic) (hn : 2≤p.natDegree)
    (hc : IsCentered p) (N H cap : ℕ) (hN : 0<N) (hH : 0<H)
    (two one : ℕ→List Band)
    (sorted : ∀ i<N, HeightBands.ordered cap 0 (two i)=true ∧ HeightBands.ordered cap 0 (one i)=true)
    (hits : ∀ i<N, ∀ θ∈Ioo ((i:ℝ)*(Real.pi/N)) (((i+1:ℕ):ℝ)*(Real.pi/N)),
       (∀ w∈two i, ∀ h∈Ioo ((w.lo:ℝ)*(1/H)) ((w.hi:ℝ)*(1/H)),
           missingSlicePair p θ h=1 ∧ missingSlicePair p θ (-h)=1) ∧
       (∀ w∈one i, ∀ h∈Ioo ((w.lo:ℝ)*(1/H)) ((w.hi:ℝ)*(1/H)),
           missingSlicePair p θ h=1 ∨ missingSlicePair p θ (-h)=1)) :
    (Real.pi/N) * ((1/(H:ℝ)) * ((∑i∈range N, (bandUnits (two i)+bandUnits (one i)):ℕ):ℝ))
      ≤ lineDeficit p := by
  let counts (i j : ℕ) : ℕ := (if j∈HeightBands.cells (two i) then 1 else 0) +
    (if j∈HeightBands.cells (one i) then 1 else 0)
  have step : 0 ≤ 1/(H:ℝ) := by positivity
  have cover : (N:ℝ)*(Real.pi/N) = Real.pi/(1:ℕ) := by
    simp only [Nat.cast_one,div_one]
    field_simp [show (N:ℝ)≠0 by exact_mod_cast hN.ne']
  have area := lineDeficit_ge_sector_grid p hp hn hc 1 (by decide) N cap _ _ (by positivity) step cover counts (by
    intro i hi j _ θ t h hh
    have inside (w : Band) (l : w.lo≤j) (r : j<w.hi) :
        h∈Ioo ((w.lo:ℝ)*(1/H)) ((w.hi:ℝ)*(1/H)) :=
      ⟨(mul_le_mul_of_nonneg_right (by exact_mod_cast l) step).trans_lt hh.1,
       hh.2.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt r) step)⟩
    obtain ⟨both,either⟩ := hits i hi θ t
    have cert : HeightPairCertificate p θ h (decide (j∈HeightBands.cells (two i)))
        (decide (j∈HeightBands.cells (one i))) := by
      constructor
      · intro yes
        obtain ⟨w,hw,l,r⟩ := HeightBands.mem_cells (of_decide_eq_true yes)
        exact both w hw h (inside w l r)
      · intro yes
        obtain ⟨w,hw,l,r⟩ := HeightBands.mem_cells (of_decide_eq_true yes)
        exact either w hw h (inside w l r)
    have mass := cert.count_le
    by_cases hb : j∈HeightBands.cells (two i) <;> by_cases ho : j∈HeightBands.cells (one i) <;>
      first | (simp [counts,pairedSectorCount,hb,ho]; done) |
        simpa [counts,pairedSectorCount,hb,ho] using mass)
  have widths (i : ℕ) (hi : i∈range N) : ∑j∈range cap,(counts i j:ℝ) =
      ((bandUnits (two i)+bandUnits (one i):ℕ):ℝ) := by
    obtain ⟨a,b⟩ := sorted i (mem_range.mp hi)
    have he : ∑ j∈range cap, counts i j = bandUnits (two i)+bandUnits (one i) := by
      simp only [counts,sum_add_distrib,HeightBands.sum_hits cap _ a,HeightBands.sum_hits cap _ b]
    exact_mod_cast he
  apply le_trans _ area
  apply le_of_eq
  congr 1
  rw [Nat.cast_sum,mul_sum]
  exact sum_congr rfl (fun i hi => by rw [widths i hi])
end EHP
