import Mathlib
import Conjectures.ArxivProblems.CoverBilltail
import Conjectures.ArxivProblems.CoverJointabsence

/- We prove the needed sampling estimate directly by the first meeting in a greedy packing. Then we integrate the assumed inequality over positive heights and average over Bernoulli restrictions. We reuse the product-measure facts from our earlier Billtail and Jointabsence submissions. -/

/- Greedily scan the edges in a fixed order. Forcing an edge E into a
sample must make some chosen edge F meet it. Take the first such F.
It remains chosen if we force only its trace on E. -/
namespace SampleCover
open Finset
open scoped Classical
abbrev Fam (ι : Type) := Finset (Finset ι)
variable {ι : Type} [DecidableEq ι]

def Pack (M : Fam ι) := ∀ E ∈ M, ∀ F ∈ M, E ≠ F → Disjoint E F

def Plan (H : Fam ι) (M : Finset ι → Fam ι) :=
  (∀ X, Pack (M X) ∧ M X ⊆ H ∧ ∀ E ∈ M X, E ⊆ X) ∧
  ∀ X, ∀ E ∈ H, E.Nonempty → ∃ T ∈ E.powerset, T.Nonempty ∧ ∃ F ∈ M (X ∪ T), T ⊆ F

lemma greedy (H : Fam ι) : ∃ M, Plan H M := by
  classical
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    rcases H.eq_empty_or_nonempty with he|⟨D,hd⟩
    · subst H
      exact ⟨fun _ => ∅,by simp [Plan,Pack]⟩
    let K := H.erase D
    let J := K.filter (Disjoint D)
    have h1 : K ⊂ H := erase_ssubset hd
    have h2 : J ⊂ H := Finset.ssubset_of_subset_of_ssubset (filter_subset _ _) h1
    obtain ⟨P,hP⟩ := ih K h1
    obtain ⟨Q,hQ⟩ := ih J h2
    let M (X : Finset ι) := if D ⊆ X then insert D (Q X) else P X
    refine ⟨M,?_,?_⟩
    · intro X
      unfold M
      split
      · rename_i hx
        obtain ⟨pq,sq,rq⟩ := hQ.1 X
        refine ⟨?_,insert_subset hd (sq.trans h2.1),?_⟩
        · intro E hE F hF ne
          rcases mem_insert.mp hE with rfl|he <;> rcases mem_insert.mp hF with rfl|hf
          · exact False.elim (ne rfl)
          · exact (mem_filter.mp (sq hf)).2
          · exact (mem_filter.mp (sq he)).2.symm
          exact pq E he F hf ne
        intro F hf
        rcases mem_insert.mp hf with rfl|h
        · exact hx
        exact rq F h
      exact ⟨(hP.1 X).1,(hP.1 X).2.1.trans h1.1,(hP.1 X).2.2⟩
    intro X E he hn
    by_cases full : D ⊆ X ∪ E
    · by_cases dis : Disjoint D E
      · have ds : D ⊆ X := by
          intro i hi
          exact (mem_union.mp (full hi)).resolve_right (disjoint_left.mp dis hi)
        have ne : E ≠ D := by
          rintro rfl
          obtain ⟨v,hv⟩ := hn
          exact disjoint_left.mp dis hv hv
        have ej : E ∈ J := mem_filter.mpr ⟨mem_erase.mpr ⟨ne,he⟩,dis⟩
        obtain ⟨T,ht,hnt,F,hf,sf⟩ := hQ.2 X E ej hn
        refine ⟨T,ht,hnt,F,?_,sf⟩
        unfold M; rw [ite_eq_left (ds.trans (subset_union_left (s₂:=T)))]
        exact mem_insert_of_mem hf
      have hs : D ⊆ X ∪ (D ∩ E) := by
        intro i hi
        exact mem_union.mpr ((mem_union.mp (full hi)).imp_right (fun h => mem_inter.mpr ⟨hi,h⟩))
      refine ⟨D ∩ E,mem_powerset.mpr inter_subset_right,?_,D,?_,inter_subset_left⟩
      · obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp dis
        exact ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩
      unfold M; rw [ite_eq_left hs]
      exact mem_insert_self ..
    have ne : E ≠ D := fun e => full (e ▸ subset_union_right)
    obtain ⟨T,ht,hnt,F,hf,sf⟩ := hP.2 X E (mem_erase.mpr ⟨ne,he⟩) hn
    have hnt' : ¬D ⊆ X ∪ T := fun h => full (h.trans (union_subset_union (Subset.refl _) (mem_powerset.mp ht)))
    exact ⟨T,ht,hnt,F,by unfold M; rw [ite_eq_right hnt']; exact hf,sf⟩
end SampleCover

namespace SampleCover
open Finset RevealBill
open scoped Classical
noncomputable section
variable {ι : Type} [DecidableEq ι] [Fintype ι] {b : ℝ}

def av (b : ℝ) (f : Finset ι → ℝ) := avg b f ∅ univ

lemma formula (b : ℝ) (f : Finset ι → ℝ) :
    av b f = ∑ X ∈ (univ : Finset ι).powerset,
      b^X.card * (1-b)^(Fintype.card ι-X.card) * f X := by
  simp [av,avg]

lemma av_const (b c : ℝ) : av b (fun _ : Finset ι => c) = c := by
  have h (R : Finset ι) (X : Finset ι) : avg b (fun _ => c) X R = c := by
    induction R using Finset.strongInductionOn generalizing X with
    | _ R ih =>
      rcases R.eq_empty_or_nonempty with rfl|⟨i,hi⟩
      · simp [avg]
      rw [split_avg _ _ _ _ i hi,ih _ (erase_ssubset hi),ih _ (erase_ssubset hi)]
      ring
  exact h _ _

lemma av_mono (hb : 0 ≤ b) (hu : b ≤ 1) {f g : Finset ι → ℝ} (h : ∀ X, f X ≤ g X) :
    av b f ≤ av b g := by
  rw [formula,formula]
  apply sum_le_sum
  intro X _
  exact mul_le_mul_of_nonneg_left (h _) (mul_nonneg (pow_nonneg hb _) (pow_nonneg (sub_nonneg.mpr hu) _))

lemma av_sum {α : Type} (b : ℝ) (s : Finset α) (f : α → Finset ι → ℝ) :
    av b (fun X => ∑ i ∈ s, f i X) = ∑ i ∈ s, av b (f i) := by
  simp only [formula,mul_sum]
  rw [sum_comm]

lemma force_one (hb : 0 ≤ b) (hu : b ≤ 1) (f : Finset ι → ℝ) (hf : ∀ X, 0 ≤ f X)
    (i : ι) : b * av b (fun X => f (insert i X)) ≤ av b f := by
  let U := (univ : Finset ι)
  have eq (X : Finset ι) (R : Finset ι) :
      avg b (fun Y => f (insert i Y)) X R = avg b f (insert i X) R := by
    simp [avg,insert_union]
  have hn : 0 ≤ avg b f ∅ (U.erase i) := by
    apply sum_nonneg
    intro X _
    exact mul_nonneg (mul_nonneg (pow_nonneg hb _) (pow_nonneg (sub_nonneg.mpr hu) _)) (hf _)
  unfold av
  rw [split_avg _ _ _ _ i (mem_univ i),split_avg b f ∅ _ i (mem_univ i),eq,eq,insert_idem]
  dsimp [U] at hn
  linarith [mul_nonneg (sub_nonneg.mpr hu) hn]

lemma force (hb : 0 ≤ b) (hu : b ≤ 1) (f : Finset ι → ℝ) (hf : ∀ X, 0 ≤ f X)
    (T : Finset ι) : b^T.card * av b (fun X => f (X ∪ T)) ≤ av b f := by
  induction T using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i T hi ih =>
    have hh := ih (fun Y => f (insert i Y)) (fun Y => hf _)
    simp only [union_insert,card_insert_of_notMem hi,pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left hh hb).trans (force_one hb hu f hf i)
end
end SampleCover

namespace SampleCover
open Finset
open scoped Classical
noncomputable section
variable {ι : Type} [DecidableEq ι] [Fintype ι] {H : Fam ι} {k : ℕ} {q b : ℝ}
    {M : Finset ι → Fam ι}

def samples (M : Finset ι → Fam ι) (X : Finset ι) :=
  (M X).biUnion (fun E => E.powerset)
def pick (M : Finset ι → Fam ι) (T X : Finset ι) :=
  if T ∈ samples M X then (1:ℝ) else 0
lemma pick_nn (M : Finset ι → Fam ι) (T X : Finset ι) : 0 ≤ pick M T X := by
  unfold pick; split <;> norm_num

def cutset (M : Finset ι → Fam ι) (k : ℕ) (b : ℝ) :=
  (univ : Finset ι).powerset.filter (fun T => T.Nonempty ∧
    1 ≤ 2^k * av b (fun X => pick M T (X ∪ T)))

lemma covers (hp : Plan H M) (hem : ∅ ∉ H) (hr : ∀ E ∈ H, E.card ≤ k)
    (hb : 0 ≤ b) (hu : b ≤ 1) (E) (he : E ∈ H) :
    ∃ T ∈ cutset M k b, T ⊆ E := by
  let A := E.powerset.erase ∅
  let f := fun T X => pick M T (X ∪ T)
  have hn : E.Nonempty := nonempty_iff_ne_empty.mpr (fun e => hem (e ▸ he))
  have ha : A.Nonempty := ⟨E,mem_erase.mpr ⟨hn.ne_empty,mem_powerset.mpr (Subset.refl _)⟩⟩
  have g (X : Finset ι) : 1 ≤ ∑ T ∈ A, f T X := by
    obtain ⟨T,ht,hT,F,hf,hsub⟩ := hp.2 X E he hn
    have mt : T ∈ samples M (X ∪ T) := mem_biUnion.mpr ⟨F,hf,mem_powerset.mpr hsub⟩
    calc
      (1:ℝ) = f T X := (ite_eq_left mt).symm
      _ ≤ _ := single_le_sum (f:=fun U => f U X) (fun U _ => pick_nn M U (X ∪ U)) (show T ∈ A from mem_erase.mpr ⟨hT.ne_empty,ht⟩)
  have h := av_mono hb hu g
  rw [av_const,av_sum b A f] at h
  obtain ⟨T,ht,hm⟩ := exists_max_image A (fun T => av b (f T)) ha
  have hx : (A.card:ℝ) ≤ 2^k := by
    exact_mod_cast ((card_le_card (erase_subset ∅ E.powerset)).trans
      ((card_powerset E).le.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (hr E he))))
  have ht' := mem_erase.mp ht
  refine ⟨T,mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), nonempty_iff_ne_empty.mpr ht'.1,?_⟩,
    mem_powerset.mp ht'.2⟩
  have hv : 0 ≤ av b (f T) := (av_const (ι:=ι) b 0).symm.le.trans
    (av_mono hb hu (fun _ => pick_nn ..))
  have hh := h.trans (sum_le_sum hm)
  rw [sum_const,nsmul_eq_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right hx hv)

lemma single_cost (hq : 0 < q) (hle : q ≤ b) (hu : b ≤ 1) {T : Finset ι}
    (ht : T ∈ cutset M k b) :
    q^T.card ≤ q/b*2^k * av b (pick M T) := by
  have hb := hq.trans_le hle
  obtain ⟨hn,ha⟩ := (mem_filter.mp ht).2
  have hd : q^T.card ≤ q/b * b^T.card := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.mpr hn).ne'
    rw [hj,pow_succ,pow_succ,← mul_assoc,div_mul_eq_mul_div]
    field_simp
    gcongr
  have hh := force hb.le hu (pick M T) (pick_nn M T) T
  apply hd.trans
  calc
    _ ≤ q/b * b^T.card * (2^k * av b (fun X => pick M T (X ∪ T))) :=
        le_mul_of_one_le_right (by positivity) ha
    _ = q/b * 2^k * (b^T.card * av b (fun X => pick M T (X ∪ T))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)
end
end SampleCover

namespace SampleCover
open Finset
open scoped Classical
noncomputable section
variable {ι : Type} [DecidableEq ι] [Fintype ι] {H : Fam ι} {k : ℕ} {q : ℝ}
    {M : Finset ι → Fam ι}

lemma av_mul (q c : ℝ) (f : Finset ι → ℝ) :
    av q (fun X => c*f X) = c*av q f := by
  rw [formula,formula,mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

lemma sample_count (hp : Plan H M) (hr : ∀ E ∈ H, E.card ≤ k)
    (G : Fam ι) (X : Finset ι) : (∑ T ∈ G, pick M T X) ≤ 2^k * ((M X).card:ℝ) := by
  have h : (samples M X).card ≤ 2^k * (M X).card := by
    apply le_trans card_biUnion_le
    have hh := sum_le_sum (s:=M X) (f:=fun T => T.powerset.card) (g:=fun _ => 2^k)
      (fun T hT => (card_powerset T).le.trans
        (Nat.pow_le_pow_right (by decide : 0 < 2) (hr T ((hp.1 X).2.1 hT))))
    simpa [mul_comm] using hh
  unfold pick
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have hs : G.filter (fun T => T ∈ samples M X) ⊆ samples M X := fun T ht => (mem_filter.mp ht).2
  exact_mod_cast (card_le_card hs).trans h

lemma budget (hem : ∅ ∉ H) (hr : ∀ E ∈ H, E.card ≤ k)
    (hq : 0 < q) (hu : q ≤ 1) :
    ∃ M, Plan H M ∧ ∃ G : Fam ι, ∅ ∉ G ∧ (∀ E ∈ H, ∃ T ∈ G, T ⊆ E) ∧
      (∑ T ∈ G, q^T.card) ≤ 4^k * av q (fun X => ((M X).card : ℝ)) := by
  obtain ⟨M,hM⟩ := greedy H
  let G := cutset M k q
  refine ⟨M,hM,G,(fun h => (mem_filter.mp h).2.1.ne_empty rfl),
    covers hM hem hr hq.le hu,?_⟩
  calc
    _ ≤ ∑ T ∈ G, q/q*2^k*av q (pick M T) :=
      sum_le_sum fun T ht => single_cost hq le_rfl hu ht
    _ = 2^k * av q (fun X => ∑ T ∈ G, pick M T X) := by
      rw [div_self hq.ne',one_mul,←mul_sum,av_sum q G (pick M)]
    _ ≤ 2^k * av q (fun X => 2^k*((M X).card:ℝ)) :=
      mul_le_mul_of_nonneg_left (av_mono hq.le hu (sample_count hM hr G)) (by positivity)
    _ = _ := by rw [av_mul,←mul_assoc,←mul_pow]; norm_num
end
end SampleCover

namespace TiltLine
open Finset MeasureTheory
noncomputable section

def bar (a b c : ℝ) := (Set.Ioc a b).indicator (fun _ : ℝ => c)
lemma ibar (a b c : ℝ) : Integrable (bar a b c) := by
  unfold bar
  exact (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
lemma area {a b : ℝ} (c : ℝ) (h : a ≤ b) : ∫ z, bar a b c z = (b-a) * c := by
  rw [bar,integral_indicator measurableSet_Ioc,setIntegral_const,
    Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr h),smul_eq_mul]

lemma integrate {ι α : Type} (P : Finset ι) (V : Finset α) (r a b : ι → ℝ)
    (u : ι → α → ℝ) (hr : ∀ i, 0 ≤ r i) (hu : ∀ i j, 0 ≤ u i j ∧ u i j ≤ r i)
    (d : ℝ) (hd : 0 < d)
    (hyp : ∀ z : ℝ, 0 < z →
      (∑ i ∈ P, (if z ≤ r i / d then a i else 0)) ≤
      ∑ i ∈ P, ∑ j ∈ V, if u i j < z ∧ z ≤ r i then b i else 0) :
    (∑ i ∈ P, r i / d * a i) ≤ ∑ i ∈ P, ∑ j ∈ V, (r i-u i j) * b i := by
  let F := fun z => ∑ i ∈ P, bar 0 (r i/d) (a i) z
  let G := fun z => ∑ i ∈ P, ∑ j ∈ V, bar (u i j) (r i) (b i) z
  have hg (i) : Integrable (fun z => ∑ j ∈ V, bar (u i j) (r i) (b i) z) :=
    integrable_finsetSum _ (fun _ _ => ibar ..)
  have H : F ≤ G := by
    intro z
    by_cases hz : 0 < z
    · have hx (i j) : bar (u i j) (r i) (b i) z =
          if u i j < z ∧ z ≤ r i then b i else 0 := by
        simp [bar,Set.indicator,Set.mem_Ioc]
      have hy (i) : bar 0 (r i/d) (a i) z = if z ≤ r i/d then a i else 0 := by
        simp [bar,Set.indicator,Set.mem_Ioc,hz]
      simpa only [F,G,hx,hy] using hyp z hz
    have hx (i j) : ¬ u i j < z := fun e => hz ((hu i j).1.trans_lt e)
    simp [F,G,bar,Set.indicator,Set.mem_Ioc,hz,hx]
  have comp := integral_mono (show Integrable F from integrable_finsetSum _ (fun _ _ => ibar ..))
    (show Integrable G from integrable_finsetSum _ (fun i _ => hg i)) H
  unfold F G at comp
  rw [integral_finsetSum P (fun _ _ => ibar ..),integral_finsetSum P (fun i _ => hg i)] at comp
  have h1 (i) := area (a i) (div_nonneg (hr i) hd.le)
  have h2 (i) : (∫ z, ∑ j ∈ V, bar (u i j) (r i) (b i) z) =
      ∑ j ∈ V, (r i-u i j)*b i := by
    rw [integral_finsetSum V (fun _ _ => ibar ..)]
    exact sum_congr rfl (fun j _ => area _ (hu i j).2)
  simpa only [h1,h2,sub_zero] using comp
end
end TiltLine

namespace TiltLine
open Finset SampleCover
open scoped Classical
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℝ}
abbrev P (ι : Type) [Fintype ι] := (univ : Finset ι).powerset

def onSet (X V : Finset ι) := if X ⊆ V then (1:ℝ) else 0
lemma on_av (q : ℝ) (X : Finset ι) : av q (onSet X) = q^X.card := by
  have h := PrivateHits.cylinder (fun _ => q) X ∅ (disjoint_empty_right _)
  simp only [prod_const,card_empty,pow_zero,mul_one,disjoint_empty_right,and_true] at h
  rw [formula,h]
  rw [sum_filter]
  apply sum_congr rfl
  intro Y _
  rw [card_sdiff_of_subset (subset_univ Y),card_univ]
  unfold onSet
  split <;> simp

def localCost (R : Finset ι → ℝ) (X V : Finset ι) :=
  ∑ v ∈ V, (R X - R (insert v X))

lemma cost_av (R : Finset ι → ℝ) (X : Finset ι) (q : ℝ) :
    av q (fun V => if X ⊆ V then localCost R X V else 0) =
    q^X.card * q * localCost R X univ := by
  let d := fun v => R X - R (insert v X)
  have eq (V : Finset ι) :
      (if X ⊆ V then localCost R X V else 0) = ∑ v, d v * onSet (insert v X) V := by
    by_cases hs : X ⊆ V
    · rw [ite_eq_left hs]
      simpa [onSet,hs,d,localCost,insert_subset_iff,←sum_filter] using
        (sum_filter (s:=univ) (fun i => i ∈ V) d)
    simp [onSet,insert_subset_iff,hs]
  simp_rw [eq]
  rw [av_sum q univ (fun v V => d v * onSet (insert v X) V)]
  unfold localCost
  rw [mul_sum]
  apply sum_congr rfl
  intro v _
  rw [av_mul,on_av]
  unfold d
  by_cases h : v ∈ X
  · simp [insert_eq_of_mem h]
  rw [card_insert_of_notMem h,pow_succ,mul_comm]

lemma control {G : Fam ι} {k : ℕ} (hq : 0 < q) (hu : q ≤ 1)
    (X : Finset ι) (m : Finset ι → ℝ) (hm : ∀ V, 0 ≤ m V)
    (h0 : ∅ ∉ G) (hr : ∀ E ∈ G, E.card ≤ k)
    (bill : ℝ) (hb : ∀ D : Fam ι, ∅ ∉ D → (∀ E ∈ G, ∃ T ∈ D, T ⊆ E) → bill ≤ ∑ T ∈ D, q^T.card)
    (hmax : ∀ V, X ⊆ V → ∀ M : Fam ι, Pack M → M ⊆ G → (∀ E ∈ M, E ⊆ V) → (M.card:ℝ) ≤ m V) :
    q^X.card * bill ≤ 4^k * av q (fun V => if X ⊆ V then m V else 0) := by
  obtain ⟨M,hM,D,hD,hc,hprice⟩ := budget h0 hr hq hu
  let f (V : Finset ι) := if X ⊆ V then m V else 0
  have hn (V) : 0 ≤ f V := by unfold f; split; exact hm V; exact le_rfl
  have hh (Y : Finset ι) : ((M Y).card:ℝ) ≤ f (Y ∪ X) := by
    rw [show f (Y ∪ X) = m (Y ∪ X) from ite_eq_left subset_union_right]
    obtain ⟨hp,hs,he⟩ := hM.1 Y
    exact hmax _ subset_union_right _ hp hs (fun E h => (he E h).trans subset_union_left)
  calc
    _ ≤ q^X.card * (4^k * av q (fun Y => ((M Y).card : ℝ))) :=
      mul_le_mul_of_nonneg_left ((hb _ hD hc).trans hprice) (by positivity)
    _ = 4^k * (q^X.card * av q (fun Y => ((M Y).card : ℝ))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (av_mono hq.le hu hh) (by positivity : 0 ≤ q^X.card)).trans
        (force hq.le hu f hn X)) (by positivity)
end
end TiltLine

namespace TiltLine
open Finset SampleCover
open scoped Classical
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} {q L : ℝ}
lemma collect_av (q : ℝ) (c : Finset ι → ℝ) (f : Finset ι → Finset ι → ℝ) :
    av q (fun V => ∑ X ∈ V.powerset, c X * f X V) =
      ∑ X ∈ P ι, c X * av q (fun V => if X ⊆ V then f X V else 0) := by
  have hx (V : Finset ι) :
      (∑ X ∈ V.powerset, c X*f X V) =
        ∑ X ∈ P ι, c X * (if X ⊆ V then f X V else 0) := by
    have hh : V.powerset = (P ι).filter (· ⊆ V) := by
      ext X
      simp [P]
    rw [hh,sum_filter]
    apply sum_congr rfl
    intro X _
    split <;> simp
  simp_rw [hx]
  rw [av_sum q (P ι) (fun X V => c X * (if X ⊆ V then f X V else 0))]
  exact sum_congr rfl (fun _ _ => av_mul ..)

lemma combine (hq : 0 < q) (hu : q ≤ 1) (hL : 0 ≤ L)
    (R bill : Finset ι → ℝ) (m : Finset ι → Finset ι → ℝ)
    (hr : ∀ X, 0 ≤ R X) (hm : ∀ X V, 0 ≤ m X V)
    (pay : ∀ X, 0 < R X →
      q^X.card * bill X ≤ 4^k * av q (fun V => if X ⊆ V then m X V else 0))
    (hc : ∀ V : Finset ι,
      2^(7*k) * (∑ X ∈ V.powerset, L^X.card * R X * m X V) ≤
      ∑ X ∈ V.powerset, L^X.card * localCost R X V) :
    2^(5*k) * (∑ X ∈ (P ι).filter (fun X => 0 < R X), (L*q)^X.card * R X * bill X) ≤
    q * ∑ X ∈ P ι, (L*q)^X.card * localCost R X univ := by
  have hh := av_mono hq.le hu hc
  rw [av_mul,collect_av q (fun X => L^X.card * R X) m,
    collect_av q (fun X => L^X.card) (localCost R),mul_sum] at hh
  apply le_trans _ (hh.trans ?_)
  · rw [mul_sum,sum_filter]
    apply sum_le_sum
    intro X _
    split
    · rename_i h
      have h1 := mul_le_mul_of_nonneg_left (pay X h)
        (show 0 ≤ (2:ℝ)^(5*k) * L^X.card * R X from
          mul_nonneg (by positivity) (hr X))
      rw [mul_pow]
      have he : (2:ℝ)^(7*k) = 2^(5*k)*4^k := by
        rw [show 7*k = 5*k+2*k by omega,pow_add,pow_mul _ 2]; norm_num
      rw [he]
      linarith
    rename_i h
    have h0 : R X = 0 := le_antisymm (le_of_not_gt h) (hr X)
    simp [h0]
  rw [mul_sum]
  apply sum_le_sum
  intro X _
  rw [cost_av,mul_pow]
  exact le_of_eq (by ring)

lemma fixed (L : ℝ) (k : ℕ) (R : Finset ι → ℝ) (V : Finset ι)
    (m : Finset ι → ℝ) (hr : ∀ X, 0 ≤ R X) (hdec : ∀ X Y, X ⊆ Y → R Y ≤ R X)
    (level : ∀ z : ℝ, 0 < z →
       (∑ X ∈ V.powerset, if z ≤ R X / 2^k then 2^(8*k) * (L^X.card * m X) else 0) ≤
       ∑ X ∈ V.powerset, ∑ v ∈ V, if R (insert v X) < z ∧ z ≤ R X then L^X.card else 0) :
    2^(7*k) * (∑ X ∈ V.powerset, L^X.card * R X * m X) ≤
      ∑ X ∈ V.powerset, L^X.card * localCost R X V := by
  have h := integrate V.powerset V R (fun X => 2^(8*k)*(L^X.card*m X)) (fun X => L^X.card)
    (fun X v => R (insert v X)) hr (fun X v => ⟨hr _,hdec _ _ (subset_insert ..)⟩)
    (2^k) (by positivity) level
  rw [mul_sum]
  apply le_trans _ (h.trans ?_)
  · apply sum_le_sum
    intro X _
    rw [show 8*k=7*k+k by omega,pow_add]
    exact le_of_eq (by field_simp)
  apply sum_le_sum
  intro X _
  rw [localCost,mul_sum]
  exact sum_le_sum (fun _ _ => le_of_eq (mul_comm _ _))
end
end TiltLine

open Finset
set_option maxHeartbeats 1600000 in
theorem Conjectures.ArxivProblems.CoverTiltedcover : (∀ n : ℕ,
letI := Classical.propDecidable
let U := (Finset.univ : Finset (Fin n))
let S := U.powerset
let hit := fun (H : Finset (Finset (Fin n))) (X : Finset (Fin n)) => ∃ E ∈ H, E ⊆ X
let tau := fun (q : ℝ) (H : Finset (Finset (Fin n))) =>
  sInf {w : ℝ | ∃ G ∈ S.powerset, ∅ ∉ G ∧ (∀ E ∈ H, hit G E) ∧ w = ∑ T ∈ G, q ^ T.card}
let rankLE := fun (H : Finset (Finset (Fin n))) (r : ℕ) => ∀ E ∈ H, E.card ≤ r
let res := fun (H : Finset (Finset (Fin n))) (X : Finset (Fin n)) => H.image (fun E => E \ X)
let pack := fun M : Finset (Finset (Fin n)) => ∀ E ∈ M, ∀ F ∈ M, E ≠ F → Disjoint E F
let nu := fun H : Finset (Finset (Fin n)) => (H.powerset.filter pack).sup Finset.card
∀ (i : ℕ) (L q : ℝ) (H : Finset (Finset (Fin n))) (R : Finset (Fin n) → ℝ),
1 ≤ i → 1 ≤ L → 0 < q → q ≤ 1 →
let k := 2^i
let s := k/2
rankLE H k → (∀ X, 0 ≤ R X) → (∀ X Y, X ⊆ Y → R Y ≤ R X) →
(∀ X, hit H X → R X = 0) →
(∀ V ⊆ U, ∀ z : ℝ, 0 < z →
  let D := V.powerset.filter (fun X => z ≤ R X)
  let G := H.filter (fun E => E ⊆ V)
  2^(8*k) * (∑ X ∈ D, L^X.card * (nu ((res G X).filter (fun F =>
    ∀ B ⊆ F, B.card ≤ s → X ∪ B ∈ D)) : ℝ)) ≤
  ∑ X ∈ D, L^X.card * ((V.filter (fun v => insert v X ∉ D)).card : ℝ)) →
let T := fun X => (res H X).filter (fun F => ∀ B ⊆ F, B.card ≤ s → R X ≤ 4^B.card * R (X ∪ B))
2^(5*k) * (∑ X ∈ S.filter (fun X => 0 < R X), (L*q)^X.card * R X * tau q (T X)) ≤
q * ∑ X ∈ S, (L*q)^X.card * ∑ v ∈ U, (R X - R (insert v X))) := by
  classical
  intro n U S hit tau rankLE res pack nu i L q H R hi hL hq hu k s hr hn hdec hzero hyp T
  letI := Classical.propDecidable
  let m (X V : Finset (Fin n)) : ℝ := nu ((T X).filter (fun E => E ⊆ V))
  have hL0 : 0 ≤ L := by linarith
  have non (X V) : 0 ≤ m X V := Nat.cast_nonneg _
  have pay (X : Finset (Fin n)) (hx : 0 < R X) :=
    TiltLine.control (ι:=Fin n) (k:=k) (G:=T X) hq hu X (m X) (non X)
      (by
        intro h
        obtain ⟨E,he,e⟩ := mem_image.mp (mem_filter.mp h).1
        exact hx.ne' (hzero X ⟨E,he,sdiff_eq_empty_iff_subset.mp e⟩))
      (by
        intro F hf
        obtain ⟨E,he,rfl⟩ := mem_image.mp (mem_filter.mp hf).1
        exact (card_le_card sdiff_subset).trans (hr E he))
      (tau q (T X)) (by
        intro D hD hd
        apply csInf_le
        · refine ⟨0,?_⟩
          rintro _ ⟨W,_,_,_,rfl⟩
          exact sum_nonneg fun _ _ => by positivity
        exact ⟨D,mem_powerset.mpr (fun E _ => mem_powerset.mpr (subset_univ _)),hD,hd,rfl⟩)
      (by
        intro V _ M hp hs he
        apply Nat.cast_le.mpr
        exact le_sup (f:=Finset.card) (b:=M)
          (mem_filter.mpr ⟨mem_powerset.mpr (fun E h => mem_filter.mpr ⟨hs h,he E h⟩),hp⟩))
  have fixed (V : Finset (Fin n)) :=
    TiltLine.fixed L k R V (fun X => m X V) hn hdec (by
      intro z hz
      let D := V.powerset.filter (fun X => z ≤ R X)
      let G := H.filter (fun E => E ⊆ V)
      let pool (X) := (res G X).filter (fun F => ∀ B ⊆ F, B.card ≤ s → X ∪ B ∈ D)
      have Hlev : 2^(8*k) * (∑ X ∈ D, L^X.card * (nu (pool X):ℝ)) ≤
          ∑ X ∈ D, L^X.card * ((V.filter (fun v => insert v X ∉ D)).card : ℝ) :=
        hyp V (subset_univ _) z hz
      apply le_trans _ (Hlev.trans ?_)
      · unfold D
        rw [mul_sum,sum_filter]
        apply sum_le_sum
        intro X hX
        have hsub := mem_powerset.mp hX
        by_cases low : z ≤ R X / 2^k
        · have hz' : z * 2^k ≤ R X := (le_div_iff₀ (by positivity)).mp low
          have hm : z ≤ R X := (le_mul_of_one_le_right hz.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans hz'
          have hs : (T X).filter (fun E => E ⊆ V) ⊆ pool X := by
            intro F hf
            obtain ⟨h1,h2⟩ := mem_filter.mp hf
            obtain ⟨h3,h4⟩ := mem_filter.mp h1
            obtain ⟨E,he,e⟩ := mem_image.mp h3
            refine mem_filter.mpr ⟨mem_image.mpr ⟨E,mem_filter.mpr ⟨he,?_⟩,e⟩,?_⟩
            · intro v hv
              by_cases h : v ∈ X
              · exact hsub h
              exact h2 (e ▸ mem_sdiff.mpr ⟨hv,h⟩)
            intro B hB hc
            refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset hsub (hB.trans h2)),?_⟩
            have hpow : (4:ℝ)^B.card ≤ 2^k := by
              rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul]
              exact pow_le_pow_right₀ (by norm_num) ((Nat.mul_le_mul_left 2 hc).trans (Nat.mul_div_le k 2))
            apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^k)
            rw [mul_comm _ z]
            exact hz'.trans ((h4 B hB hc).trans (mul_le_mul_of_nonneg_right hpow (hn _)))
          have hnu : nu ((T X).filter (fun E => E ⊆ V)) ≤ nu (pool X) :=
            Finset.sup_mono (fun M h => mem_filter.mpr
              ⟨mem_powerset.mpr ((mem_powerset.mp (mem_filter.mp h).1).trans hs),(mem_filter.mp h).2⟩)
          simp only [low,hm,↓reduceIte]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Nat.cast_le.mpr hnu) (by positivity)) (by positivity)
        simp only [low,↓reduceIte]
        split <;> positivity
      unfold D
      rw [sum_filter]
      apply sum_le_sum
      intro X hX
      rw [card_filter,Nat.cast_sum,mul_sum]
      by_cases hx : z ≤ R X
      · simp only [hx,↓reduceIte]
        apply sum_le_sum
        intro v hv
        have sub : insert v X ⊆ V := insert_subset hv (mem_powerset.mp hX)
        have eq : insert v X ∈ V.powerset.filter (fun X => z ≤ R X) ↔ z ≤ R (insert v X) :=
          (mem_filter.trans (and_iff_right (mem_powerset.mpr sub)))
        by_cases hl : z ≤ R (insert v X)
        · simp [eq,hl,not_lt.mpr hl]
        simp [eq,hl,lt_of_not_ge hl]
      simp [hx])
  have hall := TiltLine.combine (k:=k) hq hu hL0 R (fun X => tau q (T X)) m hn non pay fixed
  exact hall
