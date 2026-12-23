import Mathlib

/- The remaining degrees of freedom form the kernel of the old rows.
At a positive midpoint only the nonzero measurements give linear constraints
on the difference. A small symmetric perturbation gives the converse. -/
open Finset
noncomputable section
namespace CutMidpoint

abbrev Cut := Finset ℕ
abbrev Rows := Finset Cut
def readout (D U : Cut) (d : ℕ → ℝ) : ℝ := ∑ x ∈ D, if x ∈ U then -d x else d x
def M (D : Cut) (F : Rows) : Matrix (↥F) (↥D) ℝ :=
  fun U x => if x.val ∈ U.val then -1 else 1

lemma difference (D U : Cut) (f g : ℕ → ℝ) :
    readout D U (fun i => f i - g i) = readout D U f - readout D U g := by
  unfold readout
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  split <;> ring

lemma line (D U : Cut) (m d : ℕ → ℝ) (a : ℝ) :
    readout D U (fun i => m i + a * d i) = readout D U m + a * readout D U d := by
  unfold readout
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split <;> ring

lemma dimension (D : Cut) (F J : Rows)
    (h : ∀ d : ℕ → ℝ, (∀ U ∈ F ∪ J, readout D U d = 0) → ∀ x ∈ D, d x = 0) :
    D.card - (M D F).rank ≤ J.card := by
  classical
  let L := (M D F).mulVecLin
  let T := (M D J).mulVecLin.comp (LinearMap.ker L).subtype
  have inj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    let d : ℕ → ℝ := fun i => if hi : i ∈ D then z.val ⟨i,hi⟩ else 0
    have link (S : Rows) (U : ↥S) :
        readout D U.val d = (M D S).mulVecLin z.val U := by
      unfold readout
      rw [sum_subtype D (p := fun i => i ∈ D) (fun _ => Iff.rfl), Matrix.mulVecLin_apply]
      change _ = ∑ x : ↥D, M D S U x * z.val x
      apply sum_congr rfl
      intro x _
      simp only [M,d,dite_eq_left x.property,Subtype.coe_eta]
      split <;> ring
    have hz' : (M D J).mulVecLin z.val = 0 := hz
    have hf : (M D F).mulVecLin z.val = 0 := z.property
    have hall : ∀ U ∈ F ∪ J, readout D U d = 0 := by
      intro U hu
      rcases mem_union.mp hu with hu | hu
      · exact (link F ⟨U,hu⟩).trans (congrFun hf _)
      exact (link J ⟨U,hu⟩).trans (congrFun hz' _)
    apply Subtype.ext
    funext i
    simpa [d] using h d hall i i.property
  have hi := LinearMap.finrank_le_finrank_of_injective inj
  have hn := L.finrank_range_add_finrank_ker
  simp only [Module.finrank_pi, Fintype.card_coe] at hi hn
  change D.card - Module.finrank ℝ (LinearMap.range L) ≤ J.card
  omega

lemma balance (D U : Cut) (d : ℕ → ℝ) (sum : ∑ x ∈ D, d x = 0)
    (ne : readout D U d ≠ 0) :
    ∃ m : ℕ → ℝ, (∀ i ∈ D, 0 < m i) ∧ readout D U m = 0 := by
  let I := D.filter fun x => x ∈ U
  let O := D.filter fun x => x ∉ U
  have pi : 0 < I.card := by
    by_contra! bad
    apply ne
    apply Eq.trans _ sum
    apply sum_congr rfl
    intro x hx
    exact ite_eq_right (fun h => (Nat.not_lt_of_ge bad) (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,h⟩⟩))
  have po : 0 < O.card := by
    by_contra! bad
    apply ne
    calc
      _ = ∑ x ∈ D, -d x := by
        apply sum_congr rfl
        intro x hx
        have hu : x ∈ U := by
          by_contra h
          exact (Nat.not_lt_of_ge bad) (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,h⟩⟩)
        simp [hu]
      _ = 0 := by rw [sum_neg_distrib, sum, neg_zero]
  refine ⟨fun x => if x ∈ U then O.card else (I.card : ℝ), ?_, ?_⟩
  · intro x _
    dsimp only
    split <;> positivity
  · unfold readout
    rw [sum_ite]
    have a : ∑ x ∈ I, -(if x ∈ U then (O.card : ℝ) else I.card) = ∑ _x ∈ I, -(O.card : ℝ) := by
      exact sum_congr rfl fun i hi => by simp [(mem_filter.mp hi).2]
    have b : ∑ x ∈ O, (if x ∈ U then (O.card : ℝ) else I.card) = ∑ _x ∈ O, (I.card : ℝ) := by
      exact sum_congr rfl fun i hi => by simp [(mem_filter.mp hi).2]
    change (∑ x ∈ I, -(if x ∈ U then (O.card : ℝ) else I.card)) +
      (∑ x ∈ O, (if x ∈ U then (O.card : ℝ) else I.card)) = 0
    rw [a,b,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    ring

lemma perturb (D : Cut) (hne : D.Nonempty) (m d : ℕ → ℝ) (hm : ∀ x ∈ D, 0 < m x) :
    ∃ a : ℝ, 0 < a ∧ ∀ x ∈ D, 0 < m x + a * d x ∧ 0 < m x + -a * d x := by
  obtain ⟨u,hu,h⟩ := exists_min_image D (fun i => m i / (|d i| + 1)) hne
  let a := m u / (|d u| + 1)
  have pos : 0 < a := div_pos (hm u hu) (by positivity)
  refine ⟨a, pos, ?_⟩
  intro x hx
  have L : a * (|d x| + 1) ≤ m x := (le_div_iff₀ (by positivity : 0 < |d x| + 1)).mp (h x hx)
  constructor
  · linarith [mul_le_mul_of_nonneg_left (neg_le_abs (d x)) pos.le]
  · linarith [mul_le_mul_of_nonneg_left (le_abs_self (d x)) pos.le]

end CutMidpoint
open CutMidpoint

set_option maxHeartbeats 4000000 in
theorem Conjectures.TriangleLogSaving.Jg03 : (open scoped Classical in
let full := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ d : ℕ → ℝ, (∀ U ∈ H,
    (∑ x ∈ D, if x ∈ U then -d x else d x) = 0) → ∀ x ∈ D, d x = 0
let van := fun (D : Finset ℕ) (F : Finset (Finset ℕ)) (d : ℕ → ℝ) =>
  ∀ U ∈ F, (∑ x ∈ D, if x ∈ U then -d x else d x) = 0
let eff := fun (D : Finset ℕ) (F K : Finset (Finset ℕ)) =>
  (K \ F).filter fun U => ∃ d : ℕ → ℝ, van D F d ∧ (∑ x ∈ D, if x ∈ U then -d x else d x) ≠ 0
∀ D : Finset ℕ, 3 ≤ D.card → ∀ F K : Finset (Finset ℕ), K.Nonempty → F ⊆ K → K ⊆ D.powerset →
  (∀ d : ℕ → ℝ, van D F d → (∑ x ∈ D, d x) = 0) →
  let A : Matrix (↥F) (↥D) ℝ := fun U x => if x.val ∈ U.val then -1 else 1
  let δ := D.card - A.rank
  let V := eff D F K
  let val := fun (U : Finset ℕ) (d : ℕ → ℝ) => ∑ x ∈ D, if x ∈ U then -d x else d x
  let ok := ∀ E ∈ K, ∀ w v : ℕ → ℝ, (∀ x ∈ D, 0 < w x ∧ 0 < v x) →
    (∀ U ∈ F, val U w = val U v) →
    (∀ U ∈ K.erase E, val U w ^ 2 = val U v ^ 2) → ∀ x ∈ D, w x = v x
  1 ≤ δ → (ok → δ + 2 ≤ V.card) ∧
    (V.card = δ + 2 → (ok ↔
      (∀ J ∈ V.powersetCard δ, full D (F ∪ J)) ∧
      (∀ U ∈ V, ∀ W ∈ V, U ≠ W → ¬ ∃ m : ℕ → ℝ,
        (∀ x ∈ D, 0 < m x) ∧ val U m = 0 ∧ val W m = 0)))) := by
  classical
  intro full van eff D hd F K hk _ _ hzero A δ V val ok hδ
  have sub : V ⊆ K := fun U h => (mem_sdiff.mp (mem_filter.mp h).1).1
  have bal (U) (hu : U ∈ V) : ∃ m : ℕ → ℝ, (∀ i ∈ D, 0 < m i) ∧ readout D U m = 0 := by
    obtain ⟨d,hf,ne⟩ := (mem_filter.mp hu).2
    exact balance _ _ d (hzero d hf) ne
  have force (ho : ok) (E) (he : E ∈ K) (m : ℕ → ℝ) (hm : ∀ i ∈ D, 0 < m i)
      (J : Rows) (cover : ∀ U ∈ V, U ≠ E → U ∉ J → readout D U m = 0) :
      full D (F ∪ J) := by
    intro d hdv
    have af : van D F d := fun U hu => hdv U (mem_union_left _ hu)
    obtain ⟨a,ha,pos⟩ := perturb D (card_pos.mp (by omega)) m d hm
    let w := fun i => m i + a * d i
    let v := fun i => m i + -a * d i
    have old (U) (hu : U ∈ F) : val U w = val U v := by
      have z : readout D U d = 0 := af U hu
      change readout D U w = readout D U v
      unfold w v
      rw [line,line,z]
      ring
    have meas (U) (hu : U ∈ K.erase E) : val U w ^ 2 = val U v ^ 2 := by
      obtain ⟨ne,hu⟩ := mem_erase.mp hu
      change readout D U w ^ 2 = readout D U v ^ 2
      unfold w v
      rw [line,line]
      by_cases z : readout D U d = 0
      · rw [z]; ring
      have nu : U ∉ F := fun h => z (af U h)
      have nj : U ∉ J := fun h => z (hdv U (mem_union_right _ h))
      have uv : U ∈ V := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hu,nu⟩, d,af,z⟩
      rw [cover U uv ne nj]
      ring
    intro i hi
    have e := ho E he w v pos old meas i hi
    unfold w v at e
    exact (mul_eq_zero.mp (show a * d i = 0 by linarith)).resolve_left ha.ne'
  have lower (J : Rows) (hj : full D (F ∪ J)) : δ ≤ J.card := dimension D F J hj
  constructor
  · intro ho
    obtain ⟨e,he⟩ := hk
    have hv := lower V (force ho e he (fun _ => 1) (fun _ _ => one_pos) V
      (fun _ h _ f => (f h).elim))
    obtain ⟨E,he⟩ := card_pos.mp (show 0 < V.card by omega)
    have ha := lower (V.erase E) (force ho E (sub he) (fun _ => 1) (fun _ _ => one_pos)
      _ (fun _ h ne f => (f (mem_erase.mpr ⟨ne,h⟩)).elim))
    have ce := card_erase_of_mem he
    obtain ⟨U,hu⟩ := card_pos.mp (show 0 < (V.erase E).card by omega)
    obtain ⟨m,hm,hz⟩ := bal U (mem_erase.mp hu).2
    have hb := lower ((V.erase E).erase U) (force ho E (sub he) m hm _ (by
      intro W hw ne nw
      by_cases ew : W = U
      · exact ew.symm ▸ hz
      exact (nw (mem_erase.mpr ⟨ew,mem_erase.mpr ⟨ne,hw⟩⟩)).elim))
    have cu := card_erase_of_mem hu
    omega
  intro exactSize
  constructor
  · intro ho
    constructor
    · intro J hj
      obtain ⟨subj,cj⟩ := mem_powersetCard.mp hj
      have two : (V \ J).card = 2 := by rw [card_sdiff_of_subset subj]; omega
      obtain ⟨E,U,ne,eq⟩ := card_eq_two.mp two
      have get (W) (hw : W ∈ ({E,U} : Rows)) : W ∈ V := (mem_sdiff.mp (eq.symm ▸ hw)).1
      obtain ⟨m,hm,hz⟩ := bal U (get U (by simp))
      apply force ho E (sub (get E (by simp))) m hm
      intro W hw nw nj
      have h : W ∈ V \ J := mem_sdiff.mpr ⟨hw,nj⟩
      rw [eq,mem_insert,mem_singleton] at h
      exact (h.resolve_left nw).symm ▸ hz
    · rintro U hu W hw ne ⟨m,hm,zu,zw⟩
      have cw := card_erase_of_mem (mem_erase.mpr ⟨ne,hu⟩ : U ∈ V.erase W)
      have cu := card_erase_of_mem hw
      obtain ⟨E,he⟩ := card_pos.mp (show 0 < ((V.erase W).erase U).card by omega)
      have ce := card_erase_of_mem he
      have ke := sub (mem_erase.mp (mem_erase.mp he).2).2
      have h := lower (((V.erase W).erase U).erase E) (force ho E ke m hm _ (by
        intro T ht nt nj
        by_cases tu : T = U
        · subst T; exact zu
        by_cases tw : T = W
        · subst T; exact zw
        exact (nj (mem_erase.mpr ⟨nt,mem_erase.mpr ⟨tu,mem_erase.mpr ⟨tw,ht⟩⟩⟩)).elim))
      omega
  · rintro ⟨rank,unique⟩ E he w v pos old meas
    let d := fun i => w i - v i
    let m := fun i => w i + v i
    have hm (i) (hi : i ∈ D) : 0 < m i := add_pos (pos i hi).1 (pos i hi).2
    let T := V.filter fun U => readout D U m = 0
    have ct : T.card ≤ 1 := by
      apply card_le_one.mpr
      intro U hu W hw
      obtain ⟨u,a⟩ := mem_filter.mp hu
      obtain ⟨b,c⟩ := mem_filter.mp hw
      exact by_contra fun ne => unique U u W b ne ⟨m,hm,a,c⟩
    have subT : T ⊆ V := filter_subset _ _
    have enough : δ ≤ ((V \ T).erase E).card := by
      have x := card_sdiff_of_subset subT
      have y := card_le_card (show V \ T ⊆ insert E ((V \ T).erase E) by
        intro u h; by_cases e : u = E <;> simp [e,h])
      have z := card_insert_le E ((V \ T).erase E)
      omega
    obtain ⟨J,hj,cj⟩ := exists_subset_card_eq enough
    have sv : J ⊆ V := fun u h => (mem_sdiff.mp (mem_erase.mp (hj h)).2).1
    have hdv : ∀ U ∈ F ∪ J, readout D U d = 0 := by
      intro U hu
      unfold d
      rw [difference,sub_eq_zero]
      rcases mem_union.mp hu with h | h
      · exact old U h
      obtain ⟨ne,uv⟩ := mem_erase.mp (hj h)
      have sq : readout D U w ^ 2 = readout D U v ^ 2 := meas U (mem_erase.mpr ⟨ne,sub (sv h)⟩)
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with eq | eq
      · exact eq
      exfalso
      apply (mem_sdiff.mp uv).2
      apply mem_filter.mpr
      refine ⟨sv h, ?_⟩
      have l := line D U w v 1
      simp only [one_mul] at l
      exact l.trans (by rw [eq, neg_add_cancel])
    intro i hi
    exact sub_eq_zero.mp (rank J (mem_powersetCard.mpr ⟨sv,cj⟩) d hdv i hi)
