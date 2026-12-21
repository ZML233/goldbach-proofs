import Mathlib
/- Weighted stability via a vertex of minimum collision mass.
   Inspired by the task brief and Le Cao, PATCH-COLLISIONS.md. -/
open Finset
namespace Cubic84
noncomputable section
open Classical

variable {n : ℕ} (w : Fin n → ℝ) (R : Fin n → Fin n → Prop)

def cost (S : Finset (Fin n)) (i : Fin n) := ∑ j ∈ S with R i j, w j
def good (S : Finset (Fin n)) (i : Fin n) := ∑ j ∈ S with ¬R i j, w j
def mass (P : Fin n → Fin n → Prop) := ∑ i, ∑ j ∈ univ.filter (P i), w i * w j

lemma cg (S : Finset (Fin n)) (i : Fin n) : cost w R S i + good w R S i = S.sum w :=
  sum_filter_add_sum_filter_not _ _ _

lemma cm (hw : ∀ i, 0 ≤ w i) (S : Finset (Fin n)) (i : Fin n) : 0 ≤ cost w R S i :=
  sum_nonneg (fun _ _ => hw _)
lemma gm (hw : ∀ i, 0 ≤ w i) (S : Finset (Fin n)) (i : Fin n) : 0 ≤ good w R S i :=
  sum_nonneg (fun _ _ => hw _)

lemma cost_compl (S : Finset (Fin n)) (i : Fin n) :
    cost w R S i + cost w R Sᶜ i = cost w R univ i := by
  simp only [cost,sum_filter]
  exact sum_add_sum_compl _ _

lemma swap (hs : ∀ i j, R i j → R j i) (A B : Finset (Fin n)) :
    ∑ i ∈ A, w i * cost w R B i = ∑ j ∈ B, w j * cost w R A j := by
  simp only [cost,mul_sum,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [show R i j = R j i from propext ⟨hs i j,hs j i⟩, mul_comm]
  split <;> simp_all only [zero_mul,mul_zero]

lemma tri (hr : ∀ i, R i i) (hs : ∀ i j, R i j → R j i)
    (h : ∀ S : Finset (Fin n), (∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ R i j) → S.card ≤ 2)
    {i j k : Fin n} (hj : ¬R i j) (hk : ¬R i k) : R j k := by
  by_contra he
  have a : i ≠ j := by rintro rfl; exact hj (hr _)
  have b : i ≠ k := by rintro rfl; exact hk (hr _)
  have c : j ≠ k := by rintro rfl; exact he (hr _)
  have hh := h {i,j,k} (by
    intro x hx y hy hn
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
      first | exact hj | exact hk | exact he | exact mt (hs _ _) hj | exact mt (hs _ _) hk |
        exact mt (hs _ _) he | exact (hn rfl).elim)
  simp [a,b,c] at hh


lemma total (P : Fin n → Fin n → Prop) : mass w P = ∑ i, w i * cost w P univ i := by
  simp only [mass,cost,mul_sum]

lemma around (hw : ∀ i, 0 ≤ w i) (hs : ∀ i j, R i j → R j i)
    (ht : ∀ i j k, ¬R i j → ¬R i k → R j k)
    (v : Fin n) (hv : ∀ i, cost w R univ v ≤ cost w R univ i)
    (A : Finset (Fin n)) (hA : A = univ.filter (R v)) :
    A.sum w ^ 2 + Aᶜ.sum w ^ 2 + (∑ i ∈ A, w i * cost w R Aᶜ i) ≤ mass w R := by
  have h1 : A.sum w ^ 2 ≤ ∑ i ∈ A, w i * cost w R univ i := by
    rw [sq,sum_mul]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i)
    rw [hA]
    exact hv i
  have h2 (i) (hi : i ∈ Aᶜ) : cost w R Aᶜ i = Aᶜ.sum w := by
    have hnot (k) (hk : k ∈ Aᶜ) : ¬R v k := by simpa [hA] using hk
    unfold cost
    rw [filter_eq_self.mpr (fun j hj => ht v i j (hnot i hi) (hnot j hj))]
  have h3 : ∑ i ∈ Aᶜ, w i * cost w R univ i =
      (∑ i ∈ A, w i * cost w R Aᶜ i) + Aᶜ.sum w ^ 2 := by
    rw [swap w R hs A Aᶜ,sq,sum_mul,←sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [← cost_compl w R A, h2 _ hi,mul_add]
  rw [total,←sum_add_sum_compl A,h3]
  linarith

lemma upper (P : Fin n → Fin n → Prop) (hw : ∀ i, 0 ≤ w i) (hu : ∑ i, w i = 1) :
    mass w P ≤ 1 := by
  rw [total]
  refine le_trans (b := ∑ i, w i) (sum_le_sum fun i _ => ?_) hu.le
  have h := (gm w P hw univ i)
  nlinarith [mul_le_mul_of_nonneg_left (show cost w P univ i ≤ 1 by
    linarith [cg w P univ i]) (hw i)]

lemma diag_bound (hw : ∀ i, 0 ≤ w i)
    (ht : ∀ i j k, ¬R i j → ¬R i k → R j k) (A : Finset (Fin n)) (v : Fin n) :
    good w R A v * good w R Aᶜ v ≤ ∑ i ∈ A, w i * cost w R Aᶜ i := by
  unfold good
  rw [sum_mul]
  apply le_trans (b := ∑ i ∈ A.filter (fun i => ¬ R v i), w i * cost w R Aᶜ i)
  · apply sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (hw i)
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => hw _)
    intro j hj
    exact mem_filter.mpr ⟨(mem_filter.mp hj).1,ht v i j (mem_filter.mp hi).2 (mem_filter.mp hj).2⟩
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => mul_nonneg (hw i) (cm w R hw _ _))


lemma cover (hw : ∀ i, 0 ≤ w i) (P : Fin n → Fin n → Prop) (i : Fin n)
    (S H : Finset (Fin n)) (h : ∀ j, P i j → j ∈ S ∨ j ∈ H) :
    cost w P univ i ≤ S.sum w + H.sum w := by
  have hle : cost w P univ i ≤ (S ∪ H).sum w := by
    apply sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => hw _)
    intro j hj
    exact mem_union.mpr (h j (mem_filter.mp hj).2)
  have hz : 0 ≤ (S ∩ H).sum w := sum_nonneg (fun j _ => hw _)
  linarith [sum_union_inter (s₁ := S) (s₂ := H) (f := w)]

lemma twice (hw : ∀ i, 0 ≤ w i) (P : Fin n → Fin n → Prop)
    (hs : ∀ i j, P i j → P j i) (H : Finset (Fin n))
    (hit : ∀ i j, P i j → i ∈ H ∨ j ∈ H)
    (D : ℝ) (hd : ∀ i ∈ H, cost w P univ i ≤ D) :
    mass w P ≤ 2 * H.sum w * D := by
  have h1 : ∑ i ∈ Hᶜ, w i * cost w P univ i ≤ ∑ i ∈ H, w i * cost w P univ i := by
    apply le_trans (b := ∑ i ∈ Hᶜ, w i * cost w P H i)
    · refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i)
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => hw _)
      intro j hj
      have hh := (mem_filter.mp hj).2
      exact mem_filter.mpr ⟨(hit i j hh).resolve_left (mem_compl.mp hi), hh⟩
    rw [swap w P hs]
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i)
    linarith [cm w P hw H i,cost_compl w P H i]
  have h2 : ∑ i ∈ H, w i * cost w P univ i ≤ H.sum w * D := by
    rw [sum_mul]
    exact sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hd i hi) (hw _))
  rw [total,←sum_add_sum_compl H]
  linarith

lemma choose_part (hw : ∀ i, 0 ≤ w i) (hs : ∀ i j, R i j → R j i)
    (ht : ∀ i j k, ¬R i j → ¬R i k → R j k)
    (A : Finset (Fin n)) (hb : 1/4 ≤ Aᶜ.sum w)
    (hc : ∀ i ∈ Aᶜ, ∀ j ∈ Aᶜ, R i j)
    (t : ℝ) (hn : 0 ≤ t)
    (he : (∑ i ∈ A, w i * cost w R Aᶜ i) ≤ t^2) :
    ∃ f : Fin n → Bool, mass w (fun i j => f i = f j ∧ ¬R i j) ≤ 16*t^2*(t+8*t^2) := by
  let H := A.filter (fun i => 1/8 ≤ cost w R Aᶜ i)
  have hh : H.sum w ≤ 8*t^2 := by
    have h1 : H.sum w * (1/8) ≤ ∑ i ∈ H, w i * cost w R Aᶜ i := by
      rw [sum_mul]
      exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (mem_filter.mp hi).2 (hw i)
    have h2 := sum_le_sum_of_subset_of_nonneg
      (f := fun i => w i * cost w R Aᶜ i) (show H ⊆ A from filter_subset _ _)
      (fun i _ _ => mul_nonneg (hw i) (cm w R hw _ i))
    linarith
  let f := fun i => if i ∈ H then decide (good w R A i ≤ t) else decide (i ∈ A)
  let P := fun i j => f i = f j ∧ ¬R i j
  have hhit : ∀ i j, P i j → i ∈ H ∨ j ∈ H := by
    rintro i j ⟨hf,hnr⟩
    by_contra! h
    have ha : i ∈ A ↔ j ∈ A := by simpa [f,h.1,h.2] using hf
    by_cases hi : i ∈ A
    · have qi : cost w R Aᶜ i < 1/8 := lt_of_not_ge fun q => h.1 (mem_filter.mpr ⟨hi,q⟩)
      have qj : cost w R Aᶜ j < 1/8 := lt_of_not_ge fun q => h.2 (mem_filter.mpr ⟨ha.mp hi,q⟩)
      have ha' : good w R Aᶜ i ≤ cost w R Aᶜ j := by
        apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => hw _)
        intro k hk
        exact mem_filter.mpr ⟨(mem_filter.mp hk).1,ht i j k hnr (mem_filter.mp hk).2⟩
      linarith [cg w R Aᶜ i]
    exact hnr (hc i (mem_compl.mpr hi) j (mem_compl.mpr (mt ha.mpr hi)))

  have hd : ∀ i ∈ H, cost w P univ i ≤ t + H.sum w := by
    intro i hi
    by_cases h : good w R A i ≤ t
    · refine le_trans (cover w hw P i (A.filter fun j => ¬R i j) H ?_) (add_le_add_left h _)
      rintro j ⟨hf,hj⟩
      by_cases hj' : j ∈ H
      · exact .inr hj'
      exact .inl (mem_filter.mpr ⟨by simpa [f,hi,hj',h] using hf, hj⟩)
    · have h' : good w R Aᶜ i ≤ t := by
        by_contra! he'
        exact (not_lt.mpr ((diag_bound w R hw ht A i).trans he))
          (by nlinarith [mul_pos (sub_pos.mpr (lt_of_not_ge h)) (sub_pos.mpr he'), mul_nonneg hn (sub_pos.mpr he').le, mul_nonneg hn (sub_pos.mpr (lt_of_not_ge h)).le])
      refine le_trans (cover w hw P i (Aᶜ.filter fun j => ¬R i j) H ?_) (add_le_add_left h' _)
      rintro j ⟨hf,hj⟩
      by_cases hj' : j ∈ H
      · exact .inr hj'
      exact .inl (mem_filter.mpr ⟨mem_compl.mpr (by simpa [f,hi,hj',h] using hf),hj⟩)
  have ps : ∀ i j, P i j → P j i := fun i j h => ⟨h.1.symm,mt (hs _ _) h.2⟩
  refine ⟨f,(twice w hw P ps H hhit _ hd).trans ?_⟩
  have hz : 0 ≤ H.sum w := sum_nonneg (fun i _ => hw _)
  exact mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)


lemma finish (hw : ∀ i, 0 ≤ w i) (hu : ∑ i, w i = 1)
    (hs : ∀ i j, R i j → R j i)
    (ht : ∀ i j k, ¬R i j → ¬R i k → R j k) :
    ∃ f : Fin n → Bool, (mass w (fun i j => f i = f j ∧ ¬R i j))^2 ≤
      10000 * (mass w R - 1/2)^3 := by
  have he : (univ : Finset (Fin n)).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,sum_empty] at hu
    norm_num at hu
  obtain ⟨v,_,hv⟩ := exists_min_image univ (cost w R univ) he
  let A := univ.filter (R v)
  have hb := around w R hw hs ht v (fun i => hv i (mem_univ _)) A rfl
  have hz : 0 ≤ ∑ i ∈ A, w i * cost w R Aᶜ i :=
    sum_nonneg fun i _ => mul_nonneg (hw i) (cm w R hw _ _)
  have ha : A.sum w + Aᶜ.sum w = 1 := (sum_add_sum_compl A w).trans hu
  have hd : (∑ i ∈ A, w i * cost w R Aᶜ i) ≤ mass w R - 1/2 := by
    nlinarith [sq_nonneg (A.sum w - Aᶜ.sum w), congrArg (fun t : ℝ => t^2) ha]
  let t := Real.sqrt (mass w R - 1/2)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have heq : t^2 = mass w R - 1/2 := Real.sq_sqrt (hz.trans hd)
  by_cases h : mass w R - 1/2 < 1/8
  · have h4 : 1/4 ≤ Aᶜ.sum w := by
      by_contra! hn
      have : 3/4 < A.sum w := by linarith
      nlinarith [sq_nonneg (Aᶜ.sum w - 1/4)]
    have hc : ∀ i ∈ Aᶜ, ∀ j ∈ Aᶜ, R i j :=
      fun i hi j hj => ht v i j (by simpa [A] using hi) (by simpa [A] using hj)
    obtain ⟨f,hf⟩ := choose_part w R hw hs ht A h4 hc t ht0 (by rwa [heq])
    let P := fun i j => f i = f j ∧ ¬R i j
    have hnn : 0 ≤ mass w P := by
      rw [total]; exact sum_nonneg fun i _ => mul_nonneg (hw i) (cm w P hw _ _)
    have h2 : t ≤ 1/2 := by nlinarith
    have h3 : mass w P ≤ 100*t^3 := by
      nlinarith [mul_nonneg (show 0 ≤ t^3 by positivity) (show 0 ≤ 1/2-t by linarith)]
    refine ⟨f,(pow_le_pow_left₀ hnn h3 2).trans ?_⟩
    rw [←heq]; exact le_of_eq (by ring)
  · let f : Fin n → Bool := fun _ => false
    let P := fun i j => f i = f j ∧ ¬R i j
    have hnn : 0 ≤ mass w P := by
      rw [total]; exact sum_nonneg fun i _ => mul_nonneg (hw i) (cm w P hw _ _)
    refine ⟨f,(pow_le_pow_left₀ hnn (upper w P hw hu) 2).trans ?_⟩
    linarith [pow_le_pow_left₀ (show (0:ℝ) ≤ 1/8 by norm_num) (not_lt.mp h) 3]

end
end Cubic84


theorem Conjectures.Goldbach.Hpz84vCubic : (by
  classical
  exact
    ∀ (n : ℕ) (w : Fin n → ℝ) (R : Fin n → Fin n → Prop),
      (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      (∀ i, R i i) → (∀ i j, R i j → R j i) →
      let mass := fun P : Fin n → Fin n → Prop =>
        ∑ i, ∑ j ∈ Finset.univ.filter (P i), w i * w j
      let sep := fun S : Finset (Fin n) => ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ R i j
      (∀ S, sep S → S.card ≤ 2) →
        ∃ f : Fin n → Bool, (mass (fun i j => f i = f j ∧ ¬ R i j))^2 ≤
          10000 * (mass R - (1 : ℝ)/2)^3) := by
  classical
  intro n w R hw hu hr hs
  dsimp only
  intro h
  exact Cubic84.finish w R hw hu hs (fun _ _ _ => Cubic84.tri R hr hs h)
