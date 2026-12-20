import Conjectures.BrownianBuriedPoints.FiniteContact.Radial

/-
SPDX-License-Identifier: Apache-2.0
Weighted annular trials. The stopped-path comparison is adapted from the
Goldbach community modules FiniteContact.Tickets, Radial, Amplify and Comparison.
Only the event at the end of the comparison needs a measurable envelope.
-/
open Set Topology Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.RootAux
open ExcursionsBrownianBase FiniteContactAux AvoidanceRotationalTube AvoidanceAnnulusExit
noncomputable section

def sizeAt (n : ℕ) : ℝ := (1/2:ℝ)^n

lemma size_pos (n : ℕ) : 0 < sizeAt n := by unfold sizeAt; positivity
lemma size_next (n : ℕ) : sizeAt (n+1) = sizeAt n / 2 := by
  rw [sizeAt,sizeAt,pow_succ]; ring
lemma size_strict : StrictAnti sizeAt :=
  strictAnti_nat_of_succ_lt fun n => by rw [size_next]; exact half_lt_self (size_pos n)

variable {P : Measure F} [IsProbabilityMeasure P] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {p R r : ℝ} {z : ℂ} {M : Marks} {G : Finset ℕ → Prop} {D : Finset ℕ} {f g : Ω}
  {t : ℝ≥0} {a b k : ℕ}

/-- All requested marks except for an allowed set of losses must be collected
before the path exits the disk of radius R. -/
def collect (R : ℝ) (M : Marks) (G : Finset ℕ → Prop) (D : Finset ℕ) (z : ℂ) : Set Ω :=
  {f | ∃ t : ℝ, 0 ≤ t ∧ (∀ s ∈ Ico (0:ℝ) t, ‖z + X f s‖ < R) ∧
    ∃ J : Finset ℕ, G J ∧ ∀ i ∈ D, i ∉ J → M i (trace z f t)}

def capital (μ : Measure Ω) (R : ℝ) (M : Marks) (G : Finset ℕ → Prop) (D : Finset ℕ) (r : ℝ) :=
  sInf ((fun z => μ.real (collect R M G D z)) '' Metric.sphere (0:ℂ) r)

lemma cap_le (μ : Measure Ω) (R : ℝ) (M : Marks) (G : Finset ℕ → Prop)
    (D : Finset ℕ) (hz : ‖z‖ = r) :
    capital μ R M G D r ≤ μ.real (collect R M G D z) := by
  apply csInf_le
  · exact ⟨0,by rintro _ ⟨_,_,rfl⟩; exact measureReal_nonneg⟩
  · exact ⟨z,by simpa only [Metric.mem_sphere,dist_zero_right] using hz,rfl⟩

omit [IsProbabilityMeasure μ] in
lemma le_cap {c : ℝ} (hr : 0 ≤ r)
    (h : ∀ w : ℂ, ‖w‖ = r → c ≤ μ.real (collect R M G D w)) :
    c ≤ capital μ R M G D r := by
  apply le_csInf
  · refine ⟨_,(r:ℂ),?_,rfl⟩
    simp [Complex.norm_real,abs_of_nonneg hr]
  · rintro _ ⟨w,hw,rfl⟩
    exact h _ (by simpa only [Metric.mem_sphere,dist_zero_right] using hw)

lemma cap_erase (hr : 0 ≤ r) (i : ℕ) :
    capital μ R M G D r ≤ capital μ R M G (D.erase i) r := by
  refine le_cap hr fun w hw => (cap_le μ R M G D hw).trans (measureReal_mono ?_)
  rintro g ⟨u,hu,hs,J,hj,h⟩
  exact ⟨u,hu,hs,J,hj,fun j hj' => h j (Finset.erase_subset _ _ hj')⟩

lemma paste_collect (hm : ∀ i, Monotone (M i))
    (hs : ∀ s ∈ Ico (0:ℝ) t, ‖z + X f s‖ < R)
    {D' : Finset ℕ} (hh : ∀ i ∈ D, i ∉ D' → M i (trace z f t))
    (hg : X g 0 = 0) (h : g ∈ collect R M G D' (z + X f t)) :
    paste t f g ∈ collect R M G D z := by
  obtain ⟨u,hu,hs',J,hj,hD'⟩ := h
  refine ⟨t+u,add_nonneg t.2 hu,?_,J,hj,?_⟩
  · intro s hst
    rcases lt_or_ge s t with hlt | hge
    · rw [X_paste_before hlt.le]
      exact hs s ⟨hst.1,hlt⟩
    · have heq : (t:ℝ) + (s-t) = s := by ring
      have h1 := X_paste_after (t := t) (sub_nonneg.mpr hge) f g hg
      rw [heq] at h1
      rw [h1,← add_assoc]
      exact hs' _ ⟨sub_nonneg.mpr hge, by linarith [hst.2]⟩
  · intro i hi hn
    by_cases hi' : i ∈ D'
    · exact hm i (suffix_trace hg) (hD' i hi' hn)
    exact hm i (prefix_trace (le_add_of_nonneg_right hu)) (hh i hi hi')

set_option maxHeartbeats 600000 in
lemma collect_section (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    (hm : ∀ i, Monotone (M i)) (hs : ∀ s ∈ Ico (0:ℝ) t, ‖z + X f s‖ < R)
    {D' : Finset ℕ} (hh : ∀ i ∈ D, i ∉ D' → M i (trace z f t))
    (hz : ‖z + X f t‖ = r) :
    capital (P.prod P) R M G D' r ≤
      (P.prod P).real {g | paste t f g ∈ collect R M G D z} :=
  (cap_le (P.prod P) R M G D' hz).trans
    (outer_mono (s := collect R M G D' (z + X f t))
      (t := {g | paste t f g ∈ collect R M G D z})
      ((ae_X_zero hB).mono fun _ hg h => paste_collect (f := f) (t := t) (z := z) (D := D) (D' := D') (G := G) hm hs hh hg h))

lemma inner_cap (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hm : ∀ i, Monotone (M i)) (D : Finset ℕ) (hz : ‖z‖ < r) (hr : r ≤ R) :
    capital (P.prod P) R M G D r ≤ (P.prod P).real (collect R M G D z) := by
  have h0 := (norm_nonneg z).trans hz.le
  have hl := first_law hB.toIsPreBrownianReal (rim_closed r) (reach hB hz)
  have hn : 0 ≤ capital (P.prod P) R M G D r := le_cap h0 fun _ _ => measureReal_nonneg
  rw [← one_mul (capital _ _ _ _ _ _), ← probReal_univ (μ := P.prod P)]
  refine outer_single hl _ _ hn ?_
  filter_upwards [ae_X_zero hB.toIsPreBrownianReal,reach hB hz] with f hf hh
  intro _
  exact collect_section hB.toIsPreBrownianReal hm (t := first (rim r) z f) (f := f) (z := z)
    (D := D) (D' := D) (fun s hs => (before_rim hf hz s hs).trans_le hr)
    (fun _ hi h => (h hi).elim) (first_mem (rim_closed r) hh).2

lemma double_size (hk : 0 < k) : 2 * sizeAt k = sizeAt (k-1) := by
  have h := size_next (k-1)
  rw [Nat.sub_add_cancel hk] at h
  linarith

lemma cap_step (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hm : ∀ i, Monotone (M i)) (G : Finset ℕ → Prop) (D : Finset ℕ) (hk : a < k)
    (hb : k ≤ b) (hz : ‖z‖ = sizeAt k)
    (hp : p/2 ≤ (P.prod P).real (trial (M k) (sizeAt k) z)) :
    let w := capital (P.prod P) (sizeAt a) M G
    w D (sizeAt (min (k+1) b)) + (1-p)*w D (sizeAt (k-1)) +
      p*w (D.erase k) (sizeAt (k-1)) ≤
      2 * (P.prod P).real (collect (sizeAt a) M G D z) := by
  intro w
  have hr := size_pos k
  have he := double_size (show 0 < k by omega)
  have hr' : 2 * sizeAt k ≤ sizeAt a := he.le.trans (size_strict.antitone (by omega))
  have law := first_law hB.toIsPreBrownianReal (shell_closed _) (reach_shell hB hr hz)
  refine outer_half law _ _ _ (up_meas hr z) (up_half hB hr hz)
    (cap_erase (size_pos (k-1)).le k) hp ?_
  filter_upwards [ae_annulusHitOuter_or_inner hB (show sizeAt k/2 < ‖z‖ by linarith)
    (show ‖z‖ < 2*sizeAt k by linarith)] with f hf
  let u := first (shell (sizeAt k)) z f
  refine ⟨fun hu => ?_,fun hd => ?_,fun hm' => ⟨hm'.1,?_⟩⟩
  · have h := up_info hu
    exact collect_section hB.toIsPreBrownianReal hm (t := u) (z := z) (f := f) (D' := D) (D := D)
      (fun s hs => (h.1 s hs).trans_le hr') (fun _ hi h' => (h' hi).elim) (h.2.trans he)
  · have h := down_info (hf.resolve_left hd)
    have hh : ‖z + X f u‖ = sizeAt (k+1) := h.2.trans (size_next k).symm
    have hlow : w D (sizeAt (min (k+1) b)) ≤
        (P.prod P).real (collect (sizeAt a) M G D (z + X f u)) := by
      rcases lt_or_eq_of_le hb with hlt | rfl
      · rw [min_eq_left hlt]
        exact cap_le _ _ _ _ _ hh
      rw [min_eq_right (Nat.le_succ k)]
      exact inner_cap hB hm D (hh.trans_lt (size_strict (Nat.lt_succ_self k)))
        (size_strict.antitone hk.le)
    refine hlow.trans (outer_mono ?_)
    filter_upwards [ae_X_zero hB.toIsPreBrownianReal] with g hg
    intro hg'
    exact paste_collect (f := f) (t := u) (z := z) (D := D) (D' := D) hm
      (fun s hs => (h.1 s hs).trans_le hr') (fun _ hi h' => (h' hi).elim) hg hg'
  · have h := up_info hm'.1
    refine collect_section hB.toIsPreBrownianReal hm (t := u) (z := z) (f := f)
      (D' := D.erase k) (D := D) (fun s hs => (h.1 s hs).trans_le hr') ?_ (h.2.trans he)
    intro i hi he'
    have hik : i = k := by
      by_contra hh
      exact he' (Finset.mem_erase.mpr ⟨hh,hi⟩)
    subst i
    exact marked_of_stay (hm k) hm'.2 h.2 u.2


/-- Comparison for the reflected radial walk. At level k there is probability
p/2 of erasing k and stepping out, (1-p)/2 of stepping out without erasure,
and 1/2 of stepping in. The inner endpoint b reflects. -/
lemma comparison (hp : 0 < p) (hp' : p ≤ 1) (hab : a ≤ b)
    (w : Finset ℕ → ℕ → ℝ)
    (step : ∀ A ⊆ D, ∀ k, a < k → k ≤ b →
      w A (min (k+1) b) + (1-p) * w A (k-1) + p * w (A.erase k) (k-1) ≤ 2 * w A k)
    (last : ∀ A ⊆ D, 0 ≤ w A a) : 0 ≤ w D b := by
  classical
  let S := D.powerset ×ˢ Finset.Icc a b
  have mem (A : Finset ℕ) (k : ℕ) (hA : A ⊆ D) (hk : a ≤ k) (h' : k ≤ b) : (A,k) ∈ S :=
    Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hA,Finset.mem_Icc.mpr ⟨hk,h'⟩⟩
  obtain ⟨⟨B,j⟩,hb,hm⟩ := Finset.exists_min_image S (fun v => w v.1 v.2)
    ⟨_,mem D b (Finset.Subset.refl _) hab le_rfl⟩
  have low (A : Finset ℕ) (hA : A ⊆ D) (k : ℕ) (hk : a ≤ k) (h' : k ≤ b) :
      w B j ≤ w A k := hm _ (mem A k hA hk h')
  let T := S.filter (fun v => w v.1 v.2 = w B j)
  obtain ⟨⟨A,k⟩,ha,hmin⟩ := Finset.exists_min_image T Prod.snd
    ⟨(B,j),Finset.mem_filter.mpr ⟨hb,rfl⟩⟩
  obtain ⟨hA,he⟩ := Finset.mem_filter.mp ha
  change w A k = w B j at he
  obtain ⟨hA,hk⟩ := Finset.mem_product.mp hA
  have hsub : A ⊆ D := Finset.mem_powerset.mp hA
  obtain ⟨hl,hr⟩ : a ≤ k ∧ k ≤ b := Finset.mem_Icc.mp hk
  refine le_trans ?_ (low D (Finset.Subset.refl _) b hab le_rfl)
  rcases eq_or_lt_of_le hl with rfl | hk'
  · rw [← he]
    exact last A hsub
  have hsub' : A.erase k ⊆ D := (Finset.erase_subset _ _).trans hsub
  have he' : w (A.erase k) (k-1) = w B j := by
    refine le_antisymm ?_ (low _ hsub' _ (by omega) (by omega))
    apply le_of_mul_le_mul_left _ hp
    have h1 := mul_le_mul_of_nonneg_left (low A hsub (k-1) (by omega) (by omega))
      (sub_nonneg.mpr hp')
    linarith only [h1,step A hsub k hk' hr,he,low A hsub (min (k+1) b) (by omega) (by omega)]
  have hle : k ≤ k-1 := hmin (A.erase k,k-1)
    (Finset.mem_filter.mpr ⟨mem _ _ hsub' (by omega) (by omega),he'⟩)
  omega

/-- The cost of losing level j, evaluated from the current level k.
The flat part applies when the path must first come back out through j. -/
def charge (p : ℝ) (w : ℕ → ℝ) (j k : ℕ) : ℝ := w j * (1 + p * ((j-k : ℕ) : ℝ))
def budget (p : ℝ) (w : ℕ → ℝ) (A : Finset ℕ) (k : ℕ) := ∑ j ∈ A, charge p w j k

lemma charge_nonneg {w : ℕ → ℝ} {j : ℕ} (hp : 0 ≤ p) (hw : 0 ≤ w j) (k : ℕ) :
    0 ≤ charge p w j k := by unfold charge; positivity

lemma charge_step {w : ℕ → ℝ} {j : ℕ} (hw : 0 ≤ w j)
    (hj : j ≤ b) (hk : 0 < k) :
    charge p w j (min (k+1) b) + (1-p)*charge p w j (k-1) +
      p * (if j ≠ k then charge p w j (k-1) else 0) ≤ 2 * charge p w j k := by
  unfold charge
  rcases lt_trichotomy j k with h|rfl|h
  · rw [ite_eq_left h.ne, Nat.sub_eq_zero_of_le (by omega : j ≤ min (k+1) b),
      Nat.sub_eq_zero_of_le (by omega : j ≤ k-1),Nat.sub_eq_zero_of_le h.le]
    push_cast
    exact le_of_eq (by ring)
  · rw [ite_eq_right (not_not.mpr rfl), Nat.sub_eq_zero_of_le (by omega : j ≤ min (j+1) b),
      Nat.sub_self,show j - (j-1) = 1 by omega]
    push_cast
    linarith only [mul_nonneg hw (sq_nonneg p)]
  · rw [ite_eq_left h.ne',min_eq_left (show k+1 ≤ b by omega), show j-(k-1) = (j-(k+1))+2 by omega,
      show j-k = (j-(k+1))+1 by omega]
    push_cast
    exact le_of_eq (by ring)

lemma budget_step {w : ℕ → ℝ} (hw : ∀ j ∈ D, 0 ≤ w j)
    (hd : ∀ j ∈ D, j ≤ b) (hk : 0 < k) :
    budget p w D (min (k+1) b) + (1-p)*budget p w D (k-1) +
      p*budget p w (D.erase k) (k-1) ≤ 2 * budget p w D k := by
  unfold budget
  rw [← Finset.filter_ne',Finset.sum_filter,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j hj => charge_step (p := p) (hw j hj) (hd j hj) hk

theorem weighted (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hm : ∀ i, Monotone (M i)) (hp : 0 < p) (hp' : p ≤ 1)
    (ht : ∀ k, ∀ z : ℂ, ‖z‖ = sizeAt k →
      p/2 ≤ (P.prod P).real (trial (M k) (sizeAt k) z))
    {w : ℕ → ℝ} (hab : a ≤ b) (hd : ∀ j ∈ D, j ≤ b) (hw : ∀ j ∈ D, 0 ≤ w j) :
    1 - ∑ j ∈ D, w j ≤ (P.prod P).real
      (collect (sizeAt a) M (fun J => J ⊆ D ∧ budget p w J a < 1) D 0) := by
  let G (J : Finset ℕ) := J ⊆ D ∧ budget p w J a < 1
  let val (A : Finset ℕ) (k : ℕ) := capital (P.prod P) (sizeAt a) M G A (sizeAt k)
  have hstep : ∀ A ⊆ D, ∀ k, a < k → k ≤ b →
      val A (min (k+1) b) + (1-p)*val A (k-1) + p*val (A.erase k) (k-1) ≤ 2 * val A k := by
    intro A _ k hk hkb
    rw [mul_comm (2:ℝ),← div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    refine le_cap (size_pos k).le fun z hz => ?_
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm _ 2]
    exact cap_step hB hm G A hk hkb hz (ht _ _ hz)
  have hlow : 0 ≤ val D b + budget p w D b - 1 := by
    apply comparison (D := D) hp hp' hab (fun A k => val A k + budget p w A k - 1)
    · intro A hA k hk hb
      have hcost := budget_step (D := A) (w := w) (p := p) (fun j h => hw j (hA h))
        (fun j h => hd j (hA h)) (show 0 < k by omega)
      linarith only [hstep A hA k hk hb,hcost]
    intro A hA
    by_cases hl : budget p w A a < 1
    · have h1 : 1 ≤ val A a := by
        refine le_cap (size_pos a).le fun z _ => ?_
        have heq : collect (sizeAt a) M G A z = univ :=
          eq_univ_of_forall fun f => ⟨0,le_rfl,by simp,A,⟨hA,hl⟩,fun _ hi hn => (hn hi).elim⟩
        rw [heq,probReal_univ]
      have hn : 0 ≤ budget p w A a :=
        Finset.sum_nonneg fun j hj => charge_nonneg hp.le (hw j (hA hj)) _
      linarith
    have hn : 0 ≤ val A a := le_cap (size_pos a).le fun _ _ => measureReal_nonneg
    linarith
  have heq : budget p w D b = ∑ j ∈ D, w j := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [charge,Nat.sub_eq_zero_of_le (hd j hj)]
  rw [heq] at hlow
  exact le_trans (by linarith only [hlow] : 1 - ∑ j ∈ D, w j ≤ val D b)
    (inner_cap hB hm D (by rw [norm_zero]; exact size_pos b) (size_strict.antitone hab))

end
end Conjectures.BrownianBuriedPoints.RootAux


/-
SPDX-License-Identifier: Apache-2.0
Compact selection of countably many Brownian increments with prescribed
outer probability bounds. Uses Goldbach community FiniteContact.Outer.
-/

open Set Topology Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.RootAux
open ExcursionsBrownianBase FiniteContactAux AvoidanceRotationalTube
noncomputable section

variable {P : Measure F} [IsProbabilityMeasure P]

/-- The map records the already chosen increments. Its input is still
unrestricted until time t. -/
structure Stage (μ : Measure Ω) (K : Set Ω) (t q : ℝ) where
  run : Ω → Ω
  free : ∀ f s, s ≤ t → X (run f) s = X f s
  risk : μ.real {f | run f ∉ K} < 1 - q

def fits (a b : ℝ) (f g : Ω) :=
  ∀ s ∈ Icc (0:ℝ) (b-a), X f (a+s) = X f a + X g s

lemma fits_closed (a b : ℝ) (g : Ω) : IsClosed {f | fits a b f g} := by
  simp only [fits,ofPred_forall]
  exact isClosed_iInter fun s => isClosed_iInter fun _ =>
    isClosed_eq (by unfold X; fun_prop) (by unfold X; fun_prop)

lemma choose_step (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    {K E : Set Ω} {a b q q' : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hq : 0 ≤ q') (hq' : q' ≤ q) (hu : q' ≤ 1)
    (hE : 1 - (q-q') ≤ (P.prod P).real E)
    (U : Stage (P.prod P) K b q) :
    ∃ V : Stage (P.prod P) K a q', range V.run ⊆ range U.run ∧
      ∃ g ∈ E, ∀ f ∈ closure (range V.run), fits a b f g := by
  let t := a.toNNReal
  have ht : (t : ℝ) = a := Real.coe_toNNReal _ ha
  have hex : ∃ g ∈ E, X g 0 = 0 ∧
      (P.prod P).real {f | U.run (paste t f g) ∉ K} < 1 - q' := by
    by_contra! hn
    have h := outer_single ((paste_preserving hB t).comp Measure.measurePreserving_swap)
      {f | U.run f ∉ K} E (sub_nonneg.mpr hu)
      ((ae_X_zero hB).mono fun g hg hge => hn g hge hg)
    have hp := mul_le_mul_of_nonneg_right hE (sub_nonneg.mpr hu)
    linarith only [h,hp,U.risk,mul_nonneg (sub_nonneg.mpr hq') hq]
  obtain ⟨g,hg,hz,hr⟩ := hex
  let V : Stage (P.prod P) K a q' := ⟨fun f => U.run (paste t f g), by
    intro f s hs
    rw [U.free _ _ (hs.trans hab),X_paste_before (by rwa [ht] : s ≤ (t:ℝ))], hr⟩
  refine ⟨V,?_,g,hg,?_⟩
  · rintro _ ⟨f,rfl⟩
    exact ⟨paste t f g,rfl⟩
  have hsub : range V.run ⊆ {f | fits a b f g} := by
    rintro _ ⟨f,rfl⟩ s hs
    change X (U.run (paste t f g)) (a+s) = X (U.run (paste t f g)) a + X g s
    rw [U.free _ _ (by linarith [hs.2]),U.free _ _ hab,← ht,
      X_paste_after hs.1 _ _ hz, X_paste_before le_rfl]
  exact fun _ hf => closure_minimal hsub (fits_closed a b g) hf

theorem choose_all (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    {t q : ℕ → ℝ} {E : ℕ → Set Ω} {K : Set Ω} (hc : IsCompact K)
    (hm : q 0 < (P.prod P).real K)
    (ht : ∀ n, 0 ≤ t (n+1) ∧ t (n+1) ≤ t n)
    (hq : ∀ n, 0 ≤ q (n+1) ∧ q (n+1) ≤ q n ∧ q (n+1) ≤ 1)
    (hE : ∀ n, 1 - (q n - q (n+1)) ≤ (P.prod P).real (E n)) :
    ∃ f ∈ K, ∀ n, ∃ g ∈ E n, fits (t (n+1)) (t n) f g := by
  let S (n : ℕ) := Stage (P.prod P) K (t n) (q n)
  let init : S 0 := ⟨id,fun _ _ _ => rfl, by
    change (P.prod P).real Kᶜ < _
    rw [probReal_compl_eq_one_sub hc.isClosed.measurableSet]
    exact sub_lt_sub_left hm _⟩
  have step (n : ℕ) (U : S n) :
      ∃ V : S (n+1), range V.run ⊆ range U.run ∧
        ∃ g ∈ E n, ∀ f ∈ closure (range V.run), fits (t (n+1)) (t n) f g :=
    choose_step hB (ht n).1 (ht n).2 (hq n).1 (hq n).2.1 (hq n).2.2 (hE n) U
  let V (n : ℕ) : S n := Nat.rec (motive := S) init (fun i u => (step i u).choose) n
  have hv (n : ℕ) : range (V (n+1)).run ⊆ range (V n).run ∧
      ∃ g ∈ E n, ∀ f ∈ closure (range (V (n+1)).run), fits (t (n+1)) (t n) f g :=
    (step n (V n)).choose_spec
  let C (n : ℕ) := K ∩ closure (range (V n).run)
  have hn (n : ℕ) : (C n).Nonempty := by
    by_contra hno
    have he : {f | (V n).run f ∉ K} = univ :=
      eq_univ_of_forall fun f hf => hno ⟨_,hf,subset_closure (mem_range_self f)⟩
    have hr := (V n).risk
    rw [he,probReal_univ] at hr
    linarith [(hq n).1,(hq n).2.1]
  obtain ⟨f,hf⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
    (fun n => inter_subset_inter Subset.rfl (closure_mono (hv n).1)) hn
    (hc.inter_right isClosed_closure) (fun _ => hc.isClosed.inter isClosed_closure)
  refine ⟨f,(mem_iInter.mp hf 0).1,fun n => ?_⟩
  obtain ⟨g,hg,hg'⟩ := (hv n).2
  exact ⟨g,hg,hg' f (mem_iInter.mp hf (n+1)).2⟩

/-- The sets of admissible increments need not be measurable. The compact
set is chosen inside the prescribed full event, and each step retains actual
increments by closed equalities before taking the intersection. -/
theorem select_increments (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    {t : ℕ → ℝ} {E : ℕ → Set Ω} {C : ℝ} (hC : 0 < C)
    (ht : ∀ᶠ n in atTop, 0 ≤ t (n+1) ∧ t (n+1) ≤ t n)
    (hE : ∀ᶠ n in atTop, 1 - C * sizeAt n ≤ (P.prod P).real (E n))
    {A : Ω → Prop} (hA : ∀ᵐ f ∂P.prod P, A f) :
    ∃ f, A f ∧ ∀ᶠ n in atTop, ∃ g ∈ E n, fits (t (n+1)) (t n) f g := by
  obtain ⟨N,hs,hm,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp hA)
  have hp : 0 < (P.prod P) Nᶜ := by rw [(prob_compl_eq_one_iff hm).mpr hz]; exact zero_lt_one
  obtain ⟨K,hk,hc,hp'⟩ :=
    hm.compl.exists_lt_isCompact_of_ne_top (measure_ne_top _ _) hp
  have hpos := ENNReal.toReal_pos hp'.ne' (measure_ne_top _ _)
  let q (n : ℕ) := 2*C * sizeAt n
  have hlim : Tendsto q atTop (𝓝 0) := by
    have hh : Tendsto sizeAt atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [mul_zero] using hh.const_mul (2*C)
  obtain ⟨n,hn⟩ := eventually_atTop.mp (ht.and (hE.and (hlim.eventually (gt_mem_nhds hpos))))
  have hq (i : ℕ) : q (i+1) = q i / 2 := by unfold q; rw [size_next]; ring
  have hqp (i : ℕ) : 0 < q i := mul_pos (by positivity) (size_pos _)
  have hq' (i : ℕ) : 0 ≤ q (n+i+1) ∧ q (n+i+1) ≤ q (n+i) ∧ q (n+i+1) ≤ 1 := by
    have he : q (n+i) < (P.prod P).real K := (hn _ (Nat.le_add_right n i)).2.2
    rw [hq]
    constructor
    · exact (half_pos (hqp _)).le
    exact ⟨(half_lt_self (hqp _)).le,(half_lt_self (hqp _)).le.trans (he.le.trans measureReal_le_one)⟩
  obtain ⟨f,hf,hf'⟩ := choose_all hB (t := fun i => t (n+i)) (q := fun i => q (n+i))
    (E := fun i => E (n+i)) hc (hn n le_rfl).2.2 (fun i => (hn _ (Nat.le_add_right n i)).1) hq'
    (by
      intro i
      change 1 - (q (n+i) - q (n+i+1)) ≤ _
      rw [hq, show q (n+i) - q (n+i) / 2 = C * sizeAt (n+i) by unfold q; ring]
      exact (hn _ (Nat.le_add_right n i)).2.1)
  refine ⟨f,Classical.byContradiction fun h => hk hf (hs h),eventually_atTop.mpr ⟨n,?_⟩⟩
  intro j hj
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hj
  exact hf' i

end
end Conjectures.BrownianBuriedPoints.RootAux


/-
SPDX-License-Identifier: Apache-2.0
Two staggered families of intervals. Each must fill its central band because
the other family changes increments there. In the remaining bands the second
family only needs to pay for the exceptional levels missed by the first.
-/

open Set Filter MeasureTheory
open scoped Classical
namespace Conjectures.BrownianBuriedPoints.RootAux
noncomputable section

def outside (m : ℕ) := m^4 + m + 1
def broad (m : ℕ) := Finset.Icc (m^4 + 2*m^3) (256*m^4 - 16*m)
def central (m : ℕ) := Finset.Icc (16*m^4 - 16*m^3) (16*m^4 + 16*m^3)
def wanted (m : ℕ) (N : Set ℕ) := (broad m).filter (fun j => j ∈ N ∧ j ∉ central m)
def request (m : ℕ) (N : Set ℕ) := central m ∪ wanted m N
def feasible (m : ℕ) (N : Set ℕ) (H : ℕ) :=
  0 < H ∧ (wanted m N).card ≤ 256*m^2*H
def covers (m : ℕ) (N : Set ℕ) (H : ℕ) (M : Set ℕ) :=
  (∀ j ∈ central m, j ∉ M) ∧ ((broad m).filter (fun j => j ∈ N ∩ M)).card < H

variable {m j H : ℕ} {N M : Set ℕ} {p : ℝ}

lemma powers (hm : 2 ≤ m) : m+1 ≤ m^3 ∧ 2*m^3 ≤ m^4 := by
  have h : m^2 ≤ m^3 := Nat.pow_le_pow_right (by omega) (by omega)
  constructor
  · nlinarith
  rw [show m^4 = m*m^3 by ring]
  exact Nat.mul_le_mul_right _ hm

lemma central_sub (hm : 2 ≤ m) : central m ⊆ broad m := by
  intro i hi
  obtain ⟨h,h'⟩ := powers hm
  simp only [central,broad,Finset.mem_Icc] at hi ⊢
  omega

lemma requested (hm : 2 ≤ m) : request m N ⊆ broad m := by
  intro i hi
  rcases Finset.mem_union.mp hi with h|h
  · exact central_sub hm h
  exact (Finset.mem_filter.mp h).1

lemma distances (hm : 2 ≤ m) (hj : j ∈ broad m) :
    m^3 ≤ j - outside m ∧ j + 16*m ≤ (4*m)^4 := by
  have ⟨h,h'⟩ := powers hm
  simp only [broad,Finset.mem_Icc] at hj
  unfold outside
  norm_num [mul_pow]
  omega

lemma central_depth (hm : 2 ≤ m) (hj : j ∈ central m) :
    m^4 ≤ j - outside m := by
  have ⟨h,h'⟩ := powers hm
  simp only [central,Finset.mem_Icc] at hj
  unfold outside
  omega

lemma first_feasible (hm : 2 ≤ m) : feasible m univ (m^2) := by
  have sub (U : Set ℕ) : wanted m U ⊆ broad m := Finset.filter_subset _ _
  refine ⟨by positivity, (Finset.card_le_card (sub univ)).trans ?_⟩
  rw [broad,Nat.card_Icc,show 256*m^2*m^2 = 256*m^4 by ring]
  have := powers hm
  omega

lemma second_feasible (hm : 2 ≤ m) (h : covers m univ (m^2) M)
    (h' : covers (4*m) univ ((4*m)^2) M) : feasible (2*m) M 1 := by
  let B (n : ℕ) (U : Set ℕ) := (broad n).filter (fun j => j ∈ U ∩ M)
  let A (n : ℕ) := B n univ
  have inc (n : ℕ) (U : Set ℕ) (i : ℕ) (h1 : i ∈ broad n) (h2 : i ∈ U) (h3 : i ∈ M) :
      i ∈ B n U := Finset.mem_filter.mpr ⟨h1,h2,h3⟩
  have hs : wanted (2*m) M ⊆ A m ∪ A (4*m) := by
    intro i hi
    obtain ⟨hb,hM,hc⟩ := Finset.mem_filter.mp hi
    apply Finset.mem_union.mpr
    have ⟨h1,h2⟩ := powers hm
    suffices i ∈ broad m ∨ i ∈ broad (4*m) from
      this.imp (fun h₁ => inc _ univ i h₁ (mem_univ _) hM)
        (fun h₁ => inc _ univ i h₁ (mem_univ _) hM)
    norm_num [broad,central,mul_pow] at hb hc ⊢
    omega
  refine ⟨by decide,(Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans ?_)⟩
  have h1 : (A m).card < m^2 := h.2
  have h2 : (A (4*m)).card < (4*m)^2 := h'.2
  norm_num [mul_pow] at h2 ⊢
  omega

lemma interval_filled (hm : 2 ≤ m) (h : covers m univ (m^2) M)
    (h' : covers (4*m) univ ((4*m)^2) M) (g : covers (2*m) M 1 N)
    (hj : 16*m^4 ≤ j) (hj' : j < 16*(4*m)^4) : j ∉ M ∩ N := by
  rintro ⟨hmj,hnj⟩
  have ha : j ∉ central m := fun e => h.1 _ e hmj
  have hb : j ∉ central (4*m) := fun e => h'.1 _ e hmj
  have hc : j ∉ broad (2*m) := by
    intro he
    have hh := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ g.2)
    have ho := Finset.card_eq_zero.mp hh
    have hi : j ∈ (broad (2*m)).filter (fun i => i ∈ M ∩ N) :=
      Finset.mem_filter.mpr ⟨he,hmj,hnj⟩
    rw [ho] at hi
    exact Finset.notMem_empty _ hi
  have ⟨h1,h2⟩ := powers hm
  norm_num [broad,central,mul_pow] at ha hb hc hj'
  omega

lemma all_filled (h : ∀ᶠ i : ℕ in atTop, covers (4^i) univ ((4^i)^2) M)
    (g : ∀ᶠ i : ℕ in atTop, covers (2*4^i) M 1 N) :
    ∀ᶠ j : ℕ in atTop, j ∉ M ∩ N := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (h.and g)
  filter_upwards [eventually_ge_atTop (16*256^(k+1))] with j hj
  have hpow : 256^(k+1) ≤ j / 16 := Nat.le_div_iff_mul_le (by decide) |>.mpr
    (by rwa [mul_comm])
  obtain ⟨i,hi,hi'⟩ := exists_nat_pow_near (le_trans (Nat.one_le_pow _ _ (by decide)) hpow)
    (by decide : 1 < (256:ℕ))
  have hki : k+1 ≤ i := by
    by_contra! hn
    exact hi'.not_ge ((Nat.pow_le_pow_right (by decide) hn).trans hpow)
  have hm : 2 ≤ 4^i := (show 2 ≤ 4^1 by decide).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hnext := (hk (i+1) (by omega)).1
  rw [pow_succ'] at hnext
  apply interval_filled hm (hk i (by omega)).1 hnext (hk i (by omega)).2
  · rw [pow_right_comm,show (4:ℕ)^4 = 256 by decide,mul_comm]
    exact (Nat.le_div_iff_mul_le (by decide)).mp hi
  · rw [← pow_succ',pow_right_comm,show (4:ℕ)^4 = 256 by decide,mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by decide)).mp hi'

def fee (p : ℝ) (m H j : ℕ) :=
  if j ∈ central m then 1/(p*(m:ℝ)^4) else 1/(p*(m:ℝ)^3*H)

lemma fee_nonneg (hp : 0 < p) (m H j : ℕ) : 0 ≤ fee p m H j := by
  unfold fee
  split <;> positivity

lemma sum_fee (hm : 2 ≤ m) (hp : 0 < p) (h : feasible m N H) :
    ∑ j ∈ request m N, fee p m H j ≤ 289/(p*m) := by
  have hcen : (central m).card ≤ 33*m^3 := by
    rw [central,Nat.card_Icc]
    have := powers hm
    omega
  have hd : Disjoint (central m) (wanted m N) :=
    Finset.disjoint_left.mpr fun _ hc hw => (Finset.mem_filter.mp hw).2.2 hc
  have h1 : ∑ j ∈ central m, fee p m H j = (central m).card * (1/(p*(m:ℝ)^4)) := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_congr rfl fun _ hj => ite_eq_left hj
  have h2 : ∑ j ∈ wanted m N, fee p m H j =
      (wanted m N).card * (1/(p*(m:ℝ)^3*H)) := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_congr rfl fun _ hj => ite_eq_right (Finset.mem_filter.mp hj).2.2
  have hH := h.1
  have hm0 : 0 < m := by omega
  rw [request, Finset.sum_union hd,h1,h2]
  calc
    _ ≤ (33*(m:ℝ)^3)*(1/(p*m^4)) + (256*(m:ℝ)^2*H)*(1/(p*m^3*H)) := by
      have hcard := h.2
      exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hcen) (by positivity))
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity))
    _ = _ := by field_simp; ring

lemma charge_bounds (hm : 2 ≤ m) (hp : 0 < p) (hH : 0 < H) (hj : j ∈ broad m) :
    1/(H:ℝ) ≤ charge p (fee p m H) j (outside m) ∧
    (j ∈ central m → 1 ≤ charge p (fee p m H) j (outside m)) := by
  have hm0 : 0 < m := by omega
  unfold charge fee
  split
  · next hc =>
    have hd : (m:ℝ)^4 ≤ ((j-outside m : ℕ) : ℝ) := by exact_mod_cast central_depth hm hc
    have he : (1:ℝ) ≤ 1/(p*m^4)*(1+p*((j-outside m : ℕ) : ℝ)) := by
      rw [one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_left hd hp.le]
    exact ⟨(div_le_self zero_le_one (by exact_mod_cast hH : (1:ℝ) ≤ H)).trans he,fun _ => he⟩
  · next hc =>
    have hd : (m:ℝ)^3 ≤ ((j-outside m : ℕ) : ℝ) := by exact_mod_cast (distances hm hj).1
    refine ⟨?_,fun h => (hc h).elim⟩
    rw [one_div,one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
    rw [← mul_assoc, mul_comm (H:ℝ)⁻¹, mul_assoc, inv_mul_cancel₀ (by positivity : (H:ℝ) ≠ 0)]
    linarith [mul_le_mul_of_nonneg_left hd hp.le]

lemma coverage (hm : 2 ≤ m) (hp : 0 < p) (hH : 0 < H) {J : Finset ℕ}
    (hs : J ⊆ request m N) (hb : budget p (fee p m H) J (outside m) < 1)
    (hw : ∀ j ∈ request m N, j ∉ J → j ∉ M) : covers m N H M := by
  have hc (i) (hi : i ∈ J) := charge_bounds hm hp hH (requested hm (hs hi))
  have hno (i) (hi : i ∈ central m) : i ∉ M := by
    apply hw _ (Finset.mem_union_left _ hi)
    intro he
    exact hb.not_ge (((hc _ he).2 hi).trans (Finset.single_le_sum
      (f := fun j => charge p (fee p m H) j (outside m))
      (fun _ _ => charge_nonneg hp.le (fee_nonneg hp _ _ _) _) he))
  refine ⟨hno,lt_of_le_of_lt (Finset.card_le_card (t := J) ?_) ?_⟩
  · intro i hi
    obtain ⟨hi,hN,hM⟩ := Finset.mem_filter.mp hi
    exact Classical.byContradiction fun hn => hw i (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨hi,hN,fun e => hno _ e hM⟩)) hn hM
  have ht : ∑ _i ∈ J, 1/(H:ℝ) < 1 :=
    (Finset.sum_le_sum fun i hi => (hc i hi).1).trans_lt hb
  rw [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_lt_one (by positivity)] at ht
  exact_mod_cast ht

end
end Conjectures.BrownianBuriedPoints.RootAux
