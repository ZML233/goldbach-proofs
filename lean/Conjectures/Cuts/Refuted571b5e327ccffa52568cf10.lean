import Mathlib
/- INSERT has no pseudometric or compactness requirement on Raw'.
   Approximating two-point metrics can have lifts whose new diagonal
   is the reciprocal distance. The closed equation persists at the
   proposed lift of the zero metric, where it is impossible. -/
namespace EscapingDiagonal
noncomputable section

def dist (r : ℝ) (x y : Bool) := if x = y then 0 else r
def base := dist '' Set.Ioi (0:ℝ)
def lifts : Set (Option Bool → Option Bool → ℝ) :=
  {g | g none none * g (some true) (some false) = 1}

lemma approx : dist 0 ∈ closure base := by
  apply map_mem_closure (f := dist) (s := Set.Ioi (0:ℝ))
  · apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    by_cases h : i = j <;> simp only [dist,h,↓reduceIte] <;> fun_prop
  · rw [closure_Ioi]
    exact Set.mem_Ici.mpr le_rfl
  · exact Set.mapsTo_image _ _

lemma closed : IsClosed lifts := by
  unfold lifts
  exact isClosed_eq (by fun_prop) continuous_const

def lift (r : ℝ) (a b : Bool) (t : ℝ) : Option Bool → Option Bool → ℝ
  | some x, some y => dist r x y
  | some _, none => t * dist r a b
  | none, some _ => (1 - t) * dist r a b
  | none, none => r⁻¹

lemma lifted {r : ℝ} (hr : 0 < r) (a b : Bool) (t : ℝ) : lift r a b t ∈ lifts := by
  change r⁻¹ * r = 1
  exact inv_mul_cancel₀ hr.ne'

lemma site_eq {r t l : ℝ} (hr : 0 < r) (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (x y z : Bool) (h0 : dist r x z = l)
    (h1 : dist r x y = t*l) (h2 : dist r y z = (1-t)*l) :
    l = 0 ∧ x = y ∧ y = z := by
  have ht' := ht.1
  have ht'' := ht.2
  have htl := mul_pos ht' hr
  have hut := mul_lt_of_lt_one_left hr ht''
  cases x <;> cases y <;> cases z <;> norm_num [dist] at * <;>
    subst l <;> try rfl
  all_goals first | linarith | simp

lemma flat {B : Type} (f : (Bool → B) → ℝ)
    (h : ∀ z j i, f z = f (Function.update z j i)) (z w : Bool → B) :
    f z = f w := by
  have he : Function.update (Function.update z false (w false)) true (w true) = w := by
    ext j
    cases j <;> simp
  exact (h z false (w false)).trans ((h _ true (w true)).trans (congrArg f he))
end
end EscapingDiagonal

theorem Conjectures.Cuts.Refuted571b5e327ccffa52568cf10 : ¬ (by
  classical
  exact
    ∀ {S : Type} (Raw : Set (S → S → ℝ)) (Raw' : Set (Option S → Option S → ℝ)) (d : S → S → ℝ),
      let PM : ∀ {A : Type}, (A → A → ℝ) → Prop := fun {A} δ =>
        (∀ x y : A, 0 ≤ δ x y) ∧ (∀ x : A, δ x x = 0) ∧
          (∀ x y : A, δ x y = δ y x) ∧ (∀ x y z : A, δ x z ≤ δ x y + δ y z);
      let Between : ∀ {A : Type}, (A → A → ℝ) → A → A → A → ℝ → Prop :=
        fun {A} δ a b z t => δ a z = t * δ a b ∧ δ z b = (1 - t) * δ a b;
      let coord : ℝ → Option Bool → ℝ := fun t k =>
        match k with
        | none => 0
        | some b => if b then 1 else t;
      let kd : (Bool → Option Bool → S) → (S → S → ℝ) → (Bool → Option Bool) → ℝ :=
        fun site δ z => δ (site false (z false)) (site true (z true)) * Real.log 2;
      let Near : (S → S → ℝ) → (Option Bool → S) → ℝ → ℝ → ℝ → ℝ → Prop :=
        fun δ site t length h η => ∀ i j : Option Bool,
          |δ (site i) (site j) - |coord t i - coord t j| * length| * (1 + |h|) ≤ η;
      let Drift : ℝ → (Bool → ℝ) → (Bool → ℝ) → ((Bool → Option Bool) → ℝ) → Prop :=
        fun t length h bias => ∀ (z : Bool → Option Bool) (j : Bool) (i : Option Bool),
          bias z = bias (Function.update z j i) + (coord t (z j) - coord t i) * (length j * h j);
      let Land : Prop :=
        ∀ (e : S → S → ℝ), e ∈ Raw → PM e →
        ∀ (site : Bool → Option Bool → S) (length : Bool → ℝ) (t : ℝ),
          t ∈ Set.Ioo 0 1 → (∀ j : Bool, 0 ≤ length j) →
          (∀ (j : Bool) (i k : Option Bool), e (site j i) (site j k) = |coord t i - coord t k| * length j) →
          ∀ (C : ℝ), 0 ≤ C →
          ∃ η : ℝ, 0 < η ∧
          ∀ (a : S), e a a ≤ C → (∀ (j : Bool) (i : Option Bool), e a (site j i) ≤ C) →
          ∀ (h : Bool → ℝ), (∀ j : Bool, Near e (site j) t (length j) (h j) η) →
          ∀ (bias : (Bool → Option Bool) → ℝ), Drift t length h bias →
          ∀ (f : (Bool → Option Bool) → ℝ) (b : ℝ),
            (1 - t) * f (fun _ => (none : Option Bool)) + t * f (fun _ => (some true : Option Bool)) < b →
          ∀ (val : (Bool → Option Bool) → WithBot ℝ),
            (∀ z : Bool → Option Bool, val z = ↑(kd site e z)) →
            (∀ z : Bool → Option Bool, val z ≤ ↑(bias z + f z)) →
            val (fun _ => (some false : Option Bool)) ≤
              ↑(bias (fun _ => (some false : Option Bool)) + b);
      let PSEUDO : Prop :=
        (∀ e ∈ Raw, PM e) → d ∈ closure Raw → PM d;
      let INSERT : Prop :=
        (∀ e ∈ Raw, PM e) →
        (∀ (e : S → S → ℝ), e ∈ Raw → ∀ (a b : S) (t : ℝ), t ∈ Set.Icc 0 1 →
          ∃ g ∈ Raw', (fun x y => g (some x) (some y)) = e ∧
            Between g (some a) (some b) (none : Option S) t) →
        d ∈ closure Raw → ∀ (a b : S) (t : ℝ), t ∈ Set.Icc 0 1 →
          ∃ e ∈ closure Raw', (fun x y => e (some x) (some y)) = d ∧
            Between e (some a) (some b) (none : Option S) t;
      let KNOT : Prop :=
        (∀ e ∈ Raw, PM e) → d ∈ closure Raw →
        ∀ (site : Bool → Option Bool → S) (length : Bool → ℝ), (∀ j : Bool, 0 ≤ length j) →
        ∀ (t : ℝ), t ∈ Set.Ioo 0 1 →
        (∀ (j : Bool) (i k : Option Bool), d (site j i) (site j k) = |coord t i - coord t k| * length j) →
        kd site d (fun _ => (some false : Option Bool)) ≤
          (1 - t) * kd site d (fun _ => (none : Option Bool)) +
            t * kd site d (fun _ => (some true : Option Bool));
      let CONVEX : Prop :=
        (∀ e ∈ Raw, PM e) → d ∈ closure Raw →
        ∀ (x y z X Y Z : S) (t : ℝ), t ∈ Set.Icc 0 1 →
          Between d x y z t → Between d X Y Z t →
          d z Z ≤ (1 - t) * d x X + t * d y Y;
      Land → (PSEUDO ∧ INSERT ∧ KNOT ∧ (KNOT → CONVEX))) := by
  classical
  intro H
  have proj {A B C D : Prop} (h : A → B ∧ C ∧ D) (ha : A) (hc : ¬C) : False :=
    hc (h ha).2.1
  refine proj (@H Bool EscapingDiagonal.base EscapingDiagonal.lifts
    (EscapingDiagonal.dist 0)) ?_ ?_
  · rintro _ ⟨r,hr,rfl⟩ _ site len t ht _ hsite C _
    refine ⟨1, by norm_num, ?_⟩
    intro a _ _ h _ bias hd f b hf val hv hle
    have eq (j : Bool) : len j = 0 ∧ site j none = site j (some false) ∧
        site j (some false) = site j (some true) := by
      apply EscapingDiagonal.site_eq (t := t) hr ht
      · simpa using hsite j none (some true)
      · simpa [abs_of_pos ht.1] using hsite j none (some false)
      · simpa [abs_of_neg (sub_neg.mpr ht.2)] using hsite j (some false) (some true)
    have hbias (z w : Bool → Option Bool) : bias z = bias w := by
      apply EscapingDiagonal.flat
      intro z j i
      simpa only [(eq j).1,zero_mul,mul_zero,add_zero] using hd z j i
    let z : Bool → Option Bool := fun _ => some false
    have endpoint (w : Bool → Option Bool) :
        EscapingDiagonal.dist r (site false (z false)) (site true (z true)) *
          Real.log 2 ≤ bias z + f w := by
      have h' := hle w
      rw [hv, WithBot.coe_le_coe, hbias w z] at h'
      have aux (j : Bool) : site j (w j) = site j (z j) := by
        rcases w j with _ | i
        · exact (eq j).2.1
        · cases i
          · rfl
          · exact (eq j).2.2.symm
      simpa only [aux] using h'
    rw [hv, WithBot.coe_le_coe]
    change EscapingDiagonal.dist r (site false (z false)) (site true (z true)) *
      Real.log 2 ≤ bias z + b
    linarith only [hf, mul_le_mul_of_nonneg_left (endpoint (fun _ => none))
      (sub_nonneg.mpr ht.2.le),mul_le_mul_of_nonneg_left
      (endpoint (fun _ => some true)) ht.1.le]
  · intro ins
    have hm : ∀ e ∈ EscapingDiagonal.base,
        (∀ x y, 0 ≤ e x y) ∧ (∀ x, e x x = 0) ∧ (∀ x y, e x y = e y x) ∧
          (∀ x y z, e x z ≤ e x y + e y z) := by
      rintro _ ⟨r,hr,rfl⟩
      change 0 < r at hr
      refine ⟨fun x y => ?_,fun x => ?_,fun x y => ?_,fun x y z => ?_⟩
      · unfold EscapingDiagonal.dist
        split <;> linarith
      · simp [EscapingDiagonal.dist]
      · simp [EscapingDiagonal.dist, eq_comm]
      · cases x <;> cases y <;> cases z <;> simp [EscapingDiagonal.dist] <;> linarith
    specialize ins hm (by
      rintro _ ⟨r,hr,rfl⟩ a b t _
      exact ⟨_,EscapingDiagonal.lifted hr a b t,rfl,rfl,rfl⟩)
      EscapingDiagonal.approx false true 0 ⟨le_rfl,zero_le_one⟩
    obtain ⟨g,hg,he,_⟩ := ins
    rw [EscapingDiagonal.closed.closure_eq] at hg
    change g none none * g (some true) (some false) = 1 at hg
    have hzero : g (some true) (some false) = 0 :=
      congrFun (congrFun he true) false
    rw [hzero,mul_zero] at hg
    exact zero_ne_one hg
