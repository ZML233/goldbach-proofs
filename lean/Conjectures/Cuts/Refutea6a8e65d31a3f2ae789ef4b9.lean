import Mathlib
private theorem radBad.{u,v} : ¬
    (∀ {L : Type u} {ι : Type v} [Lattice L] [OrderTop L] {r : L → ℝ} {a b : L} (hab : a ≤ b)
      (hmono : ∀ {x y : L}, x ∈ Set.Icc a b → y ∈ Set.Icc a b → x ≤ y → r x ≤ r y)
      (hsub : ∀ {x y : L}, x ∈ Set.Icc a b → y ∈ Set.Icc a b →
        r (x ⊓ y) + r (x ⊔ y) ≤ r x + r y)
      (s : Finset ι) (f g : ι → L) (hf : ∀ i, f i ∈ Set.Icc a b) (hg : ∀ i, g i ∈ Set.Icc a b)
      (hle : ∀ i ∈ s, f i ≤ g i),
      r (s.inf g ⊓ b) - r (s.inf f ⊓ b) ≤ Finset.sum s (fun i => r (g i) - r (f i))) := by
  classical
  intro step
  let r : ULift.{u} (Bool × Bool) → ℝ := fun p => if p = ⊥ then 0 else 1
  have hm : ∀ x y : ULift.{u} (Bool × Bool), x ≤ y → r x ≤ r y := by
    intro x y hxy
    by_cases h : y = ⊥
    · rw [bot_unique (hxy.trans h.le),h]
    · simp only [r,ite_eq_right h]
      split <;> norm_num
  have hs : ∀ x y : ULift.{u} (Bool × Bool), r (x ⊓ y) + r (x ⊔ y) ≤ r x + r y := by
    intro x y
    by_cases hx : x = ⊥
    · simp [hx]
    by_cases hy : y = ⊥
    · simp [hy,add_comm]
    simp only [r, ite_eq_right hx,ite_eq_right hy]
    split_ifs <;> norm_num
  let f : ULift.{v} Bool → ULift.{u} (Bool × Bool) := fun i => ULift.up (i.down,!i.down)
  have bad := step (a := (⊥ : ULift.{u} (Bool × Bool))) (b := ⊤) (r := r)
    bot_le (fun {_ _} _ _ h => hm _ _ h) (fun {_ _} _ _ => hs _ _)
    ({ULift.up true,ULift.up false} : Finset (ULift.{v} Bool)) f (fun _ => ⊤)
    (fun _ => ⟨bot_le, le_top⟩) (fun _ => ⟨bot_le, le_top⟩) (fun _ _ => le_top)
  have z : f (ULift.up true) ⊓ f (ULift.up false) = ⊥ := by unfold f; decide
  have ht : f (ULift.up true) ≠ ⊥ := by unfold f; decide
  have hf : f (ULift.up false) ≠ ⊥ := by unfold f; decide
  have ht' : (⊤ : ULift.{u} (Bool × Bool)) ≠ ⊥ := by decide
  norm_num [Finset.inf_insert,Finset.inf_singleton,z,r,ht,hf,ht'] at bad

theorem Conjectures.Cuts.Refutea6a8e65d31a3f2ae789ef4b9 : ¬ (by
  classical
  exact
    let harm : ℝ → ℝ → ℝ := fun A c => A * c / (A + c)
    let cap : ℝ → ℝ → ℝ → ℝ := fun a c t => harm (Real.exp t * a) c
    (∀ {L Band : Type*} [Lattice L] [OrderBot L] [OrderTop L]
      (r : L → ℝ) (lo hi coneA w : L)
      (leB : Band → Band → Prop) (splitB : Band → Band → Band → Prop) (ccB : Band → Set ℝ)
      (A : Band) (Phi : Band → ℝ) (Amt : Band → ℝ) (m : ℝ)
      (hlo_hi : lo ≤ hi) (hcone_lo : lo ≤ coneA) (hcone_hi : coneA ≤ hi) (hwhi : w ≤ hi)
      (hmono : ∀ x y, lo ≤ x → x ≤ hi → lo ≤ y → y ≤ hi → x ≤ y → r x ≤ r y)
      (hstrict : ∀ x y, lo ≤ x → x ≤ hi → lo ≤ y → y ≤ hi → x < y → r x < r y)
      (hrank : m * Phi A = r hi - r coneA)
      (hamtA : Amt A = r hi - r (coneA ⊔ w))
      (hIf_add : ∀ I L R, splitB I L R → Phi I = Phi L + Phi R)
      (hamt_super : ∀ I L R, splitB I L R → Amt L + Amt R ≤ Amt I)
      (hpatch : ∀ (P : Band → Prop),
        (∀ I L R, splitB I L R → P L → P R → P I) →
        (∀ t ∈ ccB A, ∃ U ∈ nhds t, ∀ I, leB I A → ccB I ⊆ U → P I) → P A)
      (hlocal : ∀ η ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ ccB A, ∃ U ∈ nhds t,
        ∀ I, leB I A → ccB I ⊆ U → η * (m * Phi I) ≤ Amt I),
      w ≤ coneA) ∧
    (∀ (P : ℝ × ℝ → Prop) (a b : ℝ), a < b →
      (∀ (I L R : ℝ × ℝ), I.1 < I.2 → L.1 < L.2 → R.1 < R.2 →
        L.1 = I.1 → R.2 = I.2 → L.2 = R.1 → P L → P R → P I) →
      (∀ t ∈ Set.Icc a b, ∃ U ∈ nhds t, ∀ J : ℝ × ℝ, J.1 < J.2 → a ≤ J.1 → J.2 ≤ b →
        Set.Icc J.1 J.2 ⊆ U → P J) →
      P (a, b)) ∧
    (∀ {L ι : Type*} [Lattice L] [OrderTop L] {r : L → ℝ} {lo hi : L}
      {s : Finset ι} {T R : ι → L} {coneSup : L} {σ τ : ℝ}
      (hlo_hi : lo ≤ hi)
      (hmono : ∀ x y, lo ≤ x → x ≤ hi → lo ≤ y → y ≤ hi → x ≤ y → r x ≤ r y)
      (hTlo : ∀ i, lo ≤ T i) (hThi : ∀ i, T i ≤ hi)
      (hRlo : ∀ i, lo ≤ R i) (hRhi : ∀ i, R i ≤ hi)
      (hcone_lo : lo ≤ coneSup) (hcone_hi : coneSup ≤ hi)
      (hlo_infT : lo ≤ s.inf T ⊓ hi) (hlo_infR : lo ≤ s.inf R ⊓ hi)
      (hcone_inf : coneSup ≤ s.inf T ⊓ hi)
      (h_inf_le : s.inf R ⊓ hi ≤ s.inf T ⊓ hi)
      (hexp : r (s.inf T ⊓ hi) - r (s.inf R ⊓ hi) ≤ Finset.sum s (fun i => r (T i) - r (R i)))
      (hdiff : ∀ i ∈ s, r (T i) - r (R i) = σ - τ)
      (hdir : r hi - r (s.inf R ⊓ hi) = (s.card : ℝ) * σ),
      (s.card : ℝ) * τ ≤ r hi - r coneSup) ∧
    (∀ {L ι : Type*} [Lattice L] [OrderTop L] {r : L → ℝ} {a b : L} (hab : a ≤ b)
      (hmono : ∀ {x y : L}, x ∈ Set.Icc a b → y ∈ Set.Icc a b → x ≤ y → r x ≤ r y)
      (hsub : ∀ {x y : L}, x ∈ Set.Icc a b → y ∈ Set.Icc a b →
        r (x ⊓ y) + r (x ⊔ y) ≤ r x + r y)
      (s : Finset ι) (f g : ι → L) (hf : ∀ i, f i ∈ Set.Icc a b) (hg : ∀ i, g i ∈ Set.Icc a b)
      (hle : ∀ i ∈ s, f i ≤ g i),
      r (s.inf g ⊓ b) - r (s.inf f ⊓ b) ≤ Finset.sum s (fun i => r (g i) - r (f i))) ∧
    (∀ {a c d η n t₀ : ℝ}, 0 < a → 0 < c → η ∈ Set.Ioo (0 : ℝ) 1 → 0 ≤ n →
      Real.exp t₀ * a + c ≤ Real.exp t₀ * (n * d) →
      ∃ b ∈ Set.Icc (0 : ℝ) d, ∃ z : ℝ, ∀ᶠ t in nhds t₀,
        z ∈ Set.Icc (cap a c t / 2) (cap a c t * 3 / 4) ∧
        Real.exp t * (n * b) ∈ Set.Icc (η * (Real.exp t * a + c)) (Real.exp t * a + c)) ∧
    (∀ {a c η n m b : ℝ} {cc : Set ℝ} {closed : Set (ℝ × ℝ)} {J : ((ℝ × ℝ) → ℝ) → ℝ},
      0 < a → 0 < c → 0 ≤ m → 0 ≤ η →
      (∀ (q : (ℝ × ℝ) → ℝ), Continuous q → (∀ x, 0 ≤ q x) →
        (∀ x ∈ closed, x.1 ∈ cc) →
        (∀ f g : (ℝ × ℝ) → ℝ, ContinuousOn f closed → ContinuousOn g closed →
          (∀ x ∈ closed, f x ≤ g x) → J f ≤ J g) →
        (∀ (r : ℝ) (f : (ℝ × ℝ) → ℝ), J (fun x => r * f x) = r * J f) →
        (∀ t ∈ cc, η * (Real.exp t * a + c) ≤ Real.exp t * (n * b)) →
        η * (m * J (fun x => min 1 (q x / cap a c x.1))) ≤
          n * (m * J (fun x => q x * (Real.exp x.1 * b) / (Real.exp x.1 * a * c)))))) := by
  intro h
  exact radBad h.2.2.2.1
