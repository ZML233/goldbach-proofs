import Conjectures.Kourovka.LaurentElementaryGeneration.FareyFans

noncomputable section
namespace LaurentSteps.Farey

def Band (n : ℕ) : Set F :=
  {x | ∃ a b : ℤ, 0 ≤ a ∧ a.natAbs ≤ n ∧ IsCoprime a b ∧ x = term a b}

def Slice (n : ℕ) (T : Finset ℤ) : Set F :=
  Band n ∪ {x | ∃ b ∈ T, x = term (↑(n+1:ℕ)) b}

def Primitive (n : ℕ) (T : Finset ℤ) : Prop :=
  ∀ b ∈ T, IsCoprime (↑(n+1:ℕ)) b

variable {S : Set F} {A : R₂} {n : ℕ} {T : Finset ℤ}

theorem bounded_support (family : ℕ → Set F) (mono : Monotone family)
    (cover : ∀ x ∈ S, ∃ n, Rod (family n) x) (g : Gen S A) :
    ∃ n, Gen (family n) A := by
  induction g with
  | fixed M hu => exact ⟨0, Gen.fixed _ hu⟩
  | pos h =>
    obtain ⟨n,h₁,_⟩ := cover _ h
    exact ⟨n,h₁⟩
  | neg h =>
    obtain ⟨n,_,h₂⟩ := cover _ h
    exact ⟨n,h₂⟩
  | mul _ _ ih jh =>
    obtain ⟨m,h⟩ := ih
    obtain ⟨n,k⟩ := jh
    exact ⟨max m n,(gen_mono (mono (le_max_left _ _)) h).mul
      (gen_mono (mono (le_max_right _ _)) k)⟩

theorem band_mono : Monotone Band := by
  intro m n h x hx
  obtain ⟨a,b,ha,hb,g,rfl⟩ := hx
  exact ⟨a,b,ha,hb.trans h,g,rfl⟩

theorem band_of_abs (a b : ℤ) (h : a.natAbs ≤ n) (g : IsCoprime a b) :
    Either (Band n) (term a b) := by
  by_cases ha : 0 ≤ a
  · exact Or.inl ⟨a,b,ha,h,g,rfl⟩
  exact Or.inr ⟨-a,-b,by omega,by omega,g.neg_left.neg_right,(term_neg a b).symm⟩

theorem band_bound (g : Gen lines A) : ∃ n : ℕ, Gen (Band n) A := by
  apply bounded_support Band band_mono _ g
  rintro x ⟨a,b,h,rfl⟩
  rw [← term_lin]
  exact ⟨a.natAbs,(band_of_abs a b le_rfl h).rod⟩

theorem slice_mono {T' : Finset ℤ} (h : T ⊆ T') : Slice n T ⊆ Slice n T' := by
  intro x hx
  rcases hx with hx | ⟨b,hb,e⟩
  · exact Or.inl hx
  exact Or.inr ⟨b,h hb,e⟩

theorem empty_primitive (n : ℕ) : Primitive n ∅ := by
  intro b hb
  simp at hb

theorem one_slice {x : F} (h : x ∈ Band (n+1)) :
    ∃ T : Finset ℤ, Primitive n T ∧ x ∈ Slice n T := by
  obtain ⟨a,b,ha,hb,hprim,rfl⟩ := h
  by_cases he : a.natAbs ≤ n
  · exact ⟨∅, empty_primitive _, Or.inl ⟨a,b,ha,he,hprim,rfl⟩⟩
  have ea : a = ↑(n+1:ℕ) := by omega
  subst a
  exact ⟨{b},fun w hw => (Finset.mem_singleton.mp hw).symm ▸ hprim,
    Or.inr ⟨b,Finset.mem_singleton_self _,rfl⟩⟩

theorem finite_slice (g : Gen (Band (n+1)) A) :
    ∃ T : Finset ℤ, Primitive n T ∧ Gen (Slice n T) A := by
  induction g with
  | fixed M hu => exact ⟨∅,empty_primitive _,Gen.fixed _ hu⟩
  | pos h =>
    obtain ⟨T,ht,hx⟩ := one_slice h
    exact ⟨T,ht,Gen.pos hx⟩
  | neg h =>
    obtain ⟨T,ht,hx⟩ := one_slice h
    exact ⟨T,ht,Gen.neg hx⟩
  | mul _ _ ih jh =>
    obtain ⟨U,hu,h⟩ := ih
    obtain ⟨V,hv,k⟩ := jh
    refine ⟨U ∪ V, ?_,
      (gen_mono (slice_mono (show U ⊆ U ∪ V from Finset.subset_union_left)) h).mul
        (gen_mono (slice_mono (show V ⊆ U ∪ V from Finset.subset_union_right)) k)⟩
    intro b hb
    exact (Finset.mem_union.mp hb).elim (hu _) (hv _)

theorem minor_ne {a b r w : ℤ} (hab : IsCoprime a b) (ha : 1 < a)
    (hr : r.natAbs < a.natAbs) (hw : IsCoprime r w) : a*w-b*r ≠ 0 := by
  intro e
  obtain ⟨u,v,h⟩ := hab
  have hdiv : a ∣ r := by
    refine ⟨u*r+v*w,?_⟩
    linear_combination -r*h - v*e
  have hr₀ := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv hr
  subst r
  have ha₀ : a ≠ 0 := by omega
  have hw₀ : w = 0 := by simpa [ha₀] using e
  subst w
  obtain ⟨_,_,he⟩ := hw
  simp at he

theorem drop_slice (hm : Regular A) (hn : 0 < n) (ht : Primitive n T)
    (g : Gen (Slice n T) A) : Gen (Band n) A := by
  induction T using Finset.induction_on with
  | empty =>
    apply gen_mono _ g
    simp [Slice]
  | @insert b T hb ih =>
    let a : ℤ := ↑(n+1:ℕ)
    have ha : 1 < a := by dsimp [a]; omega
    have hab : IsCoprime a b := ht b (Finset.mem_insert_self _ _)
    apply ih (fun w hw => ht w (Finset.mem_insert_of_mem hw))
    refine remove_primitive hm ha hab ?_ ?_ ?_ ?_
    · intro r w hr hw
      have hr' : r.natAbs ≤ n := by dsimp [a] at hr; omega
      exact (band_of_abs _ _ hr' hw).imp Or.inl Or.inl
    · intro v hv
      rcases hv with ⟨r,w,_,hr,hw,e⟩ | ⟨w,hw,e⟩
      · exact ⟨r,w,e,minor_ne hab ha (by dsimp [a];omega) hw⟩
      · have hne : w ≠ b := by rintro rfl; exact hb hw
        refine ⟨a,w,e,?_⟩
        rw [mul_comm b,← mul_sub]
        exact mul_ne_zero (by omega) (sub_ne_zero.mpr hne)
    · exact Or.inl ⟨0,1,by omega,by simp,⟨0,1,by simp⟩,by simp [term]⟩
    · apply gen_mono _ g
      intro v hv
      rcases hv with hv | ⟨w,hw,e⟩
      · exact Or.inr (Or.inl hv)
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact Or.inl e
      exact Or.inr (Or.inr ⟨w,hw,e⟩)

theorem lower_bands (hm : Regular A) (n : ℕ) (g : Gen (Band n) A) :
    Gen (Band 1) A := by
  induction n with
  | zero => exact gen_mono (band_mono (by decide : 0 ≤ 1)) g
  | succ n ih =>
    by_cases hn : n = 0
    · simpa [hn] using g
    obtain ⟨T,ht,hg⟩ := finite_slice g
    exact ih (drop_slice hm (by omega) ht hg)

end LaurentSteps.Farey
