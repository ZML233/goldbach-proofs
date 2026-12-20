import Mathlib
import ResearchSupport.Defs

private def profileDomain (L R : Finset ℕ) :=
  {x : ℕ // x ∈ L ∩ R} ⊕ ({x : ℕ // x ∈ L \ R} ⊕ {x : ℕ // x ∈ R \ L})

private noncomputable def profileVal (L R : Finset ℕ) : profileDomain L R → ℕ :=
  Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)

private theorem profileVal_inj (L R : Finset ℕ) : Function.Injective (profileVal L R) := by
  rintro (x | x | x) (y | y | y) heq <;>
    change x.val = y.val at heq
  all_goals try (congr 1; exact Subtype.ext heq)
  all_goals try (congr 2; exact Subtype.ext heq)
  all_goals
    have hx := x.property
    have hy := y.property
    simp only [Finset.mem_inter, Finset.mem_sdiff] at hx hy
    exfalso
    rw [heq] at hx
    tauto

private theorem profileVal_left (L R : Finset ℕ) (z : profileDomain L R) :
    profileVal L R z ∈ L ↔ match z with | .inl _ => True | .inr (.inl _) => True | .inr (.inr _) => False := by
  rcases z with z | z | z
  · simp [profileVal,(Finset.mem_inter.mp z.property).1]
  · simp [profileVal,(Finset.mem_sdiff.mp z.property).1]
  · simp [profileVal,(Finset.mem_sdiff.mp z.property).2]

private theorem profileVal_right (L R : Finset ℕ) (z : profileDomain L R) :
    profileVal L R z ∈ R ↔ match z with | .inl _ => True | .inr (.inl _) => False | .inr (.inr _) => True := by
  rcases z with z | z | z
  · simp [profileVal,(Finset.mem_inter.mp z.property).2]
  · simp [profileVal,(Finset.mem_sdiff.mp z.property).2]
  · simp [profileVal,(Finset.mem_sdiff.mp z.property).1]

private theorem profileVal_exists (L R : Finset ℕ) {x : ℕ} (hx : x ∈ L ∪ R) :
    ∃ z : profileDomain L R, profileVal L R z = x := by
  by_cases hL : x ∈ L
  · by_cases hR : x ∈ R
    · exact ⟨.inl ⟨x, Finset.mem_inter.mpr ⟨hL,hR⟩⟩, rfl⟩
    · exact ⟨.inr (.inl ⟨x, Finset.mem_sdiff.mpr ⟨hL,hR⟩⟩), rfl⟩
  · have hR : x ∈ R := (Finset.mem_union.mp hx).resolve_left hL
    exact ⟨.inr (.inr ⟨x, Finset.mem_sdiff.mpr ⟨hR,hL⟩⟩), rfl⟩

private theorem profile_perm (L R U V : Finset ℕ)
    (hL : L.card = U.card) (hR : R.card = V.card) (hI : (L ∩ R).card = (U ∩ V).card) :
    ∃ e : Equiv.Perm ℕ, L.map e.toEmbedding = U ∧ R.map e.toEmbedding = V := by
  classical
  have h1 : (L \ R).card = (U \ V).card := by
    rw [← Finset.card_sdiff_add_card_inter L R, ← Finset.card_sdiff_add_card_inter U V] at hL
    omega
  have h2 : (R \ L).card = (V \ U).card := by
    rw [← Finset.card_sdiff_add_card_inter R L, ← Finset.card_sdiff_add_card_inter V U] at hR
    rw [Finset.inter_comm R L, Finset.inter_comm V U] at hR
    omega
  let e0 : {x : ℕ // x ∈ L ∩ R} ≃ {x : ℕ // x ∈ U ∩ V} := Fintype.equivOfCardEq (by simpa using hI)
  let e1 : {x : ℕ // x ∈ L \ R} ≃ {x : ℕ // x ∈ U \ V} := Fintype.equivOfCardEq (by simpa using h1)
  let e2 : {x : ℕ // x ∈ R \ L} ≃ {x : ℕ // x ∈ V \ U} := Fintype.equivOfCardEq (by simpa using h2)
  let f : profileDomain L R ≃ profileDomain U V := e0.sumCongr (e1.sumCongr e2)
  haveI : Finite (profileDomain L R) := by unfold profileDomain; infer_instance
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair (profileVal L R)
      (profileVal U V ∘ f) (profileVal_inj L R) ((profileVal_inj U V).comp f.injective)
  have hfl (z : profileDomain L R) : profileVal L R z ∈ L ↔ profileVal U V (f z) ∈ U := by
    rw [profileVal_left,profileVal_left]
    rcases z with z | z | z <;> rfl
  have hfr (z : profileDomain L R) : profileVal L R z ∈ R ↔ profileVal U V (f z) ∈ V := by
    rw [profileVal_right,profileVal_right]
    rcases z with z | z | z <;> rfl
  refine ⟨e,?_,?_⟩
  · ext x
    rw [Finset.mem_map]
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨z,rfl⟩ := profileVal_exists L R (Finset.mem_union_left _ hy)
      change e (profileVal L R z) ∈ U
      rw [he z]
      exact (hfl z).mp hy
    · intro hx
      obtain ⟨z,rfl⟩ := profileVal_exists U V (Finset.mem_union_left _ hx)
      refine ⟨profileVal L R (f.symm z), (hfl _).mpr (by simpa using hx), ?_⟩
      change e (profileVal L R (f.symm z)) = profileVal U V z
      rw [he (f.symm z)]
      simp
  · ext x
    rw [Finset.mem_map]
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨z,rfl⟩ := profileVal_exists L R (Finset.mem_union_right _ hy)
      change e (profileVal L R z) ∈ V
      rw [he z]
      exact (hfr z).mp hy
    · intro hx
      obtain ⟨z,rfl⟩ := profileVal_exists U V (Finset.mem_union_right _ hx)
      refine ⟨profileVal L R (f.symm z), (hfr _).mpr (by simpa using hx), ?_⟩
      change e (profileVal L R (f.symm z)) = profileVal U V z
      rw [he (f.symm z)]
      simp

theorem Conjectures.Goldbach.Hpz47vProfile : by
  classical
  exact
    ∀ (L R U V : Finset ℕ) (a d k : ℕ),
      L.card = U.card → R.card = V.card → (L ∩ R).card = (U ∩ V).card →
      let T := fun (S W : Finset ℕ) => (((S.powersetCard a) ×ˢ (W.powersetCard d)).filter
        (fun z => (z.1 ∩ z.2).card = k)).card
      T L R = T U V := by
  classical
  intro L R U V a d k hl hr hi
  obtain ⟨e,heL,heR⟩ := profile_perm L R U V hl hr hi
  subst U
  subst V
  dsimp only
  apply Finset.card_bij (fun z _ => (z.1.map e.toEmbedding, z.2.map e.toEmbedding))
  · intro z hz
    obtain ⟨hzprod,hzc⟩ := Finset.mem_filter.mp hz
    obtain ⟨hz1,hz2⟩ := Finset.mem_product.mp hzprod
    obtain ⟨h1,h1c⟩ := Finset.mem_powersetCard.mp hz1
    obtain ⟨h2,h2c⟩ := Finset.mem_powersetCard.mp hz2
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_,?_⟩,?_⟩
    · exact Finset.mem_powersetCard.mpr ⟨Finset.map_subset_map.mpr h1, by simpa using h1c⟩
    · exact Finset.mem_powersetCard.mpr ⟨Finset.map_subset_map.mpr h2, by simpa using h2c⟩
    · rw [← Finset.map_inter,Finset.card_map,hzc]
  · intro z hz z' hz' hh
    apply Prod.ext
    · exact Finset.map_injective e.toEmbedding (congrArg Prod.fst hh)
    · exact Finset.map_injective e.toEmbedding (congrArg Prod.snd hh)
  · intro z hz
    obtain ⟨hzprod,hzc⟩ := Finset.mem_filter.mp hz
    obtain ⟨hz1,hz2⟩ := Finset.mem_product.mp hzprod
    obtain ⟨h1,h1c⟩ := Finset.mem_powersetCard.mp hz1
    obtain ⟨h2,h2c⟩ := Finset.mem_powersetCard.mp hz2
    have hback (S : Finset ℕ) : (S.map e.toEmbedding).map e.symm.toEmbedding = S := by
      simp [Finset.map_map]
    have hfwd (S : Finset ℕ) : (S.map e.symm.toEmbedding).map e.toEmbedding = S := by
      simp [Finset.map_map]
    refine ⟨(z.1.map e.symm.toEmbedding,z.2.map e.symm.toEmbedding), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_,?_⟩,?_⟩,?_⟩
    · exact Finset.mem_powersetCard.mpr ⟨by simpa only [hback] using
        (Finset.map_subset_map.mpr h1 : z.1.map e.symm.toEmbedding ⊆ (L.map e.toEmbedding).map e.symm.toEmbedding),
          by simpa using h1c⟩
    · exact Finset.mem_powersetCard.mpr ⟨by simpa only [hback] using
        (Finset.map_subset_map.mpr h2 : z.2.map e.symm.toEmbedding ⊆ (R.map e.toEmbedding).map e.symm.toEmbedding),
          by simpa using h2c⟩
    · rw [← Finset.map_inter,Finset.card_map,hzc]
    · simp [hfwd]
