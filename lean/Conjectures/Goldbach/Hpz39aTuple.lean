import Mathlib


theorem Conjectures.Goldbach.Hpz39aTuple : (by
  classical
  exact
    ∀ (P Q T : Finset ℤ) (k : ℕ),
      let D := (P ×ˢ P).image (fun z => z.2-z.1)
      let A := fun f : Fin k → ℤ => P.filter (fun p => ∀ i, p+f i ∈ P)
      let B := fun f : Fin k → ℤ => Q.filter (fun q => ∀ i, q-f i ∈ Q)
      (∑ t ∈ T, ((P ×ˢ Q).filter (fun z => z.1+z.2=t)).card^(k+1)) =
        ∑ f ∈ Fintype.piFinset (fun _ : Fin k => D),
          ((A f ×ˢ B f).filter (fun z => z.1+z.2 ∈ T)).card) := by
  classical
  intro P Q T k D A B
  let C (t : ℤ) := (P ×ˢ Q).filter (fun z => z.1 + z.2 = t)
  let G (f : Fin k → ℤ) := (A f ×ˢ B f).filter (fun z => z.1 + z.2 ∈ T)
  let L := T.sigma (fun t => (C t) ×ˢ Fintype.piFinset (fun _ : Fin k => C t))
  let R := (Fintype.piFinset (fun _ : Fin k => D)).sigma G
  let enc (z : Σ _ : ℤ, (ℤ × ℤ) × (Fin k → ℤ × ℤ)) :
      Σ _ : Fin k → ℤ, ℤ × ℤ :=
    ⟨fun i => (z.2.2 i).1 - z.2.1.1, z.2.1⟩
  let dec (z : Σ _ : Fin k → ℤ, ℤ × ℤ) :
      Σ _ : ℤ, (ℤ × ℤ) × (Fin k → ℤ × ℤ) :=
    ⟨z.2.1 + z.2.2, z.2, fun i => (z.2.1 + z.1 i, z.2.2 - z.1 i)⟩
  have hen (z : Σ _ : ℤ, (ℤ × ℤ) × (Fin k → ℤ × ℤ)) (hz : z ∈ L) :
      enc z ∈ R := by
    obtain ⟨t,⟨p,q⟩,g⟩ := z
    obtain ⟨ht,hp⟩ := Finset.mem_sigma.mp hz
    obtain ⟨hpq,hg⟩ := Finset.mem_product.mp hp
    obtain ⟨hPQ,hs⟩ := Finset.mem_filter.mp hpq
    obtain ⟨hpP,hqQ⟩ := Finset.mem_product.mp hPQ
    let f (i : Fin k) := (g i).1 - p
    have hgt (i : Fin k) : g i ∈ C t := Fintype.mem_piFinset.mp hg i
    have hgs (i : Fin k) : (g i).1 + (g i).2 = t := (Finset.mem_filter.mp (hgt i)).2
    have hgp (i : Fin k) : (g i).1 ∈ P := (Finset.mem_product.mp (Finset.mem_filter.mp (hgt i)).1).1
    have hgq (i : Fin k) : (g i).2 ∈ Q := (Finset.mem_product.mp (Finset.mem_filter.mp (hgt i)).1).2
    have hq (i : Fin k) : q - f i = (g i).2 := by
      dsimp [f]
      change p + q = t at hs
      have := hgs i
      omega
    change (⟨f,(p,q)⟩ : Σ _ : Fin k → ℤ, ℤ × ℤ) ∈ R
    refine Finset.mem_sigma.mpr ⟨Fintype.mem_piFinset.mpr ?_, Finset.mem_filter.mpr ⟨?_,?_⟩⟩
    · intro i
      exact Finset.mem_image.mpr ⟨(p,(g i).1), Finset.mem_product.mpr ⟨hpP,hgp i⟩,rfl⟩
    · refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hpP,?_⟩,
        Finset.mem_filter.mpr ⟨hqQ,?_⟩⟩
      · intro i
        change p + ((g i).1-p) ∈ P
        simpa using hgp i
      · intro i
        change q - f i ∈ Q
        rw [hq i]
        exact hgq i
    · change p + q ∈ T
      exact hs.symm ▸ ht
  have hde (z : Σ _ : Fin k → ℤ, ℤ × ℤ) (hz : z ∈ R) : dec z ∈ L := by
    obtain ⟨f,p,q⟩ := z
    obtain ⟨_,hpq⟩ := Finset.mem_sigma.mp hz
    obtain ⟨hAB,ht⟩ := Finset.mem_filter.mp hpq
    obtain ⟨hA,hB⟩ := Finset.mem_product.mp hAB
    obtain ⟨hp,hpf⟩ := Finset.mem_filter.mp hA
    obtain ⟨hq,hqf⟩ := Finset.mem_filter.mp hB
    change (⟨p+q,(p,q),fun i => (p+f i,q-f i)⟩ :
      Σ _ : ℤ, (ℤ × ℤ) × (Fin k → ℤ × ℤ)) ∈ L
    refine Finset.mem_sigma.mpr ⟨ht, Finset.mem_product.mpr ⟨?_,?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp,hq⟩,rfl⟩
    · apply Fintype.mem_piFinset.mpr
      intro i
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hpf i,hqf i⟩, by dsimp; omega⟩
  have hLeft (z : Σ _ : ℤ, (ℤ × ℤ) × (Fin k → ℤ × ℤ)) (hz : z ∈ L) :
      dec (enc z) = z := by
    obtain ⟨t,⟨p,q⟩,g⟩ := z
    obtain ⟨_,hp⟩ := Finset.mem_sigma.mp hz
    obtain ⟨hpq,hg⟩ := Finset.mem_product.mp hp
    have hs : p+q = t := (Finset.mem_filter.mp hpq).2
    have hg' (i : Fin k) : (g i).1 + (g i).2 = t :=
      (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hg i)).2
    have hf : (fun i : Fin k => (p + ((g i).1-p), q - ((g i).1-p))) = g := by
      funext i
      have he := hg' i
      exact Prod.ext (by dsimp; omega) (by dsimp; omega)
    change (⟨p+q,(p,q),fun i => (p + ((g i).1-p), q - ((g i).1-p))⟩ :
      Σ _ : ℤ, (ℤ × ℤ) × (Fin k → ℤ × ℤ)) = ⟨t,(p,q),g⟩
    rw [hs,hf]
  have hRight (z : Σ _ : Fin k → ℤ, ℤ × ℤ) : enc (dec z) = z := by
    obtain ⟨f,p,q⟩ := z
    have hf : (fun i => (p+f i)-p) = f := by
      funext i
      omega
    change (⟨fun i => (p+f i)-p,(p,q)⟩ : Σ _ : Fin k → ℤ, ℤ × ℤ) = ⟨f,(p,q)⟩
    rw [hf]
  have hI : Set.InjOn enc (L : Set (Σ _ : ℤ, (ℤ × ℤ) × (Fin k → ℤ × ℤ))) := by
    intro a ha b hb he
    exact (hLeft a ha).symm.trans ((congrArg dec he).trans (hLeft b hb))
  have heq : L.image enc = R := by
    ext z
    exact ⟨fun h => by
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      exact hen a ha,
      fun h => Finset.mem_image.mpr ⟨dec z,hde z h,hRight z⟩⟩
  have hLc : L.card = ∑ t ∈ T, (C t).card^(k+1) := by
    unfold L
    rw [Finset.card_sigma]
    simp [Finset.card_product, Fintype.card_piFinset_const, pow_succ']
  have hRc : R.card = ∑ f ∈ Fintype.piFinset (fun _ : Fin k => D), (G f).card :=
    Finset.card_sigma _ _
  change (∑ t ∈ T, (C t).card^(k+1)) = ∑ f ∈ Fintype.piFinset (fun _ : Fin k => D), (G f).card
  rw [← hLc, ← hRc, ← heq, Finset.card_image_of_injOn hI]

