import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases

set_option maxHeartbeats 1500000 in

theorem Conjectures.SteinerFourFiveTwentyOne.BlockedSevenCycle : (by
    classical
    exact
      ∀ L : Finset (Finset (Fin 21)), (∀ Q ∈ L, Q.card = 4) →
      (∀ U : Finset (Fin 21), U.card = 3 → (L.filter (fun Q => U ⊆ Q)).card ≤ 2) →
      ∀ T W : Finset (Fin 21), T.card = 3 → W.card = 7 → Disjoint T W →
        (∀ x ∈ W, insert x T ∉ L) →
        (∀ x ∈ W, ∀ y ∈ W, x ≠ y → ∃ Q ∈ L, Q ⊆ T ∪ {x,y}) →
        ∃ e : Finset (Fin 21), e ⊆ T ∧ e.card = 2 ∧
        ∃ n : ℕ, (n = 0 ∨ n = 2) ∧
        ∃ v : Fin (2 * n + 3) → Fin 21, Function.Injective v ∧
          (∀ i, v i ∈ W ∧ v i ∉ e) ∧ (∀ i, e ∪ {v i, v (i + 1)} ∈ L)) := by
  classical
  intro L hL hcap T W hT hW hdis hban hcover
  have hsep : ∀ x ∈ W, x ∉ T := fun x hx ht => Finset.disjoint_left.mp hdis ht hx
  let D := T.powersetCard 2
  have hD : D.card = 3 := by
    simp only [D, Finset.card_powersetCard, hT]
    decide
  let N := fun (e : Finset (Fin 21)) (x : Fin 21) =>
    (W.erase x).filter (fun y => e ∪ {x,y} ∈ L)
  have bound : ∀ x ∈ W, ∀ e ∈ D, (N e x).card ≤ 2 := by
    intro x hx e he
    obtain ⟨het, he2⟩ := Finset.mem_powersetCard.mp he
    have hx' : x ∉ e := fun h => hsep x hx (het h)
    apply le_trans _ (hcap (insert x e) (by simp [hx', he2]))
    apply Finset.card_le_card_of_injOn (fun y => e ∪ {x,y})
    · intro y hy
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).2, ?_⟩
      intro z hz
      simp only [Finset.mem_insert] at hz
      rcases hz with rfl|hz
      · simp
      · exact Finset.mem_union.mpr (Or.inl hz)
    · intro y hy z hz hyz
      obtain ⟨hyx,hyw⟩ := Finset.mem_erase.mp (Finset.mem_filter.mp hy).1
      have hy' : y ∉ e := fun h => hsep y hyw (het h)
      change e ∪ {x,y} = e ∪ {x,z} at hyz
      have hym : y ∈ e ∪ ({x,z} : Finset (Fin 21)) := by rw [← hyz]; simp
      simpa [hy', hyx] using hym
  have cover : ∀ x ∈ W, W.erase x ⊆ D.biUnion (fun e => N e x) := by
    intro x hx y hy
    obtain ⟨hyx,hyw⟩ := Finset.mem_erase.mp hy
    obtain ⟨Q, hq, hsub⟩ := hcover x hx y hyw hyx.symm
    have h4 := hL Q hq
    have hqx : x ∈ Q := by
      by_contra h
      have hs : Q ⊆ insert y T := by
        intro z hz
        have hz' := hsub hz
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz' ⊢
        grind
      have heq := Finset.eq_of_subset_of_card_le hs (by
        simp [hsep y hyw, hT, h4])
      exact hban y hyw (heq ▸ hq)
    have hqy : y ∈ Q := by
      by_contra h
      have hs : Q ⊆ insert x T := by
        intro z hz
        have hz' := hsub hz
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz' ⊢
        grind
      have heq := Finset.eq_of_subset_of_card_le hs (by
        simp [hsep x hx, hT, h4])
      exact hban x hx (heq ▸ hq)
    have hp : ({x,y} : Finset (Fin 21)) ⊆ Q := by simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,hqx,hqy]
    apply Finset.mem_biUnion.mpr
    refine ⟨Q \ {x,y}, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.mem_filter.mpr ⟨hy, ?_⟩⟩
    · intro z hz
      obtain ⟨hzq,hzn⟩ := Finset.mem_sdiff.mp hz
      exact (Finset.mem_union.mp (hsub hzq)).resolve_right hzn
    · rw [Finset.card_sdiff_of_subset hp, h4]
      simp [hyx.symm]
    · rwa [Finset.sdiff_union_of_subset hp]
  obtain ⟨e,he⟩ := Finset.card_pos.mp (show 0 < D.card by omega)
  obtain ⟨het, he2⟩ := Finset.mem_powersetCard.mp he
  have regular : ∀ x ∈ W, (N e x).card = 2 := by
    intro x hx
    refine le_antisymm (bound x hx e he) ?_
    by_contra! h
    have hb : (W.erase x).card ≤ ∑ d ∈ D, (N d x).card :=
      (Finset.card_le_card (cover x hx)).trans Finset.card_biUnion_le
    have hs : (∑ d ∈ D, (N d x).card) < ∑ _d ∈ D, (2 : ℕ) :=
      Finset.sum_lt_sum (bound x hx) ⟨e, he, h⟩
    rw [Finset.card_erase_of_mem hx, hW] at hb
    rw [Finset.sum_const, hD, show (3 : ℕ) • (2 : ℕ) = 6 by decide] at hs
    omega
  refine ⟨e,het,he2,?_⟩
  have avoid : ∀ x ∈ W, x ∉ e := fun x hx h => hsep x hx (het h)
  let A := fun x y : Fin 21 => x ≠ y ∧ e ∪ {x,y} ∈ L
  have sym : ∀ {x y}, A x y → A y x := by
    intro x y h
    exact ⟨h.1.symm, by rw [Finset.pair_comm]; exact h.2⟩
  have mem : ∀ x y, y ∈ N e x ↔ y ∈ W ∧ A x y := by
    intro x y
    simp only [N,A,Finset.mem_filter,Finset.mem_erase]
    exact ⟨fun h => ⟨h.1.2, h.1.1.symm,h.2⟩, fun h => ⟨⟨h.2.1.symm,h.1⟩,h.2.2⟩⟩
  have pair : ∀ x ∈ W, ∃ y ∈ W, ∃ z ∈ W, y ≠ z ∧ A x y ∧ A x z ∧
      ∀ t ∈ W, A x t → t = y ∨ t = z := by
    intro x hx
    obtain ⟨y,z,hyz,h⟩ := Finset.card_eq_two.mp (regular x hx)
    obtain ⟨hy,hxy⟩ := (mem x y).mp (by simp [h])
    obtain ⟨hz,hxz⟩ := (mem x z).mp (by simp [h])
    refine ⟨y,hy,z,hz,hyz,hxy,hxz,?_⟩
    intro t ht ha
    simpa [h] using (mem x t).mpr ⟨ht,ha⟩
  have step : ∀ x ∈ W, ∀ y ∈ W, A x y →
      ∃ z ∈ W, x ≠ z ∧ A y z ∧ ∀ t ∈ W, A y t → t = x ∨ t = z := by
    intro x hx y hy hxy
    obtain ⟨u,hu,v,hv,huv,hyu,hyv,h⟩ := pair y hy
    rcases h x hx (sym hxy) with rfl|rfl
    · exact ⟨v,hv,huv,hyv,h⟩
    · exact ⟨u,hu,huv.symm,hyu,fun t ht ha => (h t ht ha).symm⟩
  by_contra hn
  have tri : ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W, A x y → A y z → A z x → False := by
    intro x hx y hy z hz hxy hyz hzx
    apply hn
    refine ⟨0, Or.inl rfl, [x,y,z].get, List.nodup_iff_injective_get.mp ?_, ?_, ?_⟩
    · simp [hxy.1,hyz.1,hzx.1.symm]
    · intro i
      fin_cases i
      · exact ⟨hx,avoid x hx⟩
      · exact ⟨hy,avoid y hy⟩
      · exact ⟨hz,avoid z hz⟩
    · intro i
      fin_cases i
      · exact hxy.2
      · exact hyz.2
      · exact hzx.2
  have closed : ∀ S : Finset (Fin 21), S ⊆ W → 4 ≤ S.card → S.card < 7 →
      (∀ x ∈ S, ∀ y ∈ W, A x y → y ∈ S) → False := by
    intro S hs h4 h7 hclosed
    let R := W \ S
    have hr : R.card = 7 - S.card := (Finset.card_sdiff_of_subset hs).trans (by rw [hW])
    have hrcl : ∀ x ∈ R, ∀ y ∈ W, A x y → y ∈ R := by
      intro x hx y hy hxy
      exact Finset.mem_sdiff.mpr ⟨hy,fun h => (Finset.mem_sdiff.mp hx).2
        (hclosed y h x (Finset.mem_sdiff.mp hx).1 (sym hxy))⟩
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < R.card by omega)
    have hxw := (Finset.mem_sdiff.mp hx).1
    obtain ⟨y,hy,z,hz,hyz,hxy,hxz,_⟩ := pair x hxw
    have hyr := hrcl x hx y hy hxy
    have hzr := hrcl x hx z hz hxz
    have hreq : ({x,y,z} : Finset (Fin 21)) = R :=
      Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,hx,hyr,hzr]) (by
        simp [hxy.1,hxz.1,hyz]
        omega)
    obtain ⟨w,hw,hxw',hyw,_⟩ := step x hxw y hy hxy
    have hwr := hrcl y hyr w hw hyw
    rw [← hreq] at hwr
    have hwz : w = z := by simpa [hxw'.symm,hyw.1.symm] using hwr
    subst w
    exact tri x hxw y hy z hz hxy hyw (sym hxz)
  have sat : ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W, y ≠ z → A x y → A x z →
      ∀ t ∈ W, A x t → t = y ∨ t = z := by
    intro x hx y hy z hz hyz hxy hxz t ht hxt
    obtain ⟨i,hi,j,hj,hij,_,_,h⟩ := pair x hx
    have h₁ := h y hy hxy
    have h₂ := h z hz hxz
    have h₃ := h t ht hxt
    grind only
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < W.card by omega)
  obtain ⟨b,hb,_,_,_,hab,_,_⟩ := pair a ha
  have nab := hab.1
  obtain ⟨c,hc,nac,hbc,sb⟩ := step a ha b hb hab
  have nbc := hbc.1
  obtain ⟨d,hd,nbd,hcd,sc⟩ := step b hb c hc hbc
  have ncd := hcd.1
  have nad : a ≠ d := by
    intro h
    exact tri a ha b hb c hc hab hbc (h.symm ▸ hcd : A c a)
  obtain ⟨f,hf,ncf,hdf,sd⟩ := step c hc d hd hcd
  have ndf := hdf.1
  have nbf : b ≠ f := by
    intro h
    have ht := sb d hd (show A b d by rw [h]; exact sym hdf)
    exact ht.elim nad.symm ncd.symm
  have naf : a ≠ f := by
    intro h
    have sa := sat a ha b hb d hd nbd hab (show A a d by rw [h]; exact sym hdf)
    subst f
    apply closed {a,b,c,d}
    · simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,ha,hb,hc,hd]
    · simp [nab,nac,nad,nbc,nbd,ncd]
    · simp [nab,nac,nad,nbc,nbd,ncd]
    · intro x hx t ht hxt
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl|rfl|rfl|rfl
      · rcases sa t ht hxt with rfl|rfl <;> simp
      · rcases sb t ht hxt with rfl|rfl <;> simp
      · rcases sc t ht hxt with rfl|rfl <;> simp
      · rcases sd t ht hxt with rfl|rfl <;> simp
  obtain ⟨r,hr,ndr,hfr,sf⟩ := step d hd f hf hdf
  have nfr := hfr.1
  have nbr : b ≠ r := by
    intro h
    have ht := sb f hf (show A b f by rw [h]; exact sym hfr)
    exact ht.elim naf.symm ncf.symm
  have ncr : c ≠ r := by
    intro h
    have ht := sc f hf (show A c f by rw [h]; exact sym hfr)
    exact ht.elim nbf.symm ndf.symm
  have nar : a ≠ r := by
    intro h
    have sa := sat a ha b hb f hf nbf hab (show A a f by rw [h]; exact sym hfr)
    subst r
    apply closed {a,b,c,d,f}
    · simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,ha,hb,hc,hd,hf]
    · simp [nab,nac,nad,naf,nbc,nbd,nbf,ncd,ncf,ndf]
    · simp [nab,nac,nad,naf,nbc,nbd,nbf,ncd,ncf,ndf]
    · intro x hx t ht hxt
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl|rfl|rfl|rfl|rfl
      · rcases sa t ht hxt with rfl|rfl <;> simp
      · rcases sb t ht hxt with rfl|rfl <;> simp
      · rcases sc t ht hxt with rfl|rfl <;> simp
      · rcases sd t ht hxt with rfl|rfl <;> simp
      · rcases sf t ht hxt with rfl|rfl <;> simp
  obtain ⟨g,hg,nfg,hrg,sr⟩ := step f hf r hr hfr
  have nrg := hrg.1
  have nbg : b ≠ g := by
    intro h
    have ht := sb r hr (show A b r by rw [h]; exact sym hrg)
    exact ht.elim nar.symm ncr.symm
  have ncg : c ≠ g := by
    intro h
    have ht := sc r hr (show A c r by rw [h]; exact sym hrg)
    exact ht.elim nbr.symm ndr.symm
  have ndg : d ≠ g := by
    intro h
    have ht := sd r hr (show A d r by rw [h]; exact sym hrg)
    exact ht.elim ncr.symm nfr.symm
  have nag : a ≠ g := by
    intro h
    have sa := sat a ha b hb r hr nbr hab (show A a r by rw [h]; exact sym hrg)
    subst g
    apply closed {a,b,c,d,f,r}
    · simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,ha,hb,hc,hd,hf,hr]
    · simp [nab,nac,nad,naf,nar,nbc,nbd,nbf,nbr,ncd,ncf,ncr,ndf,ndr,nfr]
    · simp [nab,nac,nad,naf,nar,nbc,nbd,nbf,nbr,ncd,ncf,ncr,ndf,ndr,nfr]
    · intro x hx t ht hxt
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
      · rcases sa t ht hxt with rfl|rfl <;> simp
      · rcases sb t ht hxt with rfl|rfl <;> simp
      · rcases sc t ht hxt with rfl|rfl <;> simp
      · rcases sd t ht hxt with rfl|rfl <;> simp
      · rcases sf t ht hxt with rfl|rfl <;> simp
      · rcases sr t ht hxt with rfl|rfl <;> simp
  obtain ⟨u,hu,nru,hgu,sg⟩ := step r hr g hg hrg
  have ngu := hgu.1
  have nbu : b ≠ u := by
    intro h
    have ht := sb g hg (show A b g by rw [h]; exact sym hgu)
    exact ht.elim nag.symm ncg.symm
  have ncu : c ≠ u := by
    intro h
    have ht := sc g hg (show A c g by rw [h]; exact sym hgu)
    exact ht.elim nbg.symm ndg.symm
  have ndu : d ≠ u := by
    intro h
    have ht := sd g hg (show A d g by rw [h]; exact sym hgu)
    exact ht.elim ncg.symm nfg.symm
  have nfu : f ≠ u := by
    intro h
    have ht := sf g hg (show A f g by rw [h]; exact sym hgu)
    exact ht.elim ndg.symm nrg.symm
  have heq : ({a,b,c,d,f,r,g} : Finset (Fin 21)) = W :=
    Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,ha,hb,hc,hd,hf,hr,hg]) (by simp [hW,nab,nac,nad,naf,nar,nag,nbc,nbd,nbf,nbr,nbg,ncd,ncf,ncr,ncg,ndf,ndr,ndg,nfr,nfg,nrg])
  rw [← heq] at hu
  have hua : u = a := by simpa [nbu.symm,ncu.symm,ndu.symm,nfu.symm,nru.symm,ngu.symm] using hu
  subst u
  apply hn
  refine ⟨2, Or.inr rfl, [a,b,c,d,f,r,g].get, List.nodup_iff_injective_get.mp ?_, ?_, ?_⟩
  · simp [nab,nac,nad,naf,nar,nag,nbc,nbd,nbf,nbr,nbg,ncd,ncf,ncr,ncg,ndf,ndr,ndg,nfr,nfg,nrg]
  · intro i
    fin_cases i
    · exact ⟨ha,avoid a ha⟩
    · exact ⟨hb,avoid b hb⟩
    · exact ⟨hc,avoid c hc⟩
    · exact ⟨hd,avoid d hd⟩
    · exact ⟨hf,avoid f hf⟩
    · exact ⟨hr,avoid r hr⟩
    · exact ⟨hg,avoid g hg⟩
  · intro i
    fin_cases i
    · exact hab.2
    · exact hbc.2
    · exact hcd.2
    · exact hdf.2
    · exact hfr.2
    · exact hrg.2
    · exact hgu.2
