import Mathlib.Order.Lattice
import Mathlib.Order.BoundedOrder.Basic

theorem Conjectures.Bsd.ClosureSaturation : (by
  classical
  exact
    ∀ {CutA : Type*} {CutB : Type*} [SemilatticeInf CutA] [OrderBot CutA]
        [PartialOrder CutB]
        {EtaA : Type*} {EtaB : Type*} [SemilatticeInf EtaA] [PartialOrder EtaB]
        (fullA : CutA) (fullB : CutB)
        (etaA : CutA → EtaA) (etaB : CutB → EtaB)
        (gmap : EtaA → EtaB) (gcomap : EtaB → EtaA)
        (fmap : CutA → CutB) (fcomap : CutB → CutA)
        (ker : CutA) (im : CutB)
        (hetaA_mono : ∀ {U V : CutA}, U ≤ V → etaA U ≤ etaA V)
        (hetaB_mono : ∀ {V W : CutB}, V ≤ W → etaB V ≤ etaB W)
        (hinf : ∀ U V : CutA, etaA (U ⊓ V) = etaA U ⊓ etaA V)
        (hcomap_full : fcomap fullB = fullA)
        (hfcomap_mono : ∀ {V W : CutB}, V ≤ W → fcomap V ≤ fcomap W)
        (hmap_mono : ∀ {U V : CutA}, U ≤ V → fmap U ≤ fmap V)
        (hmap_le_im : ∀ U : CutA, U ≤ fullA → fmap U ≤ im)
        (him_le_full : im ≤ fullB)
        (hmap_comap : ∀ V : CutB, V ≤ im → fmap (fcomap V) = V)
        (hmap_le_comap : ∀ U : CutA, ∀ V : CutB, U ≤ fullA → V ≤ fullB →
          (fmap U ≤ V ↔ U ≤ fcomap V))
        (hcut_map : ∀ U : CutA, etaB (fmap U) = gmap (etaA U))
        (hcut_comap : ∀ V : CutB, etaA (fcomap V) = gcomap (etaB V))
        (hg_adj : ∀ (X : EtaA) (Y : EtaB), gmap X ≤ Y ↔ X ≤ gcomap Y)
        (hcomap_mono : ∀ {X Y : EtaB}, X ≤ Y → gcomap X ≤ gcomap Y)
        (hcomap_map : ∀ U : CutA, ker ≤ U → U ≤ fullA → gcomap (gmap (etaA U)) = etaA U),
      let SatA : CutA → Prop := fun U =>
          U ≤ fullA ∧ ∀ V : CutA, V ≤ fullA → (V ≤ U ↔ etaA V ≤ etaA U)
        let SatB : CutB → Prop := fun V =>
          V ≤ fullB ∧ ∀ W : CutB, W ≤ fullB → (W ≤ V ↔ etaB W ≤ etaB V)
        (∀ U : CutA, U ≤ fullA →
          (∀ V : CutA, V ≤ fullA → etaA V ≤ etaA U → V ≤ U) → SatA U) ∧
        (∀ U : CutA, SatA U → ∀ V : CutA, V ≤ fullA → (V ≤ U ↔ etaA V ≤ etaA U)) ∧
        (∀ U V : CutA, SatA U → SatA V → (etaA U = etaA V ↔ U = V)) ∧
        (∀ U V : CutA, SatA U → SatA V → SatA (U ⊓ V)) ∧
        (∀ V : CutB, SatB V → SatA (fcomap V)) ∧
        (∀ U : CutA, SatA U → SatB im → ker ≤ U → SatB (fmap U)) ∧
        (∀ U : CutA, SatA U → im = fullB → ker ≤ U → SatB (fmap U)) ∧
        (∀ U : CutA, SatA U → ker = (⊥ : CutA) → SatB im → SatB (fmap U)) ∧
        SatB fullB) := by
  intro A B _ _ _ X Y _ _ a b e d g k f h K I em dm eh hb hm fm fi ib fh adj df eh' ad km kg sa sb
  have top : sb b := ⟨le_rfl,fun W hw => ⟨fun _ => dm hw,fun _ => hw⟩⟩
  have push (U : A) (s : sa U) (si : sb I) (ku : K ≤ U) : sb (f U) := by
    refine ⟨le_trans (fi U s.1) ib,fun W hw => ⟨fun p => dm p,?_⟩⟩
    intro p
    have wi := (si.2 W hw).mpr (le_trans p (dm (fi U s.1)))
    have ha : h W ≤ a := (hm hw).trans hb.le
    have q : e (h W) ≤ e U := by
      rw [eh',← kg U ku s.1]
      apply km
      rwa [← df]
    exact (fh W wi).symm.le.trans (fm ((s.2 _ ha).mpr q))
  refine ⟨fun U u t => ⟨u,fun V v => ⟨fun p => em p,t V v⟩⟩,
    fun U s => s.2,?_,?_,?_,push,fun U s eq => push U s (eq.symm ▸ top),
    fun U s eq si => push U s si (eq.symm ▸ bot_le),top⟩
  · intro U V u v
    exact ⟨fun p => le_antisymm ((v.2 _ u.1).mpr p.le) ((u.2 _ v.1).mpr p.ge),congrArg e⟩
  · intro U V u v
    refine ⟨le_trans inf_le_left u.1,fun W w => ⟨fun p => em p,?_⟩⟩
    rw [eh,le_inf_iff,le_inf_iff,← u.2 W w,← v.2 W w]
    exact id
  · intro V v
    refine ⟨(hm v.1).trans hb.le,fun U u => ⟨fun p => em p,?_⟩⟩
    rw [eh',← ad,← df,← v.2 _ (le_trans (fi U u) ib),adj U V u v.1]
    exact id
