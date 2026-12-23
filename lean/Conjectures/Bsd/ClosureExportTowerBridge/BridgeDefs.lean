import Mathlib
import Conjectures.Bsd.ClosureSeedEc01b
import Conjectures.Goldbach.BsdClosureExportTowerV2
import Conjectures.Bsd.ClosureExportTowerBridge.GeoA
import Conjectures.Bsd.ClosureExportTowerBridge.GeoB

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.Tower

open Filter

 

private lemma linear_limit {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    (F : Filter ι) [F.NeBot] (p : ι → V →ₗ[K] V) :
    ∃ L : V →ₗ[K] V, ∀ a b, (∀ᶠ i in F, p i a = b) → L a = b := by
  let c : V →ₗ[K] F.Germ V :=
    { toFun := fun x => ↑(fun _ : ι => x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hc : Function.Injective c := by
    intro a b e
    exact (Germ.coe_eq.mp e).exists.choose_spec
  obtain ⟨g,hg⟩ := c.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot_of_injective hc)
  let q : (ι → V) →ₗ[K] F.Germ V :=
    { toFun := fun x => ↑x
      map_add' := Germ.coe_add
      map_smul' := Germ.coe_smul }
  refine ⟨g.comp (q.comp (LinearMap.pi p)), fun a b e => ?_⟩
  have he : q (LinearMap.pi p a) = c b := Germ.coe_eq.mpr e
  rw [LinearMap.comp_apply, LinearMap.comp_apply, he,
    ← LinearMap.comp_apply, hg, LinearMap.id_apply]

public def fixColor (f : ℕ → ℕ) (i : ℕ) : ℕ :=
  if color (f i) = color i then f i else i

noncomputable def ren (T : Tower) (f : ℕ → ℕ) : T.A →ₗ[KB] T.A :=
  (linear_limit atTop (fun I =>
    (T.pull (.selectOn I (fixColor f))).toLinearMap)).choose

end Conjectures.Bsd.SeedEcTower.Tower

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.Tower

open CategoryTheory AG AG.Space

variable (T : Tower)

 

abbrev X := T.E.powX KB color

 

abbrev levelLine (D : ℕ) (W : HMat ℕ) : Line T.X :=
  T.E.width kbI color (D ^ 2 • W)

def Strict (L : Line T.X) : Prop := ∃ W, T.E.StrictWidth kbI color L W

 

class CoreBridge where
  ofSection : ℕ → Line T.X → T.X.Fn →ₗ[KB] T.A

  ofSection_mem {D L W} : 0 < D → T.E.StrictWidth kbI color L (D ^ 2 • W) →
    ∀ s, ofSection D L s ∈ T.H W
  ofSection_inj {D L} : 0 < D → T.Strict L → Set.InjOn (ofSection D L) L.sects
  ofSection_one {D} : 0 < D → ofSection D 0 1 = 1
  ofSection_mul {D L M s t} :
    0 < D → T.Strict L → T.Strict M → s ∈ L.sects → t ∈ M.sects →
    ofSection D (L + M) (s * t) = ofSection D L s * ofSection D M t
  ofSection_bpf {D L M s t} :
    0 < D → T.Strict L → T.Strict M → s ∈ L.sects → t ∈ M.sects →
    (T.Bpf (ofSection D L s) (ofSection D M t) ↔ AG.Bpf s t)
  ofSection_canon {D L M s} :
    0 < D → T.Strict L → T.Strict M → L.pic = M.pic → s ∈ L.sects →
    ofSection D M ((M-L).canon 0 * s) = ofSection D L s
  ofSection_transition {D n L s} :
    0 < D → 0 < n → T.Strict L → s ∈ L.sects →
    ofSection (D * n) (L.pull (n • 𝟙 T.X)) (Hom.comap (n • 𝟙 T.X) s) = ofSection D L s
  pull_ofSection {D D' L P} {B : QMat ℕ ℕ} {s} :
    0 < D → 0 < D' → T.Strict L → B.Integral True color color →
    D' • P = D • B → s ∈ L.sects →
    T.pull P (ofSection D L s) =
      ofSection D' (L.pull (T.E.lin kbI color color B))
        ((T.E.lin kbI color color B).comap s)

  levelLine_strictWidth {D W} :
    (D ^ 2 • W).Standard True color →
    T.E.StrictWidth kbI color (T.levelLine D W) (D ^ 2 • W)
  levelLine_zero (D) : T.levelLine D 0 = 0
  levelLine_add {D W V} :
    (D ^ 2 • W).Standard True color → (D ^ 2 • V).Standard True color →
    T.levelLine D (W + V) = T.levelLine D W + T.levelLine D V

  levelSection : ℕ → HMat ℕ → T.A →ₗ[KB] T.X.Fn
  levelSection_mem (D W a) : levelSection D W a ∈ (T.levelLine D W).sects

  ofSection_level_mem {D W} :
    0 < D → (D ^ 2 • W).Standard True color →
    ∀ s, ofSection D (T.levelLine D W) s ∈ T.level D W
  levelSection_ofSection {D W s} :
    0 < D → (D ^ 2 • W).Standard True color → s ∈ (T.levelLine D W).sects →
    levelSection D W (ofSection D (T.levelLine D W) s) = s
  ofSection_levelSection {D W a} :
    a ∈ T.level D W → ofSection D (T.levelLine D W) (levelSection D W a) = a

export CoreBridge (ofSection ofSection_mem ofSection_inj ofSection_one ofSection_mul
  ofSection_bpf ofSection_canon ofSection_transition pull_ofSection
  levelLine_strictWidth levelLine_zero levelLine_add levelSection levelSection_mem)

abbrev ofLevel [T.CoreBridge] (D : ℕ) (W : HMat ℕ) : T.X.Fn →ₗ[KB] T.A :=
  T.ofSection D (T.levelLine D W)

class Bridge extends T.CoreBridge where
  levelSection_transition {D n W s} : 0 < n → s ∈ T.level D W →
    levelSection (D * n) W s =
      T.E.widthPullN kbI color (D ^ 2 • W) n (levelSection D W s)
  pull_level {D D' P W} {B : QMat ℕ ℕ} {s} :
    0 < D' → (D ^ 2 • W).Doubled True color → B.Integral True color color →
    D' • P = D • B → s ∈ T.level D W →
    T.pull P s ∈ T.level D' (W.pull P)
  levelSection_pull {D D' P W} {B : QMat ℕ ℕ} {s} :
    0 < D' → (D ^ 2 • W).Doubled True color → B.Integral True color color →
    D' • P = D • B → s ∈ T.level D W →
    levelSection D' (W.pull P) (T.pull P s) =
      T.E.widthPull kbI color color (D ^ 2 • W) B (levelSection D W s)

  sx_level {D} : 0 < D → ∀ i, T.sx i ∈ T.level D ((2:ℕ) • HMat.diagId {i})
  sy_level {D} : 0 < D → ∀ i, T.sy i ∈ T.level D ((3:ℕ) • HMat.diagId {i})
  sz_level {D} : 0 < D → ∀ i, T.sz i ∈ T.level D (.diagId {i})
  levelSection_sx (i) : levelSection 1 ((2:ℕ) • HMat.diagId {i}) (T.sx i) =
    (T.E.axis KB color i).comap ((T.curve i).sx KB)
  levelSection_sy (i) : levelSection 1 ((3:ℕ) • HMat.diagId {i}) (T.sy i) =
    (T.E.axis KB color i).comap ((T.curve i).sy KB)
  levelSection_sz (i) : levelSection 1 (.diagId {i}) (T.sz i) =
    (T.E.axis KB color i).comap ((T.curve i).sz KB)

  levelSection_congr {D} {W : HMat ℕ} {I s} {Y : Space KB} {f g : Y ⟶ T.X} :
    W.On I → (∀ i ∈ I, f ≫ T.E.axis KB color i = g ≫ T.E.axis KB color i) →
    s ∈ T.level D W →
    f.comap (levelSection D W s) = g.comap (levelSection D W s)
  levelLine_ren {D} {W : HMat ℕ} {I} {σ : ℕ → ℕ} {Y : Space KB} {f g : Y ⟶ T.X} :
    W.On I → (D ^ 2 • W).Standard True color →
    (∀ i ∈ I, color (σ i) = color i) → Set.InjOn σ I →
    (∀ i ∈ I, ∀ c,
      f ≫ T.E.axisAt KB c color i = g ≫ T.E.axisAt KB c color (σ i)) →
    (T.levelLine D (W.ren σ)).pull g = (T.levelLine D W).pull f
  ren_level {D} {W : HMat ℕ} {I s} {σ : ℕ → ℕ} :
    W.On I → (∀ i ∈ I, color (σ i) = color i) → Set.InjOn σ I → s ∈ T.level D W →
    T.ren σ s ∈ T.level D (W.ren σ)
  levelSection_ren {D} {W : HMat ℕ} {I s} {σ : ℕ → ℕ} {Y : Space KB} {f g : Y ⟶ T.X} :
    W.On I → (∀ i ∈ I, color (σ i) = color i) → Set.InjOn σ I →
    (∀ i ∈ I, ∀ c,
      f ≫ T.E.axisAt KB c color i = g ≫ T.E.axisAt KB c color (σ i)) →
    s ∈ T.level D W →
    g.comap (levelSection D (W.ren σ) (T.ren σ s)) = f.comap (levelSection D W s)

export Bridge (levelSection_transition pull_level levelSection_pull sx_level sy_level sz_level
  levelSection_sx levelSection_sy levelSection_sz levelSection_congr levelLine_ren ren_level
  levelSection_ren)

class Existence : Prop where
  exists_tower (E : Curve) : ∃ T : Tower, T.E = E ∧ T.Laws ∧ T.Levels ∧ Nonempty T.Bridge

export Existence (exists_tower)

end Conjectures.Bsd.SeedEcTower.Tower
