import Conjectures.BrownianBuriedPoints.MarkedClosure.Framework
import Conjectures.BrownianBuriedPoints.Intersection.Barriers
import Conjectures.BrownianBuriedPoints.Intersection.Strips

-- SPDX-License-Identifier: Apache-2.0

section
/-! # Irreducible compact connections and their two dense sides -/
open Set Filter Topology TopologicalSpace MeasureTheory ProbabilityTheory

noncomputable section
namespace Conjectures.BrownianBuriedPoints.MarkedClosureAux
open ExcursionsBrownianBase FrozenTargets

structure Passage (K A B : Set ℂ) : Prop where
  compact : IsCompact K
  connected : IsConnected K
  start : (K ∩ A).Nonempty
  finish : (K ∩ B).Nonempty
  minimal : ∀ ⦃L : Set ℂ⦄, L ⊆ K → IsCompact L → IsConnected L →
    (L ∩ A).Nonempty → (L ∩ B).Nonempty → K ⊆ L

namespace Passage
variable {K A B : Set ℂ} {x : ℂ}

lemma trim (hk : IsCompact K) (hc : IsConnected K) (ha : IsClosed A)
    (hb : IsClosed B) (hka : (K ∩ A).Nonempty) (hkb : (K ∩ B).Nonempty) :
    ∃ M ⊆ K, Passage M A B := by
  let Z := {H : Set ℂ | IsCompact H ∧ IsConnected H ∧ (H ∩ A).Nonempty ∧ (H ∩ B).Nonempty}
  have hchain : ∀ c ⊆ Z, IsChain (· ⊆ ·) c → c.Nonempty → ∃ L ∈ Z, ∀ H ∈ c, L ⊆ H := by
    intro c hs hi hn
    have : Nonempty c := hn.to_subtype
    let F := fun i : c => i.val
    have hF (i : c) : IsCompact (F i) := (hs i.property).1
    have hd : Directed (· ⊇ ·) F := by
      intro i j
      rcases hi.total i.property j.property with he|he
      · exact ⟨i,Subset.rfl,he⟩
      · exact ⟨j,he,Subset.rfl⟩
    have hc' (i : c) : IsConnected (F i) := (hs i.property).2.1
    have hex {C : Set ℂ} (he : IsClosed C) (hn' : ∀ i, (F i ∩ C).Nonempty) :
        ((⋂ i, F i) ∩ C).Nonempty := by
      have hg : Directed (· ⊇ ·) (fun i => F i ∩ C) := by
        intro i j
        obtain ⟨k,h1,h2⟩ := hd i j
        exact ⟨k,inter_subset_inter_left _ h1,inter_subset_inter_left _ h2⟩
      have hkc (i : c) : IsCompact (F i ∩ C) := (hF i).inter_right he
      obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _
        hg hn' hkc (fun i => (hkc i).isClosed)
      exact ⟨y,mem_iInter.mpr fun i => (mem_iInter.mp hy i).1,
        (mem_iInter.mp hy (Classical.choice this)).2⟩
    let i := Classical.choice this
    refine ⟨⋂ j, F j, ⟨(hF i).of_isClosed_subset
      (isClosed_iInter fun j => (hF j).isClosed) (iInter_subset F i),
      Alarm.nested F hd hF hc',hex ha fun j => (hs j.property).2.2.1,
      hex hb fun j => (hs j.property).2.2.2⟩,fun H hH => iInter_subset F ⟨H,hH⟩⟩
  obtain ⟨M,hm,hM⟩ := zorn_superset_nonempty Z hchain K ⟨hk,hc,hka,hkb⟩
  rcases hM.1 with ⟨hc',hq,h1,h2⟩
  exact ⟨M,hm,hc',hq,h1,h2,fun _ hl hl' hcl hla hlb =>
    hM.2 (show _ ∈ Z from ⟨hl',hcl,hla,hlb⟩) hl⟩

theorem bump (hk : IsCompact K) (hc : IsConnected K) (hb : IsClosed B)
    (hx : x ∈ K \ B) (hm : (K ∩ B).Nonempty) :
    (closure (links (K \ B) x) ∩ B).Nonempty := by
  by_contra h
  let F := closure (links (K \ B) x)
  have hd : B ⊆ Fᶜ := fun y hy h' => h ⟨y,h',hy⟩
  obtain ⟨O,ho,hbo,hcl⟩ := normal_exists_closure_subset hb isClosed_closure.isOpen_compl hd
  have hx' : x ∉ closure O := fun he => hcl he (subset_closure (Links.self hx))
  have hh : K ⊆ Oᶜ ∪ closure O := fun _ h' =>
    or_iff_not_imp_left.mpr fun e => subset_closure (not_not.mp e)
  obtain ⟨y,hy,hy'⟩ := Links.first ho.isClosed_compl isClosed_closure hk hh
    hc.isPreconnected ⟨hx.1,hx'⟩ (hm.mono (inter_subset_inter_right _ (hbo.trans subset_closure)))
  have hs : K ∩ Oᶜ ⊆ K \ B := fun _ hz => ⟨hz.1,fun e => hz.2 (hbo e)⟩
  exact hcl hy' (subset_closure (Links.mono hs hy))

variable (h : Passage K A B)
include h

theorem flip : Passage K B A :=
  ⟨h.compact,h.connected,h.finish,h.start,fun _ hl h1 h2 h3 h4 => h.minimal hl h1 h2 h4 h3⟩

theorem dense (hb : IsClosed B) (hd : Disjoint A B) (hx : x ∈ K ∩ A) :
    closure (links (K \ B) x) = K := by
  have hx' : x ∈ K \ B := ⟨hx.1,disjoint_left.mp hd hx.2⟩
  have hm := bump h.compact h.connected hb hx' h.finish
  have hs := closure_minimal (Links.sub.trans (sdiff_subset (s := K))) h.compact.isClosed
    (t := K) (s := links (K \ B) x)
  exact Subset.antisymm hs (h.minimal hs (h.compact.of_isClosed_subset isClosed_closure hs)
    (Links.connected hx').closure ⟨x,subset_closure (Links.self hx'),hx.2⟩ hm)

end Passage
end Conjectures.BrownianBuriedPoints.MarkedClosureAux
end

section
open Set Filter Topology TopologicalSpace
noncomputable section
namespace Conjectures.BrownianBuriedPoints.MarkedClosureAux

namespace Passage
variable {K A B W : Set ℂ} {x y : ℂ}

/-- If each point of a continuum belongs to one of countably many closed
patches, any two dense subsets both meet some single patch. -/
theorem meet_patch (hk : IsCompact K) (hne : K.Nonempty) (P : ℕ → Set ℂ)
    (hp : ∀ i, IsClosed (P i)) (hcov : K ⊆ ⋃ i, P i)
    (ha : closure A = K) (hb : closure B = K) :
    ∃ i, (A ∩ P i).Nonempty ∧ (B ∩ P i).Nonempty := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hk
  have : Nonempty K := hne.to_subtype
  let D (i : ℕ) := (Subtype.val : K → ℂ) ⁻¹' P i
  have hD (i) : IsClosed (D i) := (hp i).preimage continuous_subtype_val
  have hU : ⋃ i, D i = univ := eq_univ_of_forall fun z =>
    by obtain ⟨i,hi⟩ := mem_iUnion.mp (hcov z.property); exact mem_iUnion.mpr ⟨i,hi⟩
  obtain ⟨i,z,hz⟩ := nonempty_interior_of_iUnion_of_closed hD hU
  obtain ⟨O,ho,he⟩ := isOpen_induced_iff.mp (show IsOpen (interior (D i)) from isOpen_interior)
  have hzo : z.val ∈ O := show z ∈ (Subtype.val : K → ℂ) ⁻¹' O from he.symm ▸ hz
  have aux {X : Set ℂ} (h : closure X = K) : (X ∩ P i).Nonempty := by
    obtain ⟨u,huo,hux⟩ := mem_closure_iff.mp (show z.val ∈ closure X by rw [h]; exact z.property)
      O ho hzo
    have huk : u ∈ K := by rw [← h]; exact subset_closure hux
    exact ⟨u,hux,show (⟨u,huk⟩ : K) ∈ D i from interior_subset
      (he ▸ (show (⟨u,huk⟩ : K) ∈ (Subtype.val : K → ℂ) ⁻¹' O from huo))⟩
  exact ⟨i,aux ha,aux hb⟩

/-- For an irreducible connection covered by closed patches, one patch links
the two dense families approaching from the opposite ends. -/
theorem handoff (h : Passage K A B) (ha : IsClosed A) (hb : IsClosed B)
    (hd : Disjoint A B) (hx : x ∈ K ∩ A) (hy : y ∈ K ∩ B)
    (P : ℕ → Set ℂ) (hp : ∀ i, IsClosed (P i)) (hcov : K ⊆ ⋃ i, P i) :
    ∃ i, (links (K \ B) x ∩ P i).Nonempty ∧ (links (K \ A) y ∩ P i).Nonempty :=
  meet_patch h.compact h.connected.nonempty P hp hcov
    (h.dense hb hd hx) (h.flip.dense ha hd.symm hy)

/-- The occupied color can be propagated past any closed subset of itself.
The final continuum avoids that entire closed subset and still reaches B. -/
theorem pass (hk : IsCompact K) (hc : IsConnected K) (hb : IsClosed B)
    (hkb : (K ∩ B).Nonempty) (hd : Disjoint W B)
    (hlink : ∀ x ∈ W, links (K \ B) x ⊆ W)
    (P : ℕ → Set ℂ) (hp : ∀ i, IsClosed (P i)) (hcov : K ⊆ ⋃ i, P i)
    (hsat : ∀ i, (K ∩ P i ∩ W).Nonempty → K ∩ P i ⊆ W)
    (ha : IsClosed A) (has : K ∩ A ⊆ W) (haw : (K ∩ W).Nonempty) :
    ∃ L ⊆ K, IsCompact L ∧ IsConnected L ∧ (L ∩ B).Nonempty ∧ (L ∩ W).Nonempty ∧
      Disjoint L A := by
  by_cases hm : (K ∩ A).Nonempty
  case neg => exact ⟨K,Subset.rfl,hk,hc,hkb,haw,disjoint_iff_inter_eq_empty.mpr
    (not_nonempty_iff_eq_empty.mp hm)⟩
  have hka := hk.isClosed.inter ha
  have hd' : Disjoint (K ∩ A) B := hd.mono_left has
  obtain ⟨M,hmK,hM⟩ := trim hk hc hka hb
    (hm.mono (subset_inter inter_subset_left Subset.rfl)) hkb
  obtain ⟨u,hu⟩ := hM.start
  obtain ⟨v,hv⟩ := hM.finish
  obtain ⟨i,⟨w,hw,hw'⟩,⟨z,⟨L,hL,hpL,hvL,hsub,hz⟩,hz'⟩⟩ :=
    hM.handoff hka hb hd' hu hv P hp (hmK.trans hcov)
  have hwk : w ∈ K := hmK (Links.sub hw).1
  have hww : w ∈ W := hlink u (has hu.2) (Links.mono (sdiff_subset_sdiff hmK Subset.rfl) hw)
  have hs : L ⊆ K := (hsub.trans sdiff_subset).trans hmK
  exact ⟨L,hs,hL,⟨⟨v,hvL⟩,hpL⟩,⟨v,hvL,hv.2⟩,⟨z,hz,
    hsat i ⟨w,⟨hwk,hw'⟩,hww⟩ ⟨hs hz,hz'⟩⟩,disjoint_left.mpr fun t ht he =>
      (hsub ht).2 ⟨hs ht,he⟩⟩

end Passage
end Conjectures.BrownianBuriedPoints.MarkedClosureAux
end
end
end

section
/-! # A limiting continuum for a missing compact connection

Consider classes in an open region which persist under enlargement of
the region. The ambient set is covered by closed patches, on each of
which the classes are relatively clopen. If the only unresolved links
touch a prescribed closed set, we shrink the region while escaping
each patch in turn.
-/
open Set Topology Filter TopologicalSpace Metric
noncomputable section
namespace Conjectures.BrownianBuriedPoints.MarkedClosureAux
open Panel

structure Network (E : Set ℂ) where
  patch : ℕ → Set ℂ
  closed : ∀ i, IsClosed (patch i)
  cover : E ⊆ ⋃ i, patch i
  band : Set ℂ → ℂ → Set ℂ
  sub : ∀ {O x}, band O x ⊆ E ∩ O
  refl : ∀ {O x}, x ∈ E ∩ O → x ∈ band O x
  step : ∀ {O U x y}, O ⊆ U → y ∈ band U x → band O y ⊆ band U x
  piece : ∀ {O x}, IsOpen O → ∀ i, O ∩ closure (patch i ∩ band O x) ⊆ band O x
  partition : ∀ {O x H}, IsOpen O → H ⊆ E ∩ O →
    ∃ P : ℕ → Set ℂ, (∀ i, IsClosed (P i)) ∧ H ⊆ ⋃ i, P i ∧
      ∀ i, (H ∩ P i ∩ band O x).Nonempty → H ∩ P i ⊆ band O x

namespace Network
variable {E K B : Set ℂ} (R : Network E)

def Away (K B : Set ℂ) :=
  ∀ ⦃M O : Set ℂ⦄, IsCompact M → IsPreconnected M → M ⊆ K \ B → IsOpen O →
    M ⊆ O → ∀ x ∈ M, M ⊆ R.band O x

structure Frame (K B : Set ℂ) where
  site : Finset Base
  body : Set ℂ
  origin : ℂ
  inc : body ⊆ K
  inside : body ⊆ region site
  hx : origin ∈ body
  bridge : Passage body {origin} B
  miss : Disjoint (R.band (region site) origin) B

variable {R}

namespace Frame
variable (F : R.Frame K B)

def area := region F.site

def color := R.band F.area F.origin

lemma open_area : IsOpen F.area := region_open _

lemma body_sub : F.body ⊆ F.area := F.inside

lemma avoids : Disjoint F.color B := F.miss

lemma self (hK : K ⊆ E) : F.origin ∈ F.color :=
  R.refl ⟨hK (F.inc F.hx), F.body_sub F.hx⟩

lemma carries (ha : R.Away K B) {x : ℂ} (hx : x ∈ F.color) :
    links (F.body \ B) x ⊆ F.color := by
  rintro y ⟨M,hM,hc,hxM,hm,hy⟩
  have hs : M ⊆ K \ B := hm.trans (sdiff_subset_sdiff F.inc Subset.rfl)
  exact R.step Subset.rfl hx (ha hM hc hs F.open_area
    ((hm.trans sdiff_subset).trans F.body_sub) x hxM hy)

lemma adheres (hK : K ⊆ E) (ha : R.Away K B) (hb : IsClosed B) :
    F.body ⊆ closure F.color := by
  have hd : Disjoint ({F.origin} : Set ℂ) B :=
    F.avoids.mono_left (singleton_subset_iff.mpr (F.self hK))
  exact (F.bridge.dense hb hd ⟨F.hx,mem_singleton _⟩).symm.le.trans
    (closure_mono (F.carries ha (F.self hK)))

structure Refines (n : ℕ) (G : R.Frame K B) : Prop where
  smaller : G.body ⊆ F.body
  opens : G.area ⊆ F.area
  restrict : G.color ⊆ F.color
  escape : Disjoint G.color (R.patch n)
  near : G.area ⊆ thickening (1 / (n + 1 : ℝ)) G.body

lemma refine (hK : K ⊆ E) (ha : R.Away K B) (hb : IsClosed B) (n : ℕ) :
    ∃ G : R.Frame K B, F.Refines n G := by
  let A := closure (R.patch n ∩ F.color)
  have hs : F.body ∩ A ⊆ F.color := fun _ hx =>
    R.piece F.open_area n ⟨F.body_sub hx.1,hx.2⟩
  obtain ⟨P,hp,hcov,hsat⟩ := R.partition (x := F.origin) F.open_area
    (subset_inter (F.inc.trans hK) F.body_sub)
  obtain ⟨L,hl,hL,hc,hlb,⟨x,hx,hx'⟩,hdis⟩ :=
    Passage.pass F.bridge.compact F.bridge.connected hb F.bridge.finish F.avoids
      (fun _ ht => F.carries ha ht) P hp hcov hsat isClosed_closure hs
        ⟨F.origin,F.hx,F.self hK⟩
  obtain ⟨M,hm,hM⟩ := Passage.trim hL hc (isClosed_singleton (x := x)) hb
    ⟨x,hx,mem_singleton _⟩ hlb
  have hmx : x ∈ M := by
    obtain ⟨z,hz,hz'⟩ := hM.start
    exact mem_singleton_iff.mp hz' ▸ hz
  let O := (F.area \ A) ∩ thickening (1 / (n + 1 : ℝ)) M
  have ho : IsOpen O := (F.open_area.sdiff isClosed_closure).inter isOpen_thickening
  have hs' : M ⊆ O := fun z hz => ⟨⟨F.body_sub (hl (hm hz)),disjoint_left.mp hdis (hm hz)⟩,
    mem_thickening_iff.mpr ⟨z,hz,by rw [dist_self]; positivity⟩⟩
  obtain ⟨s,hms,hso⟩ := refine_region hM.compact ho hs'
  have hsA : region s ⊆ F.area := hso.trans (inter_subset_left.trans sdiff_subset)
  have hcol : R.band (region s) x ⊆ F.color := R.step hsA hx'
  let G : R.Frame K B :=
    ⟨s,M,x,(hm.trans hl).trans F.inc,hms,hmx,hM,F.avoids.mono_left hcol⟩
  have he : Disjoint G.color (R.patch n) := by
    refine disjoint_left.mpr fun z hz hz' => ?_
    have hzO : z ∈ region s := (R.sub hz).2
    exact (hso hzO).1.2 (subset_closure ⟨hz',hcol hz⟩)
  exact ⟨G,hm.trans hl,hsA,hcol,he,hso.trans inter_subset_right⟩

/-- A subconnection can be used as the start of the next refinement. -/
lemma insert_body {M : Set ℂ} (hb : IsClosed B) (hm : M ⊆ F.body) (hk : IsCompact M)
    (hc : IsConnected M) (hmB : (M ∩ B).Nonempty) (hmW : (M ∩ F.color).Nonempty) :
    ∃ G : R.Frame K B, G.body ⊆ M ∧ G.area = F.area ∧ G.color ⊆ F.color := by
  obtain ⟨x,hx,hx'⟩ := hmW
  obtain ⟨L,hl,hL⟩ := Passage.trim hk hc (isClosed_singleton (x := x)) hb
    ⟨x,hx,mem_singleton _⟩ hmB
  have hlx : x ∈ L := by
    obtain ⟨z,hz,hz'⟩ := hL.start
    exact mem_singleton_iff.mp hz' ▸ hz
  have hs : R.band F.area x ⊆ F.color := R.step Subset.rfl hx'
  exact ⟨⟨F.site,L,x,(hl.trans hm).trans F.inc,(hl.trans hm).trans F.inside,hlx,hL,
    F.avoids.mono_left hs⟩,hl,rfl,hs⟩

lemma greedy (hK : K ⊆ E) (ha : R.Away K B) (hb : IsClosed B) (n : ℕ) (V : Set ℂ) :
    ∃ G : R.Frame K B, F.Refines n G ∧
      ((G.body ∩ V).Nonempty →
        ∀ M ⊆ F.body, IsCompact M → IsConnected M → (M ∩ B).Nonempty →
          (M ∩ F.color).Nonempty → (M ∩ V).Nonempty) := by
  by_cases he : ∃ G : R.Frame K B, F.Refines n G ∧ ¬ (G.body ∩ V).Nonempty
  · obtain ⟨G,hG,hv⟩ := he
    exact ⟨G,hG,fun h => (hv h).elim⟩
  obtain ⟨G,hG⟩ := F.refine hK ha hb n
  refine ⟨G,hG,?_⟩
  intro _ M hm hk hc hmB hmW
  obtain ⟨D,hd,hD,hD'⟩ := F.insert_body hb hm hk hc hmB hmW
  obtain ⟨L,hL⟩ := D.refine hK ha hb n
  have hl : F.Refines n L := ⟨hL.smaller.trans (hd.trans hm),
    hL.opens.trans hD.le,hL.restrict.trans hD',hL.escape,hL.near⟩
  by_contra hn
  exact he ⟨L,hl,fun h => hn (h.mono (inter_subset_inter_left _ (hL.smaller.trans hd)))⟩

end Frame

/-- The limiting continuum cannot meet every late class. In a patch with
nonempty relative interior, greedy minimization forces any retained
subconnection to revisit that patch. This contradicts eventual escape. -/
lemma clear (hK : K ⊆ E) (ha : R.Away K B) (hb : IsClosed B) (F : R.Frame K B)
    {J : Set ℂ} (hj : J ⊆ F.body) (hc : IsConnected J) (hk : IsCompact J)
    (hm : (J ∩ B).Nonempty) {V : Set ℂ} (ho : IsOpen V)
    (hpass : ∀ M ⊆ J, IsCompact M → IsConnected M → (M ∩ B).Nonempty →
      (M ∩ F.color).Nonempty → (M ∩ V).Nonempty)
    (hno : Disjoint (J ∩ V) F.color) :
    Disjoint J F.color := by
  by_contra hd
  obtain ⟨G,hg,_,hgf⟩ := F.insert_body hb hj hk hc hm (not_disjoint_iff.mp hd)
  obtain ⟨z,hz,hz'⟩ := hpass G.body hg G.bridge.compact G.bridge.connected G.bridge.finish
    ⟨G.origin,G.hx,hgf (G.self hK)⟩
  have hsub : G.body ⊆ closure (G.body ∩ G.color) := by
    have hd' : Disjoint ({G.origin} : Set ℂ) B :=
      G.avoids.mono_left (singleton_subset_iff.mpr (G.self hK))
    apply (G.bridge.dense hb hd' ⟨G.hx,mem_singleton _⟩).symm.le.trans
    exact closure_mono (subset_inter (Links.sub.trans sdiff_subset) (G.carries ha (G.self hK)))
  obtain ⟨w,hw,hw',hw''⟩ := mem_closure_iff.mp (hsub hz) V ho hz'
  exact disjoint_left.mp hno ⟨hg hw',hw⟩ (hgf hw'')

lemma interior_cell (hK : K ⊆ E) (hk : IsCompact K) (hne : K.Nonempty)
    (R : Network E) :
    ∃ (j : ℕ) (i : Base), (K ∩ cell i).Nonempty ∧ K ∩ cell i ⊆ R.patch j := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hk
  have : Nonempty K := hne.to_subtype
  let D (i : ℕ) := (Subtype.val : K → ℂ) ⁻¹' R.patch i
  have hD (i) : IsClosed (D i) := (R.closed i).preimage continuous_subtype_val
  have hU : ⋃ i, D i = univ := eq_univ_of_forall fun z => by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (R.cover (hK z.property))
    exact mem_iUnion.mpr ⟨i,hi⟩
  obtain ⟨j,z,hz⟩ := nonempty_interior_of_iUnion_of_closed hD hU
  obtain ⟨O,ho,he⟩ := isOpen_induced_iff.mp (show IsOpen (interior (D j)) from isOpen_interior)
  obtain ⟨i,hi,hi'⟩ := refine_cell ho (show z.val ∈ O from
    show z ∈ (Subtype.val : K → ℂ) ⁻¹' O from he.symm ▸ hz)
  exact ⟨j,i,⟨z.val,z.property,hi⟩,fun y hy =>
    show (⟨y,hy.1⟩ : K) ∈ D j from interior_subset (he ▸
      (show (⟨y,hy.1⟩ : K) ∈ (Subtype.val : K → ℂ) ⁻¹' O from hi' hy.2))⟩

structure Layer (R : Network E) (K B : Set ℂ) where
  J : Set ℂ
  compact : IsCompact J
  connected : IsConnected J
  sub : J ⊆ K
  meet : (J ∩ B).Nonempty
  site : ℕ → Finset Base
  a : ℕ → ℂ
  chain : Antitone (fun i => R.band (region (site i)) (a i))
  visit : ∀ i, a i ∈ R.band (region (site i)) (a i)
  base : ∀ i, J ⊆ region (site i)
  adhere : ∀ i, J ⊆ closure (R.band (region (site i)) (a i))
  escape : ∀ n, Disjoint (R.band (region (site (n+1))) (a (n+1))) (R.patch n)
  separated : ∃ n, Disjoint J (R.band (region (site n)) (a n))
  approx : ∀ U, IsOpen U → J ⊆ U → ∃ n, region (site n) ⊆ U

lemma layer (hK : K ⊆ E) (ha : R.Away K B) (hb : IsClosed B) (F : R.Frame K B) :
    Nonempty (R.Layer K B) := by
  obtain ⟨i,_,_⟩ := refine_cell isOpen_univ (mem_univ (0 : ℂ))
  have : Nonempty Base := ⟨i⟩
  obtain ⟨enum,hen⟩ := exists_surjective_nat Base
  choose step hs using fun (n : ℕ) (G : R.Frame K B) => G.greedy hK ha hb n (cell (enum n))
  let T : ℕ → R.Frame K B := Nat.rec F step
  have ht (n : ℕ) : (T n).Refines n (T (n+1)) := (hs n (T n)).1
  let M := fun n => (T n).body
  have hm : Antitone M := antitone_nat_of_succ_le fun n => (ht n).smaller
  have hd : Directed (· ⊇ ·) M := fun i j =>
    ⟨max i j,hm (le_max_left i j),hm (le_max_right i j)⟩
  have hk (n) : IsCompact (M n) := (T n).bridge.compact
  let J := ⋂ n, M n
  have hkc : IsCompact J := (hk 0).of_isClosed_subset
    (isClosed_iInter (fun i => (hk i).isClosed)) (iInter_subset M 0)
  have hc : IsConnected J := Alarm.nested M hd hk (fun n => (T n).bridge.connected)
  have hmeet : (J ∩ B).Nonempty := by
    let D := fun n => M n ∩ B
    have hD : Directed (· ⊇ ·) D := by
      intro i j
      obtain ⟨n,h1,h2⟩ := hd i j
      exact ⟨n,inter_subset_inter_left _ h1,inter_subset_inter_left _ h2⟩
    have hk' (n) : IsCompact (D n) := (hk n).inter_right hb
    obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed D hD
      (fun i => (T i).bridge.finish) hk' (fun i => (hk' i).isClosed)
    exact ⟨z,mem_iInter.mpr (fun i => (mem_iInter.mp hz i).1),(mem_iInter.mp hz 0).2⟩
  have hcol : Antitone (fun i => (T i).color) :=
    antitone_nat_of_succ_le (fun n => (ht n).restrict)
  have hclear : ∃ n, Disjoint J (T n).color := by
    obtain ⟨j,u,hu,hj⟩ := interior_cell (((iInter_subset M 0).trans (T 0).inc).trans hK)
      hkc hc.nonempty R
    obtain ⟨k,rfl⟩ := hen u
    let n := max k (j+1)
    refine ⟨n,clear hK ha hb (T n) (iInter_subset M n) hc hkc hmeet (cell_open (enum k)) ?_ ?_⟩
    · have h' : ((T (k+1)).body ∩ cell (enum k)).Nonempty :=
        hu.mono (inter_subset_inter_left _ (iInter_subset M (k+1)))
      intro L hl hk' hc' hB hw
      exact (hs k (T k)).2 h' L (hl.trans (iInter_subset M k)) hk' hc' hB
        (hw.mono (inter_subset_inter_right _ (hcol (le_max_left _ _))))
    · exact (ht j).escape.symm.mono hj (hcol (le_max_right _ _))
  refine ⟨J,hkc,hc,(iInter_subset M 0).trans (T 0).inc,hmeet,
    fun n => (T n).site,fun n => (T n).origin,
    antitone_nat_of_succ_le (fun n => (ht n).restrict),fun n => (T n).self hK,
    fun n => (iInter_subset M n).trans (T n).inside,
    fun n => (iInter_subset M n).trans ((T n).adheres hK ha hb),fun n => (ht n).escape,hclear,?_⟩
  intro U hu hu'
  obtain ⟨O,ho,hjo,hcl⟩ := normal_exists_closure_subset hkc.isClosed hu hu'
  obtain ⟨i,hi⟩ := ((hk 0).diff ho).elim_directed_family_closed M
    (fun n => (hk n).isClosed) (disjoint_left.mpr fun _ h hh => h.2 (hjo hh)) hd
  have him : M i ⊆ U := fun _ hz => (show O ⊆ U from subset_closure.trans hcl)
    (by_contra fun e => disjoint_left.mp hi ⟨hm (Nat.zero_le i) hz,e⟩ hz)
  obtain ⟨δ,hδ,hδ'⟩ := (hk i).exists_thickening_subset_open hu him
  obtain ⟨k,hk'⟩ := exists_nat_one_div_lt hδ
  let n := max k i
  have hsmall : 1 / (n + 1 : ℝ) ≤ δ := by
    apply le_trans _ hk'.le
    exact one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (by exact_mod_cast (le_max_left k i)) _)
  refine ⟨n+1,(ht n).near.trans ?_⟩
  exact (thickening_mono hsmall _).trans
    ((thickening_subset_of_subset _ (hm ((le_max_right k i).trans (Nat.le_succ _)))).trans hδ')

end Network
end Conjectures.BrownianBuriedPoints.MarkedClosureAux
end
end

section
/-! # Identifying a frontier from one connected side of a limiting barrier -/
open Set Topology Filter TopologicalSpace Metric
noncomputable section
namespace Conjectures.BrownianBuriedPoints.MarkedClosureAux
open IntersectionAux

structure Screen (U J W : Set ℂ) (p q : ℂ) : Prop where
  area : IsOpen U
  closed : IsClosed J
  region : W ⊆ U
  anchor : p ∈ W
  near : IsPreconnected W
  approximate : ∀ H : Set ℂ, IsCompact H → H ⊆ U \ J →
    ∃ A : Set ℂ, IsClosed A ∧ Blocks U p q A ∧ Disjoint A W ∧ Disjoint A H

namespace Screen
variable {U J W Z : Set ℂ} {p q : ℂ} (s : Screen U J W p q)

include s

lemma behind : Disjoint (connectedComponentIn (U \ J) q) (closure W) := by
  rw [disjoint_left]
  intro x hx hw
  obtain ⟨C,hc,hk,hq,hx',hu⟩ := link_of_mem (s.area.sdiff s.closed) hx
  obtain ⟨A,ha,hb,hd,hd'⟩ := s.approximate C hc hu
  have hs : C ⊆ U \ A := fun _ h => ⟨(hu h).1,disjoint_right.mp hd' h⟩
  have hW : W ⊆ U \ A := fun _ h => ⟨s.region h,disjoint_right.mp hd h⟩
  have hm : x ∈ connectedComponentIn (U \ A) q :=
    hk.subset_connectedComponentIn hq hs hx'
  obtain ⟨z,hz,hz'⟩ := mem_closure_iff.mp hw _
    (s.area.sdiff ha).connectedComponentIn hm
  have hpz : z ∈ connectedComponentIn (U \ A) p :=
    s.near.subset_connectedComponentIn s.anchor hW hz'
  exact hb.symm ((connectedComponentIn_eq hz).symm ▸
    (connectedComponentIn_eq hpz ▸ (mem_connectedComponentIn (hW s.anchor))))

/-- The q-side is determined by the region, if the barrier is adherent
to the region in the open test set. -/
theorem identify (hJ : U ∩ J ⊆ closure W) :
    connectedComponentIn (U \ J) q = connectedComponentIn (U \ closure W) q := by
  refine Subset.antisymm ?_ (connectedComponentIn_mono q fun _ h =>
    ⟨h.1, fun he => h.2 (hJ ⟨h.1,he⟩)⟩)
  intro x hx
  have hh : connectedComponentIn (U \ J) q ⊆ U \ closure W := fun _ h =>
    ⟨(connectedComponentIn_subset _ _ h).1,disjoint_left.mp s.behind h⟩
  have hq : q ∈ U \ J := connectedComponentIn_nonempty_iff.mp ⟨x,hx⟩
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hq) hh hx

theorem frontier_subset (hJ : U ∩ J ⊆ closure W) :
    U ∩ frontier (connectedComponentIn (U \ closure W) q) ⊆ J := by
  rw [← s.identify hJ]
  rintro z ⟨hz,hcl,hno⟩
  by_contra hn
  have hu : z ∈ U \ J := ⟨hz,hn⟩
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp hcl _
    (s.area.sdiff s.closed).connectedComponentIn (mem_connectedComponentIn hu)
  have hmem : z ∈ connectedComponentIn (U \ J) q := by
    rw [connectedComponentIn_eq hy',← connectedComponentIn_eq hy]
    exact mem_connectedComponentIn hu
  exact hno ((s.area.sdiff s.closed).connectedComponentIn.interior_eq.symm ▸ hmem)

theorem recover (hJ : U ∩ J ⊆ closure W)
    (hv : U ∩ J ⊆ closure (connectedComponentIn (U \ J) q)) :
    U ∩ J = U ∩ frontier (connectedComponentIn (U \ closure W) q) := by
  refine Subset.antisymm ?_ (subset_inter inter_subset_left (s.frontier_subset hJ))
  rw [← s.identify hJ]
  exact fun _ h => ⟨h.1,hv h,fun he => (connectedComponentIn_subset _ _ (interior_subset he)).2 h.2⟩

/-- An opposite region in the q-side can meet the closure of W in the test
set only on the limiting barrier. -/
theorem common (hZ : Z ⊆ connectedComponentIn (U \ J) q) :
    U ∩ (closure W ∩ closure Z) ⊆ J := by
  rintro z ⟨hz,hw,hcl⟩
  by_contra hn
  have hu : z ∈ U \ J := ⟨hz,hn⟩
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp hcl _
    (s.area.sdiff s.closed).connectedComponentIn (mem_connectedComponentIn hu)
  apply disjoint_left.mp s.behind _ hw
  rw [connectedComponentIn_eq (hZ hy'),← connectedComponentIn_eq hy]
  exact mem_connectedComponentIn hu

end Screen
end Conjectures.BrownianBuriedPoints.MarkedClosureAux
end
end

section
/-! # Marking oscillating planar crossings by a gap on one line

A sequence of barriers converging into a closed patch can alternate
between the different sides of the patch. When the patch is covered by
finitely many connected pieces in the strip near the line, a single
open interval complementary to the patch sees arbitrarily late crossings.
Consequently one of its endpoints belongs to the limiting set.
-/

open Set Topology Filter TopologicalSpace
open Metric hiding mem_closure_iff
noncomputable section
namespace Conjectures.BrownianBuriedPoints.MarkedClosureAux
open IntersectionAux

namespace Transverse

variable {U P : Set ℂ} {g : ℝ → ℂ} {l r : ℝ}

/-- A bounded interval avoiding the patch and with both endpoints
on the patch or on the two given bounds. -/
structure Gap (g : ℝ → ℂ) (P : Set ℂ) (l r a b : ℝ) : Prop where
  left : l ≤ a
  right : b ≤ r
  lt : a < b
  enter : a = l ∨ g a ∈ P
  leave : b = r ∨ g b ∈ P
  free : ∀ t ∈ Ioo a b, g t ∉ P

theorem Gap.unique {a b c d t : ℝ} (h : Gap g P l r a b) (k : Gap g P l r c d)
    (ht : t ∈ Ioo a b) (ht' : t ∈ Ioo c d) : a = c ∧ b = d := by
  have same {a b c d : ℝ} (ha : Gap g P l r a b) (hb : Gap g P l r c d)
      (ha' : t ∈ Ioo a b) (hb' : t ∈ Ioo c d) : a ≤ c ∧ d ≤ b := by
    constructor
    · by_contra! e
      exact hb.free a ⟨e,ha'.1.trans hb'.2⟩ (ha.enter.resolve_left
        (ne_of_gt (hb.left.trans_lt e)))
    · by_contra! e
      exact hb.free b ⟨hb'.1.trans ha'.2,e⟩ (ha.leave.resolve_left
        (ne_of_lt (e.trans_le hb.right)))
  exact ⟨le_antisymm (same h k ht ht').1 (same k h ht' ht).1,
    le_antisymm (same k h ht' ht).2 (same h k ht ht').2⟩

theorem countable (g : ℝ → ℂ) (P : Set ℂ) (l r : ℝ) :
    {ab : ℝ × ℝ | Gap g P l r ab.1 ab.2}.Countable := by
  let S := {ab : ℝ × ℝ | Gap g P l r ab.1 ab.2}
  choose f hf using fun z : S => exists_rat_btwn z.property.lt
  have hi : Function.Injective f := by
    intro x y e
    have hy : (f x : ℝ) ∈ Ioo y.val.1 y.val.2 := by rw [e]; exact hf y
    obtain ⟨h,k⟩ := x.property.unique y.property (hf x) hy
    exact Subtype.ext (Prod.ext h k)
  exact countable_coe_iff.mp (Function.Injective.countable hi)

theorem gap_between {A B : Set ℝ} (ha : IsClosed A) (hb : IsClosed B)
    (hd : Disjoint A B) (hl : l ∈ A) (hr : r ∈ B) (hle : l ≤ r)
    (hcov : ∀ t ∈ Icc l r, g t ∈ P → t ∈ A ∪ B)
    (hA : ∀ t ∈ A, t = l ∨ g t ∈ P)
    (hB : ∀ t ∈ B, t = r ∨ g t ∈ P) :
    ∃ a b, Gap g P l r a b ∧ a ∈ A ∧ b ∈ B := by
  obtain ⟨b,hb'⟩ := (isCompact_Icc.inter_right hb).exists_isLeast ⟨r,right_mem_Icc.mpr hle,hr⟩
  obtain ⟨a,ha'⟩ := (isCompact_Icc.inter_right ha).exists_isGreatest
    ⟨l,left_mem_Icc.mpr hb'.1.1.1,hl⟩
  have hab : a < b := lt_of_le_of_ne ha'.1.1.2
    (fun h => disjoint_left.mp hd ha'.1.2 (h.symm ▸ hb'.1.2))
  refine ⟨a,b,⟨ha'.1.1.1,hb'.1.1.2,hab,hA _ ha'.1.2,hB _ hb'.1.2,?_⟩,ha'.1.2,hb'.1.2⟩
  intro t ht hp
  have hlt := ha'.1.1.1.trans ht.1.le
  have htr := ht.2.le.trans hb'.1.1.2
  rcases hcov t ⟨hlt,htr⟩ hp with e | e
  · exact ht.1.not_ge (ha'.2 ⟨⟨hlt,ht.2.le⟩,e⟩)
  · exact ht.2.not_ge (hb'.2 ⟨⟨hlt,htr⟩,e⟩)

structure Sections (U P : Set ℂ) (g : ℝ → ℂ) (l r : ℝ) where
  n : ℕ
  part : Fin n → Set ℂ
  closed : ∀ i, IsClosed (part i)
  conn : ∀ i, IsPreconnected (part i)
  sub : ∀ i, part i ⊆ U ∩ P
  cover : ∀ t ∈ Icc l r, g t ∈ P → ∃ i, g t ∈ part i

structure Separates (U P : Set ℂ) (g : ℝ → ℂ) (l r : ℝ) (C : Set ℂ) : Prop where
  miss : Disjoint P C
  away_l : g l ∉ C
  away_r : g r ∉ C
  cut : Blocks U (g l) (g r) C

theorem Sections.find_gap (s : Sections U P g l r) (hg : Continuous g)
    (hu : MapsTo g (Icc l r) U) (hlr : l ≤ r) {W : ℕ → Set ℂ}
    (hf : ∃ᶠ n in atTop, ∃ C ⊆ W n, Separates U P g l r C) :
    ∃ a b, Gap g P l r a b ∧ ∃ᶠ n in atTop, ∃ t ∈ Ioo a b, g t ∈ W n := by
  classical
  let A (c : Set (Fin s.n)) := insert l (g ⁻¹' (⋃ i ∈ c, s.part i))
  let B (c : Set (Fin s.n)) := insert r (g ⁻¹' (⋃ i ∈ cᶜ, s.part i))
  have hsplit : ∃ᶠ n in atTop, ∃ c : Set (Fin s.n), ∃ C ⊆ W n,
      (∀ t ∈ A c, g t ∈ connectedComponentIn (U \ C) (g l)) ∧
      (∀ t ∈ B c, g t ∉ connectedComponentIn (U \ C) (g l) ∧ g t ∉ C) := by
    apply hf.mono
    rintro n ⟨C,hc,h⟩
    let S := connectedComponentIn (U \ C) (g l)
    let c := {i | (s.part i ∩ S).Nonempty}
    have ht (i) : s.part i ⊆ U \ C := fun _ hx =>
      ⟨(s.sub i hx).1,disjoint_left.mp h.miss (s.sub i hx).2⟩
    refine ⟨c,C,hc,?_,?_⟩
    · rintro t (rfl|ht')
      · exact mem_connectedComponentIn ⟨hu (left_mem_Icc.mpr hlr),h.away_l⟩
      obtain ⟨i,hi,ht''⟩ := mem_iUnion₂.mp ht'
      obtain ⟨x,hx,hx'⟩ := hi
      rw [connectedComponentIn_eq hx']
      exact (s.conn i).subset_connectedComponentIn hx (ht i) ht''
    · rintro t (rfl|ht')
      · exact ⟨h.cut,h.away_r⟩
      obtain ⟨i,hi,ht''⟩ := mem_iUnion₂.mp ht'
      exact ⟨fun e => hi ⟨_,ht'',e⟩,(ht i ht'').2⟩
  obtain ⟨c,hc⟩ := frequently_exists.mp hsplit
  obtain ⟨_,C,_,h1,h2⟩ := hc.exists
  have hd : Disjoint (A c) (B c) := disjoint_left.mpr fun t ht ht' =>
    (h2 t ht').1 (h1 t ht)
  have hA : IsClosed (A c) :=
    isClosed_singleton.union (((toFinite c).isClosed_biUnion (fun i _ => s.closed i)).preimage hg)
  have hB : IsClosed (B c) :=
    isClosed_singleton.union (((toFinite cᶜ).isClosed_biUnion (fun i _ => s.closed i)).preimage hg)
  have hcov (t) (ht : t ∈ Icc l r) (hp : g t ∈ P) : t ∈ A c ∪ B c := by
    obtain ⟨i,hi⟩ := s.cover t ht hp
    by_cases e : i ∈ c
    · exact Or.inl (mem_insert_of_mem _ (mem_iUnion₂.mpr ⟨i,e,hi⟩))
    · exact Or.inr (mem_insert_of_mem _ (mem_iUnion₂.mpr ⟨i,e,hi⟩))
  obtain ⟨a,b,ha,hb,hb'⟩ := gap_between hA hB hd (mem_insert _ _) (mem_insert _ _) hlr
    hcov (by
      rintro t (h|h)
      · exact Or.inl h
      obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp h
      exact Or.inr (s.sub i hi).2)
    (by
      rintro t (h|h)
      · exact Or.inl h
      obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp h
      exact Or.inr (s.sub i hi).2)
  refine ⟨a,b,ha,hc.mono ?_⟩
  rintro n ⟨D,hD,hl,hr⟩
  by_contra hn
  have him : g '' Icc a b ⊆ U \ D := by
    rintro _ ⟨t,ht,rfl⟩
    refine ⟨hu (Icc_subset_Icc ha.left ha.right ht),?_⟩
    rcases ht.1.eq_or_lt with h|h
    · rw [← h]
      exact (connectedComponentIn_subset _ _ (hl a hb)).2
    rcases ht.2.eq_or_lt with h'|h'
    · rw [h']
      exact (hr b hb').2
    exact fun e => hn ⟨t,⟨h,h'⟩,hD e⟩
  apply (hr b hb').1
  rw [connectedComponentIn_eq (hl a hb)]
  exact (isPreconnected_Icc.image g hg.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem g (left_mem_Icc.mpr ha.lt.le)) him
    (mem_image_of_mem g (right_mem_Icc.mpr ha.lt.le))

/-- The property used of the closed patches. -/
def Fine (P : Set ℂ) :=
  ∀ (x : ℂ) (r : ℝ), 0 < r →
    ∃ S : Set (Set ℂ), S.Finite ∧
      (∀ T ∈ S, IsClosed T ∧ IsPreconnected T ∧ T ⊆ closedBall x r ∩ P) ∧
      ∀ z ∈ ball x (r / 8), z ∈ P → ∃ T ∈ S, z ∈ T

lemma Fine.convex (hc : IsClosed P) (hv : Convex ℝ P) : Fine P := by
  intro x r hr
  refine ⟨{closedBall x r ∩ P},finite_singleton _,?_,?_⟩
  · rintro _ rfl
    exact ⟨isClosed_closedBall.inter hc,((convex_closedBall x r).inter hv).isPreconnected,
      Subset.rfl⟩
  · intro z hz hz'
    exact ⟨_,mem_singleton _,ball_subset_closedBall (ball_subset_ball (by linarith : r / 8 ≤ r) hz),hz'⟩

open LocalAccessMain in
lemma Fine.domain {T : Set ℂ} (ht : IsClosed T) (hp : PropertyS T) (y : ℂ) :
    Fine (closure (connectedComponentIn Tᶜ y)) := by
  intro x r hr
  let G := connectedComponentIn Tᶜ y
  by_cases hs : G ⊆ ball x r
  · refine ⟨{closure G},finite_singleton _,?_,fun _ _ h => ⟨_,mem_singleton _,h⟩⟩
    rintro _ rfl
    exact ⟨isClosed_closure,isPreconnected_connectedComponentIn.closure,
      subset_inter (closure_minimal (hs.trans ball_subset_closedBall) isClosed_closedBall) Subset.rfl⟩
  let F := {W : Set ℂ | ∃ z ∈ G ∩ ball x (r / 8),
    W = connectedComponentIn (G ∩ ball x r) z}
  have hf : F.Finite := finite_crossing_components ht hp hr hs
  refine ⟨closure '' F,hf.image _,?_,?_⟩
  · rintro _ ⟨_,⟨z,_,rfl⟩,rfl⟩
    have hs' := connectedComponentIn_subset (G ∩ ball x r) z
    exact ⟨isClosed_closure,isPreconnected_connectedComponentIn.closure,
      subset_inter (closure_minimal ((hs'.trans inter_subset_right).trans ball_subset_closedBall)
        isClosed_closedBall) (closure_mono (hs'.trans inter_subset_left))⟩
  · intro z hz h
    have he : G ∩ ball x (r / 8) ⊆ ⋃ V ∈ F, V := by
      intro w hw
      exact mem_iUnion₂.mpr ⟨_,⟨w,hw,rfl⟩,mem_connectedComponentIn
        ⟨hw.1,ball_subset_ball (by linarith : r / 8 ≤ r) hw.2⟩⟩
    have h' := closure_mono he (isOpen_ball.closure_inter ⟨h,hz⟩)
    rw [hf.closure_biUnion] at h'
    obtain ⟨V,hv,hz'⟩ := mem_iUnion₂.mp h'
    exact ⟨_,mem_image_of_mem closure hv,hz'⟩

theorem Fine.sections (h : Fine P) (hg : Continuous g) (ho : IsOpen U)
    (hu : MapsTo g (Icc l r) U) : Nonempty (Sections U P g l r) := by
  classical
  let I := g '' Icc l r
  have hi : IsCompact I := isCompact_Icc.image hg
  have hs : I ⊆ U := image_subset_iff.mpr hu
  choose d hd hu' using fun x : I => nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds (hs x.property))
  choose C hf hc hcov using fun x : I => h x.val (d x) (hd x)
  obtain ⟨s,hsub⟩ := hi.elim_finite_subcover (fun x : I => ball x.val (d x / 8))
    (fun _ => isOpen_ball) fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self
      (div_pos (hd _) (by norm_num))⟩
  let Z := ⋃ x ∈ (s : Set I), C x
  have hz : Z.Finite := s.finite_toSet.biUnion (fun x _ => hf x)
  have : Finite Z := hz.to_subtype
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin Z
  have hZ (z : Z) : IsClosed z.val ∧ IsPreconnected z.val ∧ z.val ⊆ U ∩ P := by
    obtain ⟨x,_,hx⟩ := mem_iUnion₂.mp z.property
    obtain ⟨ha,hb,hc'⟩ := hc x _ hx
    exact ⟨ha,hb,hc'.trans (inter_subset_inter_left _ (hu' x))⟩
  refine ⟨n,fun i => (e.symm i).val,fun i => (hZ _).1,fun i => (hZ _).2.1,fun i => (hZ _).2.2,?_⟩
  intro t ht hp
  obtain ⟨x,hx,ht'⟩ := mem_iUnion₂.mp (hsub (mem_image_of_mem g ht))
  obtain ⟨V,hv,hv'⟩ := hcov x _ ht' hp
  let z : Z := ⟨V,mem_iUnion₂.mpr ⟨x,hx,hv⟩⟩
  exact ⟨e z,by rw [e.symm_apply_apply]; exact hv'⟩

theorem anchor {a b : ℝ} (h : Gap g P l r a b) (hg : Continuous g)
    {W : ℕ → Set ℂ} (hm : Antitone W)
    (hw : (⋂ i, closure (W i)) ⊆ P)
    (hf : ∃ᶠ n in atTop, ∃ t ∈ Ioo a b, g t ∈ W n) :
    ∃ t, (t = a ∨ t = b) ∧ g t ∈ P ∧ ∀ n, g t ∈ closure (W n ∩ (g '' Ioo a b)) := by
  let T := fun i => Icc a b ∩ g ⁻¹' closure (W i ∩ g '' Ioo a b)
  have hc i : IsCompact (T i) := isCompact_Icc.inter_right (isClosed_closure.preimage hg)
  have hn i : (T i).Nonempty := by
    obtain ⟨j,hj,t,ht,ht'⟩ := frequently_atTop.mp hf i
    exact ⟨t,Ioo_subset_Icc_self ht,subset_closure ⟨hm hj ht',mem_image_of_mem g ht⟩⟩
  obtain ⟨t,ht⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T
    (fun i => inter_subset_inter_right _ (preimage_mono (closure_mono
      (inter_subset_inter_left _ (hm (Nat.le_succ i)))))) hn (hc 0) (fun i => (hc i).isClosed)
  have hmem : ∀ n, g t ∈ closure (W n ∩ (g '' Ioo a b)) := fun i => (mem_iInter.mp ht i).2
  have hp := hw (mem_iInter.mpr fun i => closure_mono inter_subset_left (hmem i))
  have hb := (mem_iInter.mp ht 0).1
  refine ⟨t,?_,hp,hmem⟩
  by_contra! hh
  exact h.free _ ⟨lt_of_le_of_ne hb.1 (Ne.symm hh.1),lt_of_le_of_ne hb.2 hh.2⟩ hp

open Complex

def line (d : Bool) (v : ℚ) (t : ℝ) := axis d ((v : ℂ) + (t : ℂ) * I)

lemma line_continuous (d : Bool) (v : ℚ) : Continuous (line d v) :=
  (axis_continuous _).comp (by fun_prop : Continuous (fun t : ℝ => (v : ℂ) + (t : ℂ) * I))

@[simp] lemma line_re (d : Bool) (v : ℚ) (t : ℝ) : (axis d (line d v t)).re = v := by
  simp [line,axis_inverse]

@[simp] lemma line_im (d : Bool) (v : ℚ) (t : ℝ) : (axis d (line d v t)).im = t := by
  simp [line,axis_inverse]

def ticks (P : Set ℂ) :=
  ⋃ (d : Bool) (v : ℚ) (l : ℤ) (r : ℕ),
    ⋃ z ∈ {ab : ℝ × ℝ | Gap (line d v) P l r ab.1 ab.2},
      ({line d v z.1,line d v z.2} : Set ℂ)

lemma ticks_countable (P : Set ℂ) : (ticks P).Countable :=
  countable_iUnion fun d => countable_iUnion fun v => countable_iUnion fun l =>
    countable_iUnion fun r => (countable (line d v) P l r).biUnion fun _ _ =>
      (countable_singleton _).insert _

/-- Choose a pair of fixed strip walls for arbitrarily late connections
whose two marked points remain a positive distance apart. -/
lemma walls {W : ℕ → Set ℂ} {C : Set ℂ} (hc : IsCompact C)
    {δ : ℝ} (hd : 0 < δ)
    (h : ∀ n, ∃ A ⊆ W n ∩ C, IsCompact A ∧ IsPreconnected A ∧
      ∃ x ∈ A, ∃ y ∈ A, δ ≤ dist x y) :
    ∃ (d : Bool) (a b : ℚ), (a : ℝ) < (b : ℝ) ∧
      ∃ᶠ n in atTop, ∃ A ⊆ W n ∩ C, IsCompact A ∧ IsPreconnected A ∧
        ∃ x ∈ A, ∃ y ∈ A, (axis d x).re < (a : ℝ) ∧ (b : ℝ) < (axis d y).re := by
  let D := (C ×ˢ C) ∩ {z : ℂ × ℂ | δ ≤ dist z.1 z.2}
  have hD : IsCompact D := (hc.prod hc).inter_right
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
  let Q := {i : Bool × ℚ × ℚ // (i.2.1 : ℝ) < (i.2.2 : ℝ)}
  let S (i : Q) : Set (ℂ × ℂ) :=
    {z | ((axis i.val.1 z.1).re < (i.val.2.1 : ℝ) ∧
      (i.val.2.2 : ℝ) < (axis i.val.1 z.2).re) ∨
      ((axis i.val.1 z.2).re < (i.val.2.1 : ℝ) ∧
      (i.val.2.2 : ℝ) < (axis i.val.1 z.1).re)}
  have ho (i : Q) : IsOpen (S i) := by
    have hc := continuous_re.comp (axis_continuous i.val.1)
    have ca : Continuous (fun _ : ℂ × ℂ => (i.val.2.1 : ℝ)) := continuous_const
    have cb : Continuous (fun _ : ℂ × ℂ => (i.val.2.2 : ℝ)) := continuous_const
    exact ((isOpen_lt (hc.comp continuous_fst) ca).inter
      (isOpen_lt cb (hc.comp continuous_snd))).union
      ((isOpen_lt (hc.comp continuous_snd) ca).inter
        (isOpen_lt cb (hc.comp continuous_fst)))
  have hsub : D ⊆ ⋃ i, S i := by
    intro z hz
    have hne : z.1 ≠ z.2 := dist_pos.mp (hd.trans_le hz.2)
    have hh : ∃ d : Bool, (axis d z.1).re ≠ (axis d z.2).re := by
      by_contra! hn
      exact hne (Complex.ext (hn false) (by simpa [axis] using hn true))
    obtain ⟨d,hne'⟩ := hh
    rcases lt_or_gt_of_ne hne' with hlt|hlt
    · obtain ⟨a,ha₁,ha₂⟩ := exists_rat_btwn hlt
      obtain ⟨b,hb₁,hb₂⟩ := exists_rat_btwn ha₂
      exact mem_iUnion.mpr ⟨⟨(d,a,b),hb₁⟩,Or.inl ⟨ha₁,hb₂⟩⟩
    · obtain ⟨a,ha₁,ha₂⟩ := exists_rat_btwn hlt
      obtain ⟨b,hb₁,hb₂⟩ := exists_rat_btwn ha₂
      exact mem_iUnion.mpr ⟨⟨(d,a,b),hb₁⟩,Or.inr ⟨ha₁,hb₂⟩⟩
  obtain ⟨s,hs⟩ := hD.elim_finite_subcover S ho hsub
  have hf : ∃ᶠ n in atTop, ∃ i ∈ (s : Set Q), ∃ A ⊆ W n ∩ C, IsCompact A ∧
      IsPreconnected A ∧ ∃ x ∈ A, ∃ y ∈ A, (x,y) ∈ S i := by
    apply Frequently.of_forall
    intro n
    obtain ⟨A,ha,hk,hp,x,hx,y,hy,he⟩ := h n
    obtain ⟨i,hi,hh⟩ := mem_iUnion₂.mp (hs (show (x,y) ∈ D from
      ⟨⟨(ha hx).2,(ha hy).2⟩,he⟩))
    exact ⟨i,hi,A,ha,hk,hp,x,hx,y,hy,hh⟩
  obtain ⟨i,_,hi⟩ := s.finite_toSet.frequently_exists.mp hf
  refine ⟨i.val.1,i.val.2.1,i.val.2.2,i.property,hi.mono ?_⟩
  rintro n ⟨A,ha,hk,hp,x,hx,y,hy,hn|hn⟩
  · exact ⟨A,ha,hk,hp,x,hx,y,hy,hn⟩
  · exact ⟨A,ha,hk,hp,y,hy,x,hx,hn⟩

theorem transverse {W : ℕ → Set ℂ} {C : Set ℂ} (hc : IsCompact C) (hm : Antitone W)
    (hf : Fine P) (hl : ((⋂ n, closure (W n)) ∩ C) ⊆ P)
    (hs : ∀ᶠ n in atTop, Disjoint (W n) P) {δ : ℝ} (hd : 0 < δ)
    (h : ∀ n, ∃ A ⊆ W n ∩ C, IsCompact A ∧ IsPreconnected A ∧
      ∃ x ∈ A, ∃ y ∈ A, δ ≤ dist x y) :
    ∃ (d : Bool) (v : ℚ) (l : ℤ) (r : ℕ) (a b : ℝ),
      Gap (line d v) P l r a b ∧
      ∃ z ∈ ticks P ∩ P, ∀ n, z ∈ closure ((W n ∩ C) ∩ (line d v '' Ioo a b)) := by
  obtain ⟨d,a,b,hab,hw⟩ := walls hc hd h
  obtain ⟨v,hv,hv'⟩ := exists_rat_btwn hab
  have hcon := (continuous_im.comp (axis_continuous d)).continuousOn (s := C)
  obtain ⟨lo,hlo⟩ := hc.bddBelow_image hcon
  obtain ⟨hi,hhi⟩ := hc.bddAbove_image hcon
  obtain ⟨l,hl'⟩ := exists_int_lt lo
  obtain ⟨r,hr'⟩ := exists_nat_gt hi
  have hb (z) (hz : z ∈ C) : (l : ℝ) < (axis d z).im ∧ (axis d z).im < (r : ℝ) :=
    ⟨hl'.trans_le (hlo (mem_image_of_mem _ hz)),(hhi (mem_image_of_mem _ hz)).trans_lt hr'⟩
  obtain ⟨_,hh,_,_,_,hx,_⟩ := h 0
  have hlr : (l : ℝ) ≤ (r : ℝ) := ((hb _ (hh hx).2).1.trans (hb _ (hh hx).2).2).le
  have hmap : MapsTo (line d v) (Icc (l : ℝ) r) (strip d a b) := fun t _ =>
    by simpa [strip] using And.intro hv hv'
  obtain ⟨s⟩ := hf.sections (line_continuous d v) (strip_open d a b) hmap
  have hp : ∃ᶠ n in atTop, ∃ A ⊆ W n ∩ C,
      Separates (strip d a b) P (line d v) l r A := by
    apply (hw.and_eventually hs).mono
    rintro n ⟨⟨A,ha,hk,hp,x,hx,y,hy,hx',hy'⟩,hn⟩
    refine ⟨A,ha,hn.symm.mono_right (ha.trans inter_subset_left),?_,?_,
      strip_blocks hk hp hx hy hx' hy' ?_ ?_⟩
    · intro he
      simpa using (hb _ (ha he).2).1
    · intro he
      simpa using (hb _ (ha he).2).2
    · intro t ht
      simpa using (hb _ (ha ht).2).1
    · intro t ht
      simpa using (hb _ (ha ht).2).2
  obtain ⟨x,y,hg,hh'⟩ := s.find_gap (line_continuous d v) hmap hlr hp
  have he : (⋂ n, closure (W n ∩ C)) ⊆ P := by
    intro z hz
    exact hl ⟨mem_iInter.mpr fun i => closure_mono inter_subset_left (mem_iInter.mp hz i),
      closure_minimal inter_subset_right hc.isClosed (mem_iInter.mp hz 0)⟩
  obtain ⟨t,ht,hm',ha⟩ := anchor hg (line_continuous d v)
    (fun _ _ h => inter_subset_inter_left _ (hm h)) he hh'
  refine ⟨d,v,l,r,x,y,hg,line d v t,⟨?_,hm'⟩,ha⟩
  exact mem_iUnion.mpr ⟨d,mem_iUnion.mpr ⟨v,mem_iUnion.mpr ⟨l,mem_iUnion.mpr
    ⟨r,mem_iUnion₂.mpr ⟨(x,y),hg,by rcases ht with rfl|rfl <;> simp⟩⟩⟩⟩⟩

end Transverse
namespace Network
open Panel Transverse

variable {E K B : Set ℂ} {R : Network E}

def Linked (R : Network E) :=
  ∀ {O : Set ℂ}, IsOpen O → ∀ {x u v : ℂ},
    u ∈ R.band O x → v ∈ R.band O x → v ∈ links (R.band O x) u

namespace Layer

variable (L : R.Layer K B)

def wing (i : ℕ) := R.band (region (L.site i)) (L.a i)

theorem limit : (⋂ i, closure (L.wing i)) = L.J := by
  refine Subset.antisymm ?_ (subset_iInter L.adhere)
  intro z hz
  by_contra hn
  obtain ⟨O,ho,hj,hc⟩ := normal_exists_closure_subset L.compact.isClosed
    (isOpen_compl_singleton (x := z)) fun _ h h' => hn ((mem_singleton_iff.mp h') ▸ h)
  obtain ⟨i,hi⟩ := L.approx O ho hj
  have hs : L.wing i ⊆ O := fun _ h => hi (R.sub h).2
  exact hc (closure_mono hs (mem_iInter.mp hz i)) (mem_singleton _)

lemma local_links (hr : R.Linked) {x y : ℂ} {r : ℝ} (hp : 0 < r)
    (hx : x ∈ L.J) (hy : y ∈ L.J) (hfar : y ∉ closedBall x r) (n : ℕ) :
    ∃ A ⊆ L.wing n ∩ closedBall x r, IsCompact A ∧ IsPreconnected A ∧
      ∃ u ∈ A, ∃ v ∈ A, r/2 ≤ dist u v := by
  obtain ⟨u,hu,hu'⟩ := mem_closure_iff.mp (L.adhere n hx) (ball x (r/2))
    isOpen_ball (mem_ball_self (by positivity))
  obtain ⟨w,hw,hw'⟩ := mem_closure_iff.mp (L.adhere n hy) (closedBall x r)ᶜ
    isClosed_closedBall.isOpen_compl hfar
  obtain ⟨D,hk,hc,huD,hs,hwD⟩ := hr (region_open _) hu' hw'
  have hcover : D ⊆ closedBall x r ∪ (ball x r)ᶜ := fun _ _ =>
    or_iff_not_imp_right.mpr fun e => ball_subset_closedBall (not_not.mp e)
  obtain ⟨v,⟨A,ha,ha',huA,hA,hv⟩,hv'⟩ := Links.first isClosed_closedBall
    isOpen_ball.isClosed_compl hk hcover hc
    ⟨huD,fun h => h (ball_subset_ball (by linarith : r/2 ≤ r) hu)⟩
    ⟨w,hwD,fun h => hw (ball_subset_closedBall h)⟩
  refine ⟨A,hA.trans (inter_subset_inter_left _ hs),ha,ha',u,huA,v,hv,?_⟩
  have hlo : r ≤ dist v x := not_lt.mp hv'
  have hup : dist u x < r/2 := hu
  linarith [dist_triangle v u x,dist_comm v u]

/-- A point on a fixed countable family of lines, with an entire gap
along the line witnessing approach by every band. -/
def marked (z : ℂ) : Prop :=
  ∃ (j : ℕ) (d : Bool) (v : ℚ) (l : ℤ) (r : ℕ) (a b : ℝ),
    Gap (line d v) (R.patch j) l r a b ∧ z ∈ ticks (R.patch j) ∩ R.patch j ∧
      ∀ n, z ∈ closure (L.wing n ∩ (line d v '' Ioo a b))

lemma marked_countable : {z | L.marked z}.Countable := by
  refine (countable_iUnion fun j => ticks_countable (R.patch j)).mono ?_
  rintro z ⟨j,_,_,_,_,_,_,_,hz,_⟩
  exact mem_iUnion.mpr ⟨j,hz.1⟩

theorem marked_dense (he : K ⊆ E) (hf : ∀ j, Fine (R.patch j)) (hr : R.Linked)
    (hne : L.J.Nontrivial) : closure {z | L.marked z} = L.J := by
  refine Subset.antisymm (closure_minimal ?_ L.compact.isClosed) ?_
  · rintro z ⟨_,_,_,_,_,_,_,_,_,hz⟩
    rw [← L.limit]
    exact mem_iInter.mpr fun i => closure_mono inter_subset_left (hz i)
  intro x hx
  apply mem_closure_iff.mpr
  intro U ho hxU
  let D := closure (L.J ∩ U)
  have hd : D ⊆ L.J := closure_minimal inter_subset_left L.compact.isClosed
  have hdk : IsCompact D := L.compact.of_isClosed_subset isClosed_closure hd
  obtain ⟨j,i,⟨z,hz,hz'⟩,hsub⟩ := interior_cell ((hd.trans L.sub).trans he) hdk
    ⟨x,subset_closure ⟨hx,hxU⟩⟩ R
  obtain ⟨w,hw,hw',hw''⟩ := mem_closure_iff.mp hz _ (cell_open i) hz'
  obtain ⟨y,hy,hy'⟩ := hne.exists_ne w
  have hwo : w ∈ U ∩ cell i ∩ ({y} : Set ℂ)ᶜ := ⟨⟨hw'',hw⟩,Ne.symm hy'⟩
  obtain ⟨r,hp,hs⟩ := nhds_basis_closedBall.mem_iff.mp
    (((ho.inter (cell_open i)).inter isOpen_compl_singleton).mem_nhds hwo)
  have hfar : y ∉ closedBall w r := fun h => (hs h).2 (mem_singleton _)
  have hnear : ((⋂ n, closure (L.wing n)) ∩ closedBall w r) ⊆ R.patch j := by
    rw [L.limit]
    exact fun _ h => hsub ⟨subset_closure ⟨h.1,(hs h.2).1.1⟩,(hs h.2).1.2⟩
  have hmiss : ∀ᶠ n in atTop, Disjoint (L.wing n) (R.patch j) :=
    (eventually_ge_atTop (j+1)).mono fun _ hn => (L.escape j).mono_left (L.chain hn)
  obtain ⟨d,v,l,r',a,b,hg,t,ht,hg'⟩ := transverse (isCompact_closedBall w r) L.chain
    (hf j) hnear hmiss (by positivity : 0 < r/2) (L.local_links hr hp hw' hy hfar)
  have ht' : t ∈ closedBall w r :=
    closure_minimal (inter_subset_left.trans inter_subset_right) isClosed_closedBall (hg' 0)
  exact ⟨t,(hs ht').1.1,j,d,v,l,r',a,b,hg,ht,fun n =>
    closure_mono (inter_subset_inter_left _ inter_subset_left) (hg' n)⟩

end Layer
end Network

end Conjectures.BrownianBuriedPoints.MarkedClosureAux
end
end

section
/-!
# A logarithm outside a joining continuum

A continuous branch of the logarithm of (z-a)/(z-b) exists off a compact
continuum joining a and b. We transport the logarithm between nearby points
by taking a small logarithm of their ratio relative to the *whole* continuum.
The difference of its two endpoint values is independent of the chosen lift.
-/

open Set Filter Metric Complex Topology TopologicalSpace
noncomputable section
namespace Conjectures.BrownianBuriedPoints.MarkedClosureAux
open IntersectionAux

namespace Branch

variable {K : Set ℂ} {z w u a b p : ℂ} {f g : ℂ → ℂ}

structure Shift (K : Set ℂ) (z w : ℂ) (f : ℂ → ℂ) : Prop where
  src : z ∉ K
  dst : w ∉ K
  cont : ContinuousOn f K
  val : ∀ x ∈ K, exp (f x) = (w-x)/(z-x)

lemma sub_ne (hz : z ∉ K) (ha : a ∈ K) : z - a ≠ 0 :=
  sub_ne_zero.mpr fun h => hz (h ▸ ha)

namespace Shift

lemma self (hz : z ∉ K) : Shift K z z (fun _ => 0) := by
  exact ⟨hz,hz,continuousOn_const,fun x hx => by rw [exp_zero,div_self (sub_ne hz hx)]⟩

lemma symm (h : Shift K z w f) : Shift K w z (fun x => - f x) := by
  exact ⟨h.dst,h.src,h.cont.neg,fun x hx => by rw [exp_neg,h.val x hx,inv_div]⟩

lemma comp (h : Shift K z w f) (j : Shift K w u g) :
    Shift K z u (fun x => f x + g x) := by
  refine ⟨h.src,j.dst,h.cont.add j.cont,fun x hx => ?_⟩
  rw [exp_add,h.val x hx,j.val x hx,mul_comm,div_mul_div_cancel₀ (sub_ne h.dst hx)]

lemma change (h : Shift K z w f) (h' : Shift K z w g) (hc : IsPreconnected K)
    (ha : a ∈ K) (hb : b ∈ K) : f a - f b = g a - g b := by
  have he := log_comparison hc h.cont h'.cont (fun x hx => (h.val x hx).trans (h'.val x hx).symm)
    ha hb
  rw [show f a = g a + (f b - g b) by rw [← he]; abel]
  abel

end Shift

lemma local_ratio (hk : IsCompact K) (hz : z ∉ K) :
    ∀ᶠ w in 𝓝 z, Shift K z w (fun x => log ((w-x)/(z-x))) := by
  obtain ⟨r,hr,hsub⟩ := isOpen_iff.mp hk.isClosed.isOpen_compl z hz
  filter_upwards [ball_mem_nhds z hr] with w hw
  have hwe : w ∉ K := hsub hw
  refine ⟨hz,hwe,?_,fun x hx => exp_log (div_ne_zero (sub_ne hwe hx) (sub_ne hz hx))⟩
  have hr' : ContinuousOn (fun x => (w-x)/(z-x)) K := by
    fun_prop (disch := exact fun _ hx => sub_ne hz hx)
  apply hr'.clog
  intro x hx
  have hz' := sub_ne hz hx
  have hle : r ≤ dist x z := not_lt.mp fun e => hsub e hx
  rw [dist_comm,dist_eq_norm] at hle
  rw [mem_ball,dist_eq_norm] at hw
  apply ball_one_subset_slitPlane
  rw [mem_ball,dist_eq_norm,div_sub_one hz',sub_sub_sub_cancel_right,norm_div]
  exact (div_lt_one (norm_pos_iff.mpr hz')).mpr (hw.trans_le hle)

def sources (K : Set ℂ) (z : ℂ) : Set ℂ := {w | ∃ g, Shift K w z g}

lemma sources_eq (h : Shift K z w f) : sources K z = sources K w := by
  refine Subset.antisymm ?_ ?_
  · rintro v ⟨g,hg⟩
    exact ⟨_,hg.comp h⟩
  · rintro v ⟨g,hg⟩
    exact ⟨_,hg.comp h.symm⟩

lemma small_change (hz : z ≠ a) :
    ContinuousAt (fun w : ℂ => log ((w-a)/(z-a))) z := by
  have hd := sub_ne_zero.mpr hz
  have h : ContinuousAt (fun w : ℂ => (w-a)/(z-a)) z :=
    ((continuous_id.sub continuous_const).div_const _).continuousAt
  exact h.clog (by rw [div_self hd]; exact one_mem_slitPlane)

structure On (U : Set ℂ) (a b : ℂ) (f : ℂ → ℂ) : Prop where
  cont : ContinuousOn f U
  val : ∀ z ∈ U, exp (f z) = (z-a)/(z-b)

theorem exists_outside (hk : IsCompact K) (hc : IsPreconnected K)
    (ha : a ∈ K) (hb : b ∈ K) : ∃ L, On Kᶜ a b L := by
  classical
  let d (s : Set ℂ) := if hs : s.Nonempty then hs.choose else 0
  let v z := d (sources K z)
  have base : ∀ z ∈ Kᶜ, ∃ f, Shift K (v z) z f := by
    intro z hz
    have hs : (sources K z).Nonempty := ⟨z,_,Shift.self hz⟩
    simpa only [v,d,dite_eq_left hs] using
      (show ∃ f, Shift K hs.choose z f from hs.choose_spec)
  choose! F hF using base
  let L z := log ((v z-a)/(v z-b)) + (F z a - F z b)
  refine ⟨L,hk.isClosed.isOpen_compl.continuousOn_iff.mpr ?_,?_⟩
  · intro z hz
    have h := hF z hz
    have hca := small_change (show z ≠ a from fun e => hz (e ▸ ha))
    have hcb := small_change (show z ≠ b from fun e => hz (e ▸ hb))
    apply (continuousAt_const (y := L z) |>.add (hca.sub hcb)).congr
    filter_upwards [local_ratio hk hz] with w e
    have hv : v z = v w := congrArg d (sources_eq e)
    have he : Shift K (v z) w (F w) := by rw [hv]; exact hF w e.dst
    have hu := (h.comp e).change he hc ha hb
    dsimp [L] at hu ⊢
    rw [← hu,← hv]
    abel
  · intro z hz
    have h := hF z hz
    have hn := sub_ne h.src ha
    have hm := sub_ne h.src hb
    have ht := sub_ne h.dst hb
    dsimp [L]
    rw [exp_add,exp_log (div_ne_zero hn hm),exp_sub,h.val _ ha,h.val _ hb]
    field_simp

lemma degree_one {T : Set ℂ} (ht : IsCompact T) (h : Continuous g)
    (hne : ∀ z, g z ≠ 0) (he : ∀ z ∉ T, g z = z-a) : False := by
  have : ContractibleSpace (univ : Set ℂ) :=
    (convex_univ (𝕜 := ℝ) (E := ℂ)).contractibleSpace univ_nonempty
  obtain ⟨L,hL,hl⟩ := exists_continuousOn_eqOn_exp_comp
    (show IsSimplyConnected (univ : Set ℂ) from inferInstanceAs (SimplyConnectedSpace (univ : Set ℂ)))
    isOpen_univ h.continuousOn (by rintro ⟨x,_,hx⟩; exact hne x hx)
  obtain ⟨R,hR⟩ := ht.isBounded.subset_ball a
  let r := max 1 R
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let c : ℂ := 2 * (Real.pi : ℂ) * I
  let path (t : ℝ) := a + (r : ℂ) * exp (t*c)
  have hp : Continuous path := continuous_const.add (continuous_const.mul (continuous_ofReal.mul continuous_const).cexp)
  have hev : ∀ t ∈ (univ : Set ℝ), exp (L (path t)) = exp (log r + t*c) := by
    intro t _
    have ho : path t ∉ T := by
      intro hx
      have hh := hR hx
      rw [mem_ball,dist_eq_norm] at hh
      dsimp [path,c] at hh
      rw [add_sub_cancel_left,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos hr,
        norm_exp] at hh
      have hx' : ((t : ℂ) * (2 * (Real.pi : ℂ) * I)).re = 0 := by simp
      rw [hx',Real.exp_zero,mul_one] at hh
      exact not_lt.mpr (le_max_right 1 R) hh
    change (exp ∘ L) (path t) = _
    rw [hl (mem_univ _),he _ ho,exp_add,exp_log (ofReal_ne_zero.mpr hr.ne')]
    exact add_sub_cancel_left _ _
  have hcmp := log_comparison isPreconnected_univ
    ((continuousOn_univ.mp hL).comp hp).continuousOn
    (g := fun t : ℝ => log r + t*c) (by fun_prop) hev (mem_univ 0) (mem_univ 1)
  have hpe : path 1 = path 0 := by simp [path,c,exp_two_pi_mul_I]
  simp only [Function.comp_apply,hpe,ofReal_one,ofReal_zero,zero_mul,one_mul] at hcmp
  have hn : c ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num)
    (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  exact hn (add_left_cancel (sub_right_inj.mp hcmp.symm))

lemma no_split {A B : Set ℂ} (ha : a ∈ A) (hb : b ∈ B)
    (hA : IsCompact A) (hB : IsClosed B) (hd : Disjoint A B)
    (h : On (A ∪ B)ᶜ a b f) : False := by
  classical
  obtain ⟨S,hS,has,hs⟩ := exists_compact_between hA hB.isOpen_compl
    (show A ⊆ Bᶜ from fun _ hx => disjoint_left.mp hd hx)
  obtain ⟨U,V,hu,hv,hsu,hbv,hd'⟩ := normal_separation hS.isClosed hB (disjoint_left.mpr
    fun _ hx => hs hx)
  obtain ⟨t,ht,h1,hts,_⟩ := exists_continuous_one_zero_of_isCompact hS
    (isClosed_closure (s := V)) (disjoint_left.mpr fun _ hx hx' => disjoint_left.mp hd'
      (hsu hx) (by
        obtain ⟨z,hz,hz'⟩ := mem_closure_iff.mp hx' U hu (hsu hx)
        exact False.elim (disjoint_left.mp hd' hz hz')))
  let g (z : ℂ) := if z ∈ S then z-b else (z-a)*exp (-(t z : ℂ) * f z)
  have h0 (z : ℂ) (hz : z ∉ S) : g z = (z-a)*exp (-(t z : ℂ) * f z) := ite_eq_right hz
  have h2 (z : ℂ) (hz : z ∈ V) : g z = z-a := by
    have hn : z ∉ S := fun e => disjoint_left.mp hd' (hsu e) hz
    have hvz : t z = 0 := h1 (subset_closure hz)
    rw [h0 z hn,hvz]
    simp
  have hmid {z} (hz : z ∈ (A ∪ B)ᶜ) : g z = (z-a)*exp (-(t z : ℂ) * f z) := by
    by_cases hzs : z ∈ S
    · have hne : z-a ≠ 0 := sub_ne (fun e => hz (Or.inl e)) ha
      have ht' : t z = 1 := ht hzs
      dsimp [g]
      rw [ite_eq_left hzs,ht',ofReal_one,neg_one_mul,exp_neg,h.val _ hz,inv_div]
      exact (mul_div_cancel₀ _ hne).symm
    exact h0 z hzs
  have hc : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hza : z ∈ A
    · apply (show ContinuousAt (fun z => z - b) z by fun_prop).congr
      filter_upwards [mem_interior_iff_mem_nhds.mp (has hza)] with w hw
      exact (ite_eq_left hw : g w = w-b).symm
    by_cases hzb : z ∈ B
    · apply (show ContinuousAt (fun z => z - a) z by fun_prop).congr
      filter_upwards [hv.mem_nhds (hbv hzb)] with w hw
      exact (h2 w hw).symm
    have hz : z ∈ (A ∪ B)ᶜ := fun h' => h'.elim hza hzb
    have hO := (hA.isClosed.union hB).isOpen_compl
    have hf := hO.continuousOn_iff.mp h.cont hz
    apply (show ContinuousAt (fun z => (z-a)*exp (-(t z : ℂ) * f z)) z by fun_prop).congr
    filter_upwards [hO.mem_nhds hz] with w hw
    exact (hmid hw).symm
  apply degree_one (a := a) (hS.union hts) hc
  · intro z
    by_cases hz : z ∈ S
    · rw [show g z = z-b from ite_eq_left hz]
      exact sub_ne (hs hz) hb
    rw [h0 z hz]
    exact mul_ne_zero (sub_ne hz (interior_subset (has ha))) (exp_ne_zero _)
  · intro z hz
    have hm : t z = 0 := by
      by_contra hn
      exact hz (Or.inr (subset_closure (show z ∈ Function.support (t : ℂ → ℝ) from hn)))
    rw [h0 z (fun e => hz (Or.inl e)),hm]
    simp

lemma On.mono {U V : Set ℂ} (h : On U a b f) (h' : V ⊆ U) : On V a b f :=
  ⟨h.cont.mono h',fun z hz => h.val z (h' hz)⟩

lemma On.normalize {U : Set ℂ} (h : On U a b f) (hp : p ∈ U) :
    ∃ g, On U a b g ∧ g p = log ((p-a)/(p-b)) := by
  let c := log ((p-a)/(p-b))
  have ht : (p-a)/(p-b) ≠ 0 := (h.val p hp) ▸ exp_ne_zero _
  refine ⟨fun z => f z - f p + c,⟨(h.cont.sub continuousOn_const).add continuousOn_const,?_⟩,by
    simp [c]⟩
  intro x hx
  dsimp [c]
  rw [exp_add,exp_sub,h.val _ hx,h.val _ hp,exp_log ht,div_mul_cancel₀ _ ht]

theorem recover (hk : IsCompact K) (ha : a ∈ K) (hb : b ∈ K)
    (h : On Kᶜ a b f) : b ∈ links K a := by
  have hm : b ∈ fiber K a := by
    intro R hRa
    by_contra hn
    obtain ⟨U,hu,he⟩ := R.relOpen
    have hb' : b ∈ K \ U := ⟨hb,fun e => hn (subset_closure (he ▸
      (show b ∈ K ∩ U from ⟨hb,e⟩)))⟩
    have hs := closure_minimal R.sub hk.isClosed
    have hd : Disjoint (closure R.carrier) (K \ U) := by
      refine disjoint_left.mpr fun z hz hz' => ?_
      exact hz'.2 (show z ∈ K ∩ U from he.symm ▸ R.relClosed ⟨hz,hz'.1⟩).2
    have hall : K ⊆ closure R.carrier ∪ K \ U := by
      intro z hz
      by_cases hzu : z ∈ U
      · exact Or.inl (subset_closure (he ▸ (show z ∈ K ∩ U from ⟨hz,hzu⟩)))
      exact Or.inr ⟨hz,hzu⟩
    exact no_split (subset_closure hRa) hb' (hk.of_isClosed_subset isClosed_closure hs)
      (hk.isClosed.sdiff hu) hd (h.mono (compl_subset_compl.mpr hall))
  exact ⟨fiber K a,Fiber.compact ha hk.closure,(Fiber.connected hk.closure ha).isPreconnected,
    Fiber.self _ _,(Fiber.sub ha).trans hk.isClosed.closure_eq.le,hm⟩

end Branch
end Conjectures.BrownianBuriedPoints.MarkedClosureAux
end

section
/-! # Three compact connections and their obstacles

Three continua join a to b. Each misses the obstacles belonging to the
other two, and the obstacles are connected and share a point. One can
join a to b in the union while missing all three obstacles.
-/

open Set Metric Filter Topology TopologicalSpace Complex
noncomputable section
namespace Conjectures.BrownianBuriedPoints.MarkedClosureAux
open IntersectionAux

namespace Branch

variable {A B C U V W K D E F : Set ℂ} {a b p x : ℂ} {f g h : ℂ → ℂ}

/-- With equal arguments take the common value, with three different
values keep the first. Agreement of two lifts is a locally constant test. -/
def vote (f g h : ℂ → ℂ) (x : ℂ) : ℂ := if g x = h x then g x else f x

lemma On.local_eq (hf : On U a b f) (hg : On V a b g)
    (hu : IsOpen U) (hv : IsOpen V) (hx : x ∈ U) (hx' : x ∈ V) :
    ∀ᶠ z in 𝓝 x, (f z = g z ↔ f x = g x) := by
  obtain ⟨r,hr,hs⟩ := isOpen_iff.mp (hu.inter hv) x ⟨hx,hx'⟩
  filter_upwards [ball_mem_nhds x hr] with z hz
  have hu' := hs.trans inter_subset_left
  have hv' := hs.trans inter_subset_right
  have he := log_comparison (convex_ball x r).isPreconnected (hf.cont.mono hu') (hg.cont.mono hv')
    (fun w hw => (hf.val _ (hu' hw)).trans (hg.val _ (hv' hw)).symm) hz (mem_ball_self hr)
  exact (sub_eq_zero (a := f z) (b := g z)).symm.trans (by rw [he,sub_eq_zero])

lemma vote_on (hf : On U a b f) (hg : On V a b g) (hh : On W a b h)
    (hu : IsOpen U) (hv : IsOpen V) (hw : IsOpen W) :
    On (U ∩ V ∩ W) a b (vote f g h) := by
  refine ⟨((hu.inter hv).inter hw).continuousOn_iff.mpr ?_,?_⟩
  · rintro x ⟨⟨hx,hx'⟩,hx''⟩
    by_cases he : g x = h x
    · apply (hv.continuousOn_iff.mp hg.cont hx').congr
      filter_upwards [hg.local_eq hh hv hw hx' hx''] with z hz
      exact (ite_eq_left (hz.mpr he)).symm
    · apply (hu.continuousOn_iff.mp hf.cont hx).congr
      filter_upwards [hg.local_eq hh hv hw hx' hx''] with z hz
      exact (ite_eq_right (mt hz.mp he)).symm
  rintro x ⟨⟨hx,hx'⟩,_⟩
  unfold vote
  split
  · exact hg.val _ hx'
  · exact hf.val _ hx

lemma On.agree (hf : On U a b f) (hg : On V a b g) (hp : p ∈ D)
    (hc : IsPreconnected D) (hd : D ⊆ U) (hd' : D ⊆ V) (hfg : f p = g p) :
    EqOn f g D := by
  intro z hz
  have e := log_comparison hc (hf.cont.mono hd) (hg.cont.mono hd')
    (fun w hw => (hf.val _ (hd hw)).trans (hg.val _ (hd' hw)).symm) hz hp
  rw [hfg,sub_self] at e
  exact sub_eq_zero.mp e

lemma On.majority {j : ℂ → ℂ} (hf : On U a b f) (hg : On V a b g)
    (hu : IsOpen U) (hv : IsOpen V) (hp : p ∈ D)
    (hc : IsPreconnected D) (hd : D ⊆ U) (hd' : D ⊆ V) (hfg : f p = g p)
    (hv' : ∀ z, f z = g z → j z = f z) :
    ∃ O, IsOpen O ∧ D ⊆ O ∧ O ⊆ U ∩ V ∧ On O a b j := by
  let O := interior {z | f z = g z} ∩ (U ∩ V)
  have hD : D ⊆ O := by
    intro z hz
    refine ⟨mem_interior_iff_mem_nhds.mpr ?_,hd hz,hd' hz⟩
    filter_upwards [hf.local_eq hg hu hv (hd hz) (hd' hz)] with w hw
    exact hw.mpr (hf.agree hg hp hc hd hd' hfg hz)
  have hs : O ⊆ U := inter_subset_right.trans inter_subset_left
  have he : EqOn j f O := fun z hz => hv' z (interior_subset hz.1)
  exact ⟨O,isOpen_interior.inter (hu.inter hv),hD,inter_subset_right,
    (hf.cont.mono hs).congr he,fun z hz => by rw [he hz]; exact hf.val z (hs hz)⟩

lemma On.glue (hf : On U a b f) (hg : On V a b f) (hu : IsOpen U) (hv : IsOpen V) :
    On (U ∪ V) a b f := by
  refine ⟨(hu.union hv).continuousOn_iff.mpr ?_,fun z hz => hz.elim (hf.val _) (hg.val _)⟩
  intro x hx
  exact hx.elim (fun e => hu.continuousOn_iff.mp hf.cont e)
    (fun e => hv.continuousOn_iff.mp hg.cont e)

structure Bridge (K : Set ℂ) (a b : ℂ) : Prop where
  compact : IsCompact K
  connected : IsPreconnected K
  source : a ∈ K
  target : b ∈ K

theorem combine (hA : Bridge A a b) (hB : Bridge B a b) (hC : Bridge C a b)
    (hd : IsPreconnected D) (he : IsPreconnected E) (hf : IsPreconnected F)
    (hp : p ∈ D) (hp' : p ∈ E) (hp'' : p ∈ F)
    (hDB : Disjoint D B) (hDC : Disjoint D C)
    (hEA : Disjoint E A) (hEC : Disjoint E C)
    (hFA : Disjoint F A) (hFB : Disjoint F B) :
    b ∈ links ((A ∪ B ∪ C) \ (D ∪ E ∪ F)) a := by
  have ha := hA.compact.isClosed.isOpen_compl
  have hb := hB.compact.isClosed.isOpen_compl
  have hc := hC.compact.isClosed.isOpen_compl
  have hdB : D ⊆ Bᶜ := fun _ hx => disjoint_left.mp hDB hx
  have hdC : D ⊆ Cᶜ := fun _ hx => disjoint_left.mp hDC hx
  have heA : E ⊆ Aᶜ := fun _ hx => disjoint_left.mp hEA hx
  have heC : E ⊆ Cᶜ := fun _ hx => disjoint_left.mp hEC hx
  have hfA : F ⊆ Aᶜ := fun _ hx => disjoint_left.mp hFA hx
  have hfB : F ⊆ Bᶜ := fun _ hx => disjoint_left.mp hFB hx
  obtain ⟨f,h1⟩ := exists_outside hA.compact hA.connected hA.source hA.target
  obtain ⟨g,h2⟩ := exists_outside hB.compact hB.connected hB.source hB.target
  obtain ⟨h,h3⟩ := exists_outside hC.compact hC.connected hC.source hC.target
  obtain ⟨f',h1',hf'⟩ := h1.normalize (heA hp')
  obtain ⟨g',h2',hg'⟩ := h2.normalize (hdB hp)
  obtain ⟨h',h3',hh'⟩ := h3.normalize (hdC hp)
  let j := vote f' g' h'
  obtain ⟨O,ho,hdo,hO,hOj⟩ := h2'.majority (j := j) h3' hb hc hp hd hdB hdC
    (hg'.trans hh'.symm) (fun _ hx => ite_eq_left hx)
  obtain ⟨P,hop,hep,hP,hPj⟩ := h1'.majority (j := j) h3' ha hc hp' he heA heC
    (hf'.trans hh'.symm) (by intro z hz; unfold j vote; split <;> grind)
  obtain ⟨Q,hoq,hfq,hQ,hQj⟩ := h1'.majority (j := j) h2' ha hb hp'' hf hfA hfB
    (hf'.trans hg'.symm) (by intro z hz; unfold j vote; split <;> grind)
  let G := O ∪ P ∪ Q
  have hgo : IsOpen G := (ho.union hop).union hoq
  have hj : On G a b j := (hOj.glue hPj ho hop).glue hQj (ho.union hop) hoq
  let S := (A ∪ B ∪ C) \ G
  have hS : IsCompact S := ((hA.compact.union hB.compact).union hC.compact).diff hgo
  have hx : ∀ z ∈ A ∩ B, z ∈ S := by
    rintro z ⟨hzA,hzB⟩
    refine ⟨Or.inl (Or.inl hzA),?_⟩
    rintro ((e|e)|e)
    · exact (hO e).1 hzB
    · exact (hP e).1 hzA
    · exact (hQ e).1 hzA
  have hl : On Sᶜ a b j := by
    have h' := (vote_on h1' h2' h3' ha hb hc).glue hj ((ha.inter hb).inter hc) hgo
    apply h'.mono
    intro z hz
    change z ∉ (A ∪ B ∪ C) \ G at hz
    simp only [Set.mem_sdiff,mem_union,mem_inter_iff,mem_compl_iff] at hz ⊢
    by_cases hG : z ∈ G <;> tauto
  exact Links.mono (sdiff_subset_sdiff Subset.rfl
    (union_subset_union (union_subset_union hdo hep) hfq))
    (recover hS (hx a ⟨hA.source,hB.source⟩) (hx b ⟨hA.target,hB.target⟩) hl)

end Branch
end Conjectures.BrownianBuriedPoints.MarkedClosureAux
end

section
/-!
# Approaches to a marked point

Consider three nested sequences of connected sets, approaching a point
through the same short transverse interval. Suppose their compact limits
avoid the common ambient class. One of the three limits lies in the union of the other two.
-/

open Set Metric Filter Topology TopologicalSpace
noncomputable section
namespace Conjectures.BrownianBuriedPoints.MarkedClosureAux
open Branch

def Joined (A : Set ℂ) : Prop := ∀ x ∈ A, A ⊆ links A x

namespace Triple

abbrev Idx := Fin 3

variable {S H L : Set ℂ} {x y p : ℂ}

lemma Joined_link (hs : Joined S) (hx : x ∈ S) (hy : y ∈ S) :
    ∃ A ⊆ S, Bridge A x y := by
  obtain ⟨A,hk,hc,h1,h2,h3⟩ := hs _ hx hy
  exact ⟨A,h2,hk,hc,h1,h3⟩

lemma two (A B : Set ℂ) (a b c : ℂ) (ha : Bridge A a b) (hb : Bridge B b c) :
    Bridge (A ∪ B) a c :=
  ⟨ha.compact.union hb.compact,ha.connected.union b ha.target hb.source hb.connected,
    Or.inl ha.source,Or.inr hb.target⟩

lemma far (hy : y ∉ S) (hc : IsClosed S) :
    ∃ r : ℝ, 0 < r ∧ Disjoint (closedBall y r) S := by
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp
    (hc.isOpen_compl.mem_nhds (show y ∈ Sᶜ from hy))
  exact ⟨r,hr,disjoint_left.mpr fun _ h => hs h⟩

lemma tied (hs : Joined S) (x : Idx → ℂ) (hx : ∀ i, x i ∈ S) :
    ∃ H ⊆ S, IsCompact H ∧ IsPreconnected H ∧ ∀ i, x i ∈ H := by
  choose A ha hk using fun i => Joined_link hs (hx 0) (hx i)
  exact ⟨⋃ i, A i,iUnion_subset ha,isCompact_iUnion (fun i => (hk i).compact),
    isPreconnected_iUnion ⟨x 0,mem_iInter.mpr fun i => (hk i).source⟩
      (fun i => (hk i).connected),fun i => mem_iUnion.mpr ⟨i,(hk i).target⟩⟩

lemma block (A D : Idx → Set ℂ) (ha : ∀ i, Bridge (A i) x y)
    (hd : ∀ i, IsPreconnected (D i)) (hp : ∀ i, p ∈ D i)
    (hne : ∀ i j, i ≠ j → Disjoint (D i) (A j))
    (hh : IsClosed H) (hl : IsClosed L) (hx : x ∈ H) (hy : y ∈ L)
    (hdis : Disjoint H L) (hsub : ∀ i, A i ⊆ H ∪ L ∪ D i) : False := by
  obtain ⟨K,_,hc,hx',hs,hy'⟩ := combine (ha 0) (ha 1) (ha 2)
    (hd 0) (hd 1) (hd 2) (hp 0) (hp 1) (hp 2)
    (hne 0 1 (by decide)) (hne 0 2 (by decide)) (hne 1 0 (by decide))
    (hne 1 2 (by decide)) (hne 2 0 (by decide)) (hne 2 1 (by decide))
  have hkl : K ⊆ H ∪ L := by
    intro z hz
    obtain ⟨((e|e)|e),h⟩ := hs hz
    · exact (hsub 0 e).resolve_right fun f => h (Or.inl (Or.inl f))
    · exact (hsub 1 e).resolve_right fun f => h (Or.inl (Or.inr f))
    · exact (hsub 2 e).resolve_right fun f => h (Or.inr f)
  obtain ⟨_,_,hu,hv⟩ := isPreconnected_closed_iff.mp hc H L hh hl hkl ⟨x,hx',hx⟩ ⟨y,hy',hy⟩
  exact disjoint_left.mp hdis hu hv

variable {I : Set ℂ}

structure Row (D : Idx → Set ℂ) where
  pin : ℂ
  leg : Idx → Set ℂ
  compact : ∀ i, IsCompact (leg i)
  connected : ∀ i, IsPreconnected (leg i)
  start : ∀ i, pin ∈ leg i
  finish : ∀ i, (leg i ∩ D i).Nonempty
  clear : ∀ i j, i ≠ j → Disjoint (leg i) (D j)

variable {D : Idx → Set ℂ}

namespace Row

variable (r : Row D)

def body := ⋃ i, r.leg i

lemma part (i) : r.leg i ⊆ r.body := subset_iUnion _ i

lemma closed : IsClosed r.body :=
  (isCompact_iUnion fun i => r.compact i).isClosed

lemma pin_free (i) : r.pin ∉ D i := by
  obtain ⟨j,hj⟩ := exists_ne i
  exact disjoint_left.mp (r.clear j i hj) (r.start j)

def trace (i) := links (r.leg i \ D i) r.pin

lemma tip (i) : r.pin ∈ r.trace i := Links.self ⟨r.start i,r.pin_free i⟩

lemma conn (i) : IsConnected (r.trace i) := Links.connected ⟨r.start i,r.pin_free i⟩

lemma inc (i) : closure (r.trace i) ⊆ r.leg i :=
  closure_minimal (Links.sub.trans sdiff_subset) (r.compact i).isClosed

lemma reaches (i) (hd : IsCompact (D i)) : (closure (r.trace i) ∩ D i).Nonempty :=
  Passage.bump (r.compact i) ⟨⟨_,r.start i⟩,r.connected i⟩ hd.isClosed
    ⟨r.start i,r.pin_free i⟩ (r.finish i)

def inner (i) := closure (r.trace i) \ D i

lemma center (i) : r.pin ∈ r.inner i := ⟨subset_closure (r.tip i),r.pin_free i⟩

lemma inner_conn (i) : IsPreconnected (r.inner i) :=
  (r.conn i).isPreconnected.subset_closure
    (fun _ hx => ⟨subset_closure hx,(Links.sub hx).2⟩) sdiff_subset

def obstacle := r.inner 0 ∪ r.inner 1 ∪ r.leg 2 ∪ D 2

def bridge := D 0 ∪ closure (r.trace 0) ∪ closure (r.trace 1) ∪ D 1

lemma bridge_sub : r.bridge ⊆ D 0 ∪ D 1 ∪ r.obstacle := by
  rintro z (((h|h)|h)|h)
  · exact Or.inl (Or.inl h)
  · by_cases hm : z ∈ D 0
    · exact Or.inl (Or.inl hm)
    exact Or.inr (Or.inl (Or.inl (Or.inl ⟨h,hm⟩)))
  · by_cases hm : z ∈ D 1
    · exact Or.inl (Or.inr hm)
    exact Or.inr (Or.inl (Or.inl (Or.inr ⟨h,hm⟩)))
  exact Or.inl (Or.inr h)

lemma obstacle_conn (h : IsPreconnected (D 2)) : IsPreconnected r.obstacle := by
  obtain ⟨z,hz,hz'⟩ := r.finish 2
  have h1 := (r.inner_conn 0).union _ (r.center 0) (r.center 1) (r.inner_conn 1)
  have h2 := h1.union r.pin (Or.inl (r.center 0)) (r.start 2) (r.connected 2)
  exact h2.union z (Or.inr hz) hz' h

lemma carries (hd : ∀ i, IsCompact (D i)) (hc : ∀ i, IsPreconnected (D i))
    (hx : x ∈ D 0) (hy : y ∈ D 1) : Bridge r.bridge x y := by
  have hk (i) : IsCompact (closure (r.trace i)) :=
    (r.compact i).of_isClosed_subset isClosed_closure (r.inc i)
  obtain ⟨u,hu,hu'⟩ := r.reaches 0 (hd 0)
  obtain ⟨v,hv,hv'⟩ := r.reaches 1 (hd 1)
  have h1 := (hc 0).union u hu' hu (r.conn 0).closure.isPreconnected
  have h2 := h1.union r.pin (Or.inr (subset_closure (r.tip 0))) (subset_closure (r.tip 1))
    (r.conn 1).closure.isPreconnected
  exact ⟨(((hd 0).union (hk 0)).union (hk 1)).union (hd 1),
    h2.union v (Or.inr hv) hv' (hc 1),Or.inl (Or.inl (Or.inl hx)),Or.inr hy⟩

lemma free (hd : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    {s : Row D} (hs : Disjoint r.body s.body) : Disjoint r.obstacle s.bridge := by
  have h0 : Disjoint r.obstacle (D 0) := by
    refine disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr
      ⟨disjoint_left.mpr (fun _ h => h.2),?_⟩,r.clear 2 0 (by decide)⟩,hd 2 0 (by decide)⟩
    exact (r.clear 1 0 (by decide)).mono_left (sdiff_subset.trans (r.inc 1))
  have h1 : Disjoint r.obstacle (D 1) := by
    refine disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr
      ⟨?_,disjoint_left.mpr (fun _ h => h.2)⟩,r.clear 2 1 (by decide)⟩,hd 2 1 (by decide)⟩
    exact (r.clear 0 1 (by decide)).mono_left (sdiff_subset.trans (r.inc 0))
  have aux (i) (hi : i ≠ 2) : Disjoint r.obstacle (closure (s.trace i)) := by
    have hpart := hs.mono_right ((s.inc i).trans (s.part i))
    have inc (j) : r.inner j ⊆ r.body := (sdiff_subset.trans (r.inc j)).trans (r.part j)
    exact disjoint_union_left.mpr ⟨hpart.mono_left (union_subset
      (union_subset (inc 0) (inc 1)) (r.part 2)),(s.clear i 2 hi).symm.mono_right (s.inc i)⟩
  exact disjoint_union_right.mpr ⟨disjoint_union_right.mpr
    ⟨disjoint_union_right.mpr ⟨h0,aux 0 (by decide)⟩,aux 1 (by decide)⟩,h1⟩

theorem impossible (R : Idx → Row D)
    (hd : ∀ i, IsCompact (D i)) (hc : ∀ i, IsPreconnected (D i))
    (hsep : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (hR : ∀ i j, i ≠ j → Disjoint (R i).body (R j).body) : False := by
  obtain ⟨a,_,ha⟩ := (R 0).finish 0
  obtain ⟨b,_,hb⟩ := (R 0).finish 1
  obtain ⟨p,_,hp⟩ := (R 0).finish 2
  exact block (fun i => (R i).bridge) (fun i => (R i).obstacle)
    (fun i => (R i).carries hd hc ha hb) (fun i => (R i).obstacle_conn (hc 2))
    (p := p) (fun _ => Or.inr hp) (fun i j hij => (R i).free hsep (hR i j hij))
    (hd 0).isClosed (hd 1).isClosed ha hb (hsep 0 1 (by decide)) (fun i => (R i).bridge_sub)

end Row

/-- The compact sets which can contain finitely many earlier rows. -/
structure Pads (P : Set (Set ℂ)) (I : Set ℂ) (y : ℂ) : Prop where
  empty : ∅ ∈ P
  closed : ∀ K ∈ P, IsClosed K
  away : ∀ K ∈ P, y ∉ K
  union : ∀ K ∈ P, ∀ L ∈ P, K ∪ L ∈ P
  line : ∀ L ⊆ I, IsCompact L → ∃ K ∈ P, L ⊆ K
  local_join : ∀ r : ℝ, 0 < r → Joined (I ∩ ball y r)

def Admits (P : Set (Set ℂ)) (I : Set ℂ) (y : ℂ) (B A : Set ℂ) :=
  ∀ K ∈ P, ∀ n : ℕ, ∃ L : Set ℂ, IsCompact L ∧ IsPreconnected L ∧
    (∃ M ∈ P, L ⊆ M) ∧ (L ∩ B).Nonempty ∧ Disjoint L (K ∪ A) ∧
    (L ∩ (I ∩ ball y (1 / (n+1 : ℝ)))).Nonempty

theorem conflict {P : Set (Set ℂ)} (hP : Pads P I y)
    (hd : ∀ i, IsCompact (D i)) (hc : ∀ i, IsPreconnected (D i))
    (hsep : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (hdy : ∀ i, y ∉ D i) {A : Idx → Set ℂ}
    (ha : ∀ i j, i ≠ j → D j ⊆ A i)
    (live : ∀ i, Admits P I y (D i) (A i)) : False := by
  have step : ∀ K ∈ P, ∃ R : Row D, (∃ M ∈ P, R.body ⊆ M) ∧ Disjoint R.body K := by
    intro K hk
    have hno : y ∉ K ∪ ⋃ i, D i := by
      rintro (e|e)
      · exact hP.away K hk e
      obtain ⟨i,hi⟩ := mem_iUnion.mp e
      exact hdy i hi
    obtain ⟨r,hr,hfar⟩ := far hno ((hP.closed _ hk).union (isCompact_iUnion hd).isClosed)
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hr
    choose L hL hp hm hb hd' ht using fun i => live i K hk n
    choose u hu using ht
    have hu' (i) : u i ∈ I ∩ ball y r :=
      ⟨(hu i).2.1,ball_subset_ball hn.le (hu i).2.2⟩
    obtain ⟨H,hH,hHk,hHc,hHu⟩ := tied (hP.local_join r hr) u hu'
    have hs := hfar.mono_left (hH.trans (inter_subset_right.trans ball_subset_closedBall))
    let R : Row D := {
      pin := u 0
      leg := fun i => H ∪ L i
      compact := fun i => hHk.union (hL i)
      connected := fun i => hHc.union (u i) (hHu i) (hu i).1 (hp i)
      start := fun _ => Or.inl (hHu 0)
      finish := fun i => (hb i).mono (inter_subset_inter_left _ subset_union_right)
      clear := fun i j hij => disjoint_union_left.mpr
        ⟨disjoint_iUnion_right.mp (disjoint_union_right.mp hs).2 j,
          (disjoint_union_right.mp (hd' i)).2.mono_right (ha i j hij)⟩ }
    choose M hM hm' using hm
    obtain ⟨N,hN,hN'⟩ := hP.line _ (hH.trans inter_subset_left) hHk
    have all : (M 0 ∪ M 1) ∪ M 2 ∈ P :=
      hP.union _ (hP.union _ (hM 0) _ (hM 1)) _ (hM 2)
    refine ⟨R,⟨_,hP.union _ hN _ all,iUnion_subset fun i => union_subset
      (hN'.trans subset_union_left) ((hm' i).trans (Subset.trans ?_ subset_union_right))⟩,
      disjoint_iUnion_left.mpr fun i => disjoint_union_left.mpr
        ⟨(disjoint_union_right.mp hs).1,(disjoint_union_right.mp (hd' i)).1⟩⟩
    fin_cases i
    · exact subset_union_left.trans subset_union_left
    · exact subset_union_right.trans subset_union_left
    exact subset_union_right
  obtain ⟨a,⟨M,hm,ha⟩,_⟩ := step ∅ hP.empty
  obtain ⟨b,⟨N,hn,hb⟩,hba⟩ := step M hm
  obtain ⟨c,_,hc'⟩ := step _ (hP.union _ hm _ hn)
  have eba := hba.mono_right ha
  have eca := (disjoint_union_right.mp hc').1.mono_right ha
  have ecb := (disjoint_union_right.mp hc').2.mono_right hb
  apply Row.impossible ![a,b,c] hd hc hsep
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact False.elim (hij rfl) | exact eba | exact eca | exact ecb | exact eba.symm | exact eca.symm | exact ecb.symm

end Triple
end Conjectures.BrownianBuriedPoints.MarkedClosureAux
end
