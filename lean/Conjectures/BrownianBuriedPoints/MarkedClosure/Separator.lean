import Conjectures.BrownianBuriedPoints.MarkedClosure.Capture

-- SPDX-License-Identifier: Apache-2.0

/-! # Compact barriers of bounded rank

A logarithm near a compact set detects whether its complement joins the
two marked points. On a compact set the adjustment needed to match a
second logarithm can be made independently on relatively clopen pieces.
-/

open Set Filter Metric Topology TopologicalSpace Complex
noncomputable section
namespace Conjectures.BrownianBuriedPoints.MarkedClosureAux
open IntersectionAux Panel Tier
namespace Branch

variable {a b x y : ℂ} {K L T U V : Set ℂ} {f g : ℂ → ℂ}

def Near (K : Set ℂ) (a b : ℂ) (f : ℂ → ℂ) : Prop :=
  ∃ U, IsOpen U ∧ K ⊆ U ∧ On U a b f

lemma Near.mono (h : Near K a b f) (hs : L ⊆ K) : Near L a b f := by
  obtain ⟨U,ho,hk,hf⟩ := h
  exact ⟨U,ho,hs.trans hk,hf⟩

lemma On.congr (h : On U a b f) (he : EqOn g f U) : On U a b g :=
  ⟨h.cont.congr he,fun z hz => by rw [he hz]; exact h.val z hz⟩

lemma On.paste (hu : IsOpen U) (hv : IsOpen V) (hf : On U a b f) (hg : On V a b g)
    (he : EqOn f g (U ∩ V)) :
    ∃ j, On (U ∪ V) a b j ∧ EqOn j f U ∧ EqOn j g V := by
  classical
  let j := U.piecewise f g
  have h1 : EqOn j f U := fun _ hz => piecewise_eq_of_mem _ _ _ hz
  have h2 : EqOn j g V := by
    intro z hz
    by_cases h : z ∈ U
    · exact (h1 h).trans (he ⟨h,hz⟩)
    exact piecewise_eq_of_notMem _ _ _ h
  exact ⟨j,(hf.congr h1).glue (hg.congr h2) hu hv,h1,h2⟩

lemma Near.paste (hk : IsCompact K) (hl : IsCompact L)
    (h : Near K a b f) (h' : Near L a b g) (he : EqOn f g (K ∩ L)) :
    ∃ j, Near (K ∪ L) a b j ∧ EqOn j f K ∧ EqOn j g L := by
  obtain ⟨U,hu,hk',hf⟩ := h
  obtain ⟨V,hv,hl',hg⟩ := h'
  let O := interior {z | f z = g z}
  have ho : IsOpen O := isOpen_interior
  have hs : K ∩ L ⊆ O := by
    intro z hz
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hf.local_eq hg hu hv (hk' hz.1) (hl' hz.2)] with w hw
    exact hw.mpr (he hz)
  obtain ⟨A,B,ha,hb,hka,hlb,hd⟩ := normal_separation (hk.isClosed.sdiff ho)
    (hl.isClosed.sdiff ho) (disjoint_left.mpr fun _ e e' => e.2 (hs ⟨e.1,e'.1⟩))
  have h1 : K ⊆ U ∩ (A ∪ O) := fun _ hz =>
    ⟨hk' hz,or_iff_not_imp_right.mpr fun hn => hka ⟨hz,hn⟩⟩
  have h2 : L ⊆ V ∩ (B ∪ O) := fun _ hz =>
    ⟨hl' hz,or_iff_not_imp_right.mpr fun hn => hlb ⟨hz,hn⟩⟩
  have ho1 := hu.inter (ha.union ho)
  have ho2 := hv.inter (hb.union ho)
  obtain ⟨j,hj,hjf,hjg⟩ := On.paste ho1 ho2 (hf.mono inter_subset_left)
    (hg.mono inter_subset_left) (fun z hz => interior_subset (show z ∈ O from
      Classical.byContradiction fun e => disjoint_left.mp hd (hz.1.2.resolve_right e) (hz.2.2.resolve_right e)))
  exact ⟨j,⟨_,ho1.union ho2,union_subset_union h1 h2,hj⟩,hjf.mono h1,hjg.mono h2⟩

lemma near_of_link (h : b ∈ links Kᶜ a) : ∃ f, Near K a b f := by
  obtain ⟨T,ht,ht',ha,hsub,hb⟩ := h
  obtain ⟨f,hf⟩ := exists_outside ht ht' ha hb
  exact ⟨f,Tᶜ,ht.isClosed.isOpen_compl,fun _ hz he => hsub he hz,hf⟩

lemma Near.link (h : Near K a b f) (hk : IsCompact K) : b ∈ links Kᶜ a := by
  obtain ⟨U,hu,hku,hf⟩ := h
  have ha : a ∉ U := fun e => exp_ne_zero _ ((hf.val a e).trans (by simp))
  have hb : b ∉ U := fun e => exp_ne_zero _ ((hf.val b e).trans (by simp))
  obtain ⟨r,hr⟩ := hk.isBounded.subset_ball a
  let T := closedBall a (max r (dist b a))
  have ht : IsCompact T := isCompact_closedBall _ _
  have ha' : a ∈ T := mem_closedBall_self (dist_nonneg.trans (le_max_right _ _))
  have hb' : b ∈ T := mem_closedBall.mpr (le_max_right _ _)
  have ho := ht.isClosed.isOpen_compl
  obtain ⟨g,hg⟩ := exists_outside ht (convex_closedBall a _).isPreconnected ha' hb'
  have hv := hu.inter (isOpen_ball (x := a) (ε := r))
  have hv' : K ⊆ U ∩ ball a r := subset_inter hku hr
  obtain ⟨j,hj,_⟩ := On.paste hv ho (hf.mono inter_subset_left)
    hg (fun _ e => (e.2 (mem_closedBall.mpr
      ((mem_ball.mp e.1.2).le.trans (le_max_left _ _)))).elim)
  have hs : (U ∩ ball a r ∪ Tᶜ)ᶜ ⊆ T := fun _ e => Classical.byContradiction fun he => e (Or.inr he)
  have hc := ht.of_isClosed_subset (hv.union ho).isClosed_compl hs
  have hm : b ∈ links (U ∩ ball a r ∪ Tᶜ)ᶜ a :=
    recover hc (fun e => e.elim (fun h => ha h.1) (fun h => h ha'))
      (fun e => e.elim (fun h => hb h.1) (fun h => h hb')) (by rw [compl_compl]; exact hj)
  exact Links.mono (compl_subset_compl.mpr (hv'.trans subset_union_left)) hm

def Matches (K T : Set ℂ) (a b : ℂ) (g : ℂ → ℂ) : Prop :=
  ∃ j, Near K a b j ∧ EqOn j g (K ∩ T)

lemma Matches.mono (h : Matches K T a b g) (hs : L ⊆ K) : Matches L T a b g := by
  obtain ⟨j,hj,he⟩ := h
  exact ⟨j,hj.mono hs,he.mono (inter_subset_inter_left _ hs)⟩

lemma Matches.split (hk : IsCompact K) (hl : IsCompact L) (hd : Disjoint K L)
    (h : Matches K T a b g) (h' : Matches L T a b g) :
    Matches (K ∪ L) T a b g := by
  obtain ⟨f,hf,he⟩ := h
  obtain ⟨f',hf',he'⟩ := h'
  obtain ⟨j,hj,hjf,hjf'⟩ := Near.paste hk hl hf hf' fun _ e =>
    (disjoint_left.mp hd e.1 e.2).elim
  exact ⟨j,hj,fun _ hz => hz.1.elim
    (fun e => (hjf e).trans (he ⟨e,hz.2⟩)) (fun e => (hjf' e).trans (he' ⟨e,hz.2⟩))⟩

lemma Matches.local (hk : IsCompact K) (hg : Near T a b g)
    (hl : ∀ x ∈ K, ∃ R : Piece K, x ∈ R.carrier ∧ Matches R.carrier T a b g) :
    Matches K T a b g := by
  let p := fun S : Set ℂ => ∃ D, S ⊆ D ∧ D ⊆ K ∧ IsCompact D ∧ IsClosed (K \ D) ∧
    Matches D T a b g
  suffices p K by
    obtain ⟨D,hs,_,_,_,hd⟩ := this
    exact hd.mono hs
  apply hk.induction_on (p := p)
  · exact ⟨∅,Subset.rfl,empty_subset _,isCompact_empty,by simpa using hk.isClosed,
      g,hg.mono (empty_subset _),fun _ _ => rfl⟩
  · rintro _ _ hs ⟨D,hd,h'⟩
    exact ⟨D,hs.trans hd,h'⟩
  · rintro _ _ ⟨D,hd,hdk,hD,hc,hm⟩ ⟨E,he,hek,hE,hc',hm'⟩
    refine ⟨D ∪ E,union_subset_union hd he,union_subset hdk hek,hD.union hE,?_,?_⟩
    · rw [show K \ (D ∪ E) = (K \ D) ∩ (K \ E) by exact Set.ext fun z => by simp; tauto]
      exact hc.inter hc'
    have hs : D ∪ E ⊆ D ∪ E ∩ (K \ D) := by
      refine union_subset subset_union_left fun z hz => ?_
      exact or_iff_not_imp_left.mpr fun e => ⟨hz,hek hz,e⟩
    exact (Matches.split hD (hE.inter_right hc)
      (disjoint_left.mpr fun _ hz hz' => hz'.2.2 hz)
      hm (hm'.mono inter_subset_left)).mono hs
  · intro x hx
    obtain ⟨R,hxR,hR⟩ := hl x hx
    obtain ⟨O,ho,he⟩ := R.relOpen
    have hcl : IsClosed R.carrier :=
      isClosed_of_closure_subset fun _ hz => R.relClosed ⟨hz,closure_minimal R.sub hk.isClosed hz⟩
    have hxO : x ∈ O := (show x ∈ K ∩ O from he.symm ▸ hxR).2
    refine ⟨K ∩ O,inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hxO)),
      R.carrier,he.le,R.sub,hk.of_isClosed_subset hcl R.sub,?_,hR⟩
    rw [← he,sdiff_self_inter]
    exact hk.isClosed.sdiff ho

lemma align (h : On U a b f) (h' : On V a b g) (hx : x ∈ U ∩ V) :
    On U a b (fun z => f z - (f x - g x)) := by
  refine ⟨h.cont.sub continuousOn_const,fun z hz => ?_⟩
  rw [exp_sub,exp_sub,h'.val x hx.2,← h.val x hx.1,div_self (exp_ne_zero _),div_one,h.val _ hz]

theorem match_fibers (hk : IsCompact K) (ht : IsCompact T)
    (h : Near K a b f) (h' : Near T a b g)
    (hd : ∀ L ⊆ K, IsCompact L → IsConnected L → ∀ x ∈ L ∩ T, ∀ y ∈ L ∩ T,
      f x - g x = f y - g y) : ∃ j, Near (K ∪ T) a b j := by
  suffices Matches K T a b g by
    obtain ⟨j,hj,he⟩ := this
    obtain ⟨k,hk',_⟩ := Near.paste hk ht hj h' he
    exact ⟨k,hk'⟩
  apply Matches.local hk h'
  obtain ⟨U,hu,hku,hf⟩ := h
  obtain ⟨V,hv,htv,hg⟩ := h'
  intro x hx
  let L := fiber K x
  have hs : L ⊆ K := (Fiber.sub hx).trans hk.isClosed.closure_eq.le
  have hex : ∃ j, On U a b j ∧ EqOn j g (L ∩ T) := by
    by_cases hm : (L ∩ T).Nonempty
    · obtain ⟨z,hz⟩ := hm
      refine ⟨_,align hf hg ⟨hku (hs hz.1),htv hz.2⟩,fun y hy => ?_⟩
      rw [hd L hs (Fiber.compact hx hk.closure) (Fiber.connected hk.closure hx) z hz y hy]
      abel
    exact ⟨f,hf,fun _ hy => (hm ⟨_,hy⟩).elim⟩
  obtain ⟨j,hj,he⟩ := hex
  let O := interior {z | j z = g z} ∪ Tᶜ
  have ho : IsOpen O := isOpen_interior.union ht.isClosed.isOpen_compl
  have hlo : L ⊆ O := by
    intro z hz
    by_cases hz' : z ∈ T
    · left
      apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [hj.local_eq hg hu hv (hku (hs hz)) (htv hz')] with y hy
      exact hy.mpr (he ⟨hz,hz'⟩)
    exact Or.inr hz'
  obtain ⟨R,hxR,hR⟩ := Fiber.around hk.closure hx ho hlo
  exact ⟨R,hxR,j,⟨U,hu,R.sub.trans hku,hj⟩,fun _ hz =>
    interior_subset ((hR (subset_closure hz.1)).resolve_right (fun e => e hz.2))⟩

lemma local_on (ha : x ≠ a) (hb : x ≠ b) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ ∃ g, On V a b g := by
  obtain ⟨r,hr,hs⟩ := isOpen_iff.mp
    (isOpen_compl_singleton.inter isOpen_compl_singleton) x
    (show x ∈ ({a} : Set ℂ)ᶜ ∩ ({b} : Set ℂ)ᶜ from ⟨ha,hb⟩)
  have : ContractibleSpace (ball x r) :=
    (convex_ball x r).contractibleSpace ⟨x,mem_ball_self hr⟩
  have hg : ContinuousOn (fun z => (z-a)/(z-b)) (ball x r) := by
    fun_prop (disch := exact fun _ hz => sub_ne_zero.mpr (hs hz).2)
  obtain ⟨g,hg',he⟩ := exists_continuousOn_eqOn_exp_comp
    (show IsSimplyConnected (ball x r) from inferInstanceAs (SimplyConnectedSpace (ball x r)))
    isOpen_ball hg (by
      rintro ⟨z,hz,hz'⟩
      exact div_ne_zero (sub_ne_zero.mpr (hs hz).1) (sub_ne_zero.mpr (hs hz).2) hz')
  exact ⟨ball x r,isOpen_ball,mem_ball_self hr,g,hg',fun _ hz => he hz⟩

def Separates (a b : ℂ) (K : Set ℂ) := b ∉ links Kᶜ a

lemma Separates.nonempty (h : Separates a b K) : K.Nonempty := by
  by_contra hn
  rw [not_nonempty_iff_eq_empty.mp hn] at h
  have h' : Near ∅ a b (fun _ => 0) :=
    ⟨∅,isOpen_empty,Subset.rfl,continuousOn_const,fun _ he => he.elim⟩
  exact h (h'.link isCompact_empty)

lemma Separates.minimal (h : Separates a b K) (hk : IsCompact K) :
    ∃ M ⊆ K, IsCompact M ∧ Separates a b M ∧
      ∀ L ⊆ M, IsCompact L → Separates a b L → M ⊆ L := by
  let Z := {L : Set ℂ | IsCompact L ∧ Separates a b L}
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
    let i := Classical.choice this
    refine ⟨⋂ j, F j,⟨(hF i).of_isClosed_subset (isClosed_iInter fun j => (hF j).isClosed)
      (iInter_subset F i),?_⟩,fun H hH => iInter_subset F ⟨H,hH⟩⟩
    rintro ⟨D,hD,hc,ha,hd',hb⟩
    obtain ⟨j,hj⟩ := hD.elim_directed_family_closed F (fun j => (hF j).isClosed)
      (disjoint_left.mpr fun _ hz => hd' hz) hd
    exact (hs j.property).2 ⟨D,hD,hc,ha,fun _ hz => disjoint_left.mp hj hz,hb⟩
  obtain ⟨M,hm,hM⟩ := zorn_superset_nonempty Z hchain K ⟨hk,h⟩
  exact ⟨M,hm,hM.1.1,hM.1.2,fun _ hl hl' he => hM.2 (show _ ∈ Z from ⟨hl',he⟩) hl⟩

lemma compare (hf : On U a b f) (hg : Near L a b g) (hc : IsPreconnected L)
    (hs : L ⊆ U) (hx : x ∈ L) (hy : y ∈ L) : f x - g x = f y - g y := by
  obtain ⟨V,_,hl,hg'⟩ := hg
  exact log_comparison hc (hf.cont.mono hs) (hg'.cont.mono hl)
    (fun _ hz => (hf.val _ (hs hz)).trans (hg'.val _ (hl hz)).symm) hx hy

/-- Any obstruction to a joining continuum contains enough information
to construct an obstruction of the uniform rank. -/
theorem Separates.capture {P : Patches} {t : Tier} (h : Separates a b K)
    (hk : IsCompact K) (hs : K ⊆ realm P) (ha : a ∉ realm P) (hb : b ∉ realm P)
    (ht : Before start.step t) (hp : Charts P) (hc : ∀ i, IsClosed (P i))
    (hf : Complete t P) :
    ∃ D, IsCompact D ∧ Low t P D ∧ Separates a b D := by
  obtain ⟨M,hm,hM,hsep,hmin⟩ := h.minimal hk
  have hms := hm.trans hs
  obtain ⟨i,j,⟨x,hx,hx'⟩,hij⟩ := Network.interior_cell hms hM hsep.nonempty (network ht hp hc)
  obtain ⟨V,hv,hxv,g,hg⟩ := local_on (show x ≠ a from fun e => ha (e ▸ hms hx))
    (show x ≠ b from fun e => hb (e ▸ hms hx))
  obtain ⟨w,hxw,T,hT,hTc,hps,hTs⟩ := (hp i).star hv ⟨hij ⟨hx,hx'⟩,hxv⟩
  let N := M \ (cell j ∩ cell w)
  have hN : IsCompact N := hM.diff ((cell_open j).inter (cell_open w))
  have hNS : M ⊆ N ∪ T := fun z hz => or_iff_not_imp_right.mpr fun hn =>
    ⟨hz,fun e => hn (hps ⟨hij ⟨hz,e.1⟩,e.2⟩)⟩
  have hjoin : b ∈ links Nᶜ a := by
    by_contra hn
    exact (hmin N sdiff_subset hN hn hx).2 ⟨hx',hxw⟩
  obtain ⟨f,U,hu,hU,hf'⟩ := near_of_link hjoin
  have hTl : Low t P T := Low.of_patch ht i (hTs.trans inter_subset_left)
  have htv := hTs.trans inter_subset_right
  by_contra hex
  have hdiff : ∀ L ⊆ N, IsCompact L → IsConnected L → ∀ p ∈ L ∩ T, ∀ q ∈ L ∩ T,
      f p - g p = f q - g q := by
    intro L hl hlc hconn p hp' q hq'
    obtain ⟨J,hJ,hpJ,hqJ⟩ := hf (hl.trans (sdiff_subset.trans hms)) hlc hconn
      U hu (hl.trans hU) _ hp'.1 hq'.1
    have hm' : b ∈ links (J ∪ T)ᶜ a := by
      by_contra hn
      exact hex ⟨J ∪ T,hJ.compact.union hT,hJ.low.union hTl hJ.compact.isClosed hT.isClosed,hn⟩
    obtain ⟨k,hk'⟩ := near_of_link hm'
    have e₁ := compare hf' (hk'.mono subset_union_left) hJ.conn hJ.sub hpJ hqJ
    have e₂ := compare hg (hk'.mono subset_union_right) hTc htv hp'.2 hq'.2
    calc
      _ = (f p - k p) - (g p - k p) := by abel
      _ = _ := by rw [e₁,e₂]; abel
  obtain ⟨k,hk'⟩ := match_fibers hN hT ⟨U,hu,hU,hf'⟩ ⟨V,hv,htv,hg⟩ hdiff
  exact hsep ((hk'.mono hNS).link hM)

end Branch
end Conjectures.BrownianBuriedPoints.MarkedClosureAux
