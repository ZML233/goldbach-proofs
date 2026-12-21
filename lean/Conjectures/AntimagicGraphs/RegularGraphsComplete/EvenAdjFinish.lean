import Conjectures.AntimagicGraphs.RegularGraphsComplete.EvenAllRanks
import Conjectures.AntimagicGraphs.RegularGraphsComplete.EvenPairBounds
import Conjectures.AntimagicGraphs.RegularGraphsComplete.EvenNearCover
import Conjectures.AntimagicGraphs.RegularGraphsComplete.EvenRestTransfer

namespace AntimagicResearch.RegularEven
open SimpleGraph Finset AntimagicResearch.Regular
noncomputable section

/-- The three allowable local accounts on the farther side of a residual slice. -/
inductive FarAccount (B b k d w : ℕ) (notLinked bad : Prop) : Prop
  | ordinary (m p : ℕ) (e : Option ℕ) (hc : 2*m+slots e=d) (hw : w=p+amount e)
      (hp : p ≤ m*pairBudget B b) (he : ∀ x∈e, x ≤ B+b)
  | exceptional (m p t : ℕ) (hc : 2*(m+1)=d) (hw : w=p+t)
      (hp : p ≤ m*pairBudget B b) (ht : t ≤ 2*(B+b)) (hs : d < 2*k ∨ notLinked)
  | congested (hb : bad) (hp : w ≤ k*(pairBudget B b+1))

/-- The local account on the nearer side; a wrap away from a bad component
can be exceptional only at a vertex of smaller residual degree. -/
inductive NearAccount (B b k d w : ℕ) : Prop
  | ordinary (m p : ℕ) (e : Option ℕ) (hc : 2*m+slots e=d) (hw : w=p+amount e)
      (hp : m*pairBudget B b ≤ p) (he : ∀ x∈e, B+1 ≤ x)
  | exceptional (m p t : ℕ) (hc : 2*(m+1)=d) (hw : w=p+t)
      (hp : m*pairBudget B b ≤ p) (ht : 2*B+1 ≤ t) (hs : d < 2*k)

namespace Context
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {root : V} {k : ℕ} (D : Context G root k) (hC : G.Connected)

abbrev label (r : LocalRanks (D.owner hC)) := fullLabelOf G (D.owner hC) r

def AdditiveRestAccounts (i : LayersIndex V) (f : Sym2 V → ℕ) : Prop :=
  (∀ u : Far G root i.val,
    FarAccount (D.lo hC i.val) (D.num hC i.val) k
      (D.scheme.trailInc i.val u.val).card
      (∑ e∈D.scheme.trailInc i.val u.val, f e)
      (¬ (D.slices i.val).links.Used u)
      ((D.slices i.val).links.Bad (D.slices i.val).sigma k u)) ∧
  (∀ v : Near G root i.val,
    NearAccount (D.lo hC i.val) (D.num hC i.val) k
      (D.scheme.trailInc i.val v.val).card
      (∑ e∈D.scheme.trailInc i.val v.val, f e))

theorem accounts_congr (i : LayersIndex V) (f g : Sym2 V → ℕ)
    (he : Set.EqOn f g (↑(D.scheme.evenRestEdges i.val) : Set (Sym2 V)))
    (hf : D.AdditiveRestAccounts hC i f) : D.AdditiveRestAccounts hC i g := by
  have H (v : V) : (∑ e∈D.scheme.trailInc i.val v,f e) =
      (∑ e∈D.scheme.trailInc i.val v,g e) := by
    apply Finset.sum_congr rfl
    intro e he'
    exact he (mem_inter.mp he').2
  exact ⟨fun u => H u.val ▸ hf.1 u,fun v => H v.val ▸ hf.2 v⟩

theorem far_options (i : LayersIndex V) (u : Far G root i.val)
    (r : LocalRanks (D.owner hC)) :
    ∃ a : Option ℕ, slots a=(D.scheme.linkInc i.val u.val).card ∧
      amount a=(∑ e∈D.scheme.linkInc i.val u.val,D.label hC r e) ∧
      (∀ x∈a, x≤D.lastLink hC i.val) ∧
      ((¬ (D.slices i.val).links.Used u) → a=none) := by
  classical
  by_cases h : D.scheme.linkInc i.val u.val=∅
  · exact ⟨none,by simp [slots,h],by simp [amount,h],by simp,fun _ => rfl⟩
  obtain ⟨e,he⟩ := nonempty_iff_ne_empty.mpr h
  have hu := (mem_layer G root).mp u.prop
  obtain ⟨a,rfl,ha⟩ := (D.far_linkInc_iff hu).mp he
  have hv : u=(D.slices i.val).endVertex a := Subtype.ext ha
  have hs := D.far_linkInc_single hu a ha
  refine ⟨some (D.label hC r ((D.slices i.val).rawLink a)), by simp [slots,hs], by simp [amount,hs], ?_, ?_⟩
  · intro x hx
    have Hlt : (r _ (D.linkElement hC i.val i.prop a)).val < D.numLink hC i.val :=
      (r _ (D.linkElement hC i.val i.prop a)).isLt
    simp only [Option.mem_some] at hx
    subst x
    change fullLabelOf G (D.owner hC) r _ ≤ _
    rw [D.fullLink_eq hC i.val i.prop r a]
    have Hpre := D.scheme.prefix_link hC i.val
    change edgePrefix (blockSize (D.owner hC)) (Scheme.linkKey i.val)+1+
      (r _ (D.linkElement hC i.val i.prop a)).val≤D.lastLink hC i.val
    have HH : D.lastLink hC i.val=D.hi hC i.val+D.numLink hC i.val := rfl
    have Eq : edgePrefix (blockSize (D.owner hC)) (Scheme.linkKey i.val)=D.hi hC i.val := Hpre
    rw [Eq,HH]
    have HL' : D.hi hC i.val+((r _ (D.linkElement hC i.val i.prop a)).val+1)≤
        D.hi hC i.val+D.numLink hC i.val :=
      Nat.add_le_add_left (Nat.succ_le_of_lt Hlt) (D.hi hC i.val)
    omega
  · intro hn
    exfalso
    exact hn ⟨a,hv.symm⟩

theorem near_options (i : LayersIndex V) (v : Near G root i.val)
    (r : LocalRanks (D.owner hC))
    (hpair : ∀ a : (D.slices i.val).centers,
      D.label hC r ((D.slices i.val).rawLink (a,false))+
      D.label hC r ((D.slices i.val).rawLink (a,true))=
        2*D.hi hC i.val+D.numLink hC i.val+1) :
    ∃ a : Option ℕ, 2*slots a=(D.scheme.linkInc i.val v.val).card ∧
      amount a=(∑ e∈D.scheme.linkInc i.val v.val,D.label hC r e) ∧
      (∀ x∈a, 2*D.hi hC i.val+D.numLink hC i.val+1≤x) := by
  classical
  rcases D.near_linkInc_ledger ((mem_layer G root).mp v.prop) (D.label hC r) with h|⟨c,hc,hs⟩
  · exact ⟨none,by simp [slots,h],by simp [amount,h],by simp⟩
  · let x := ∑ e∈D.scheme.linkInc i.val v.val,D.label hC r e
    exact ⟨some x,by simp [slots,hc],rfl,by
      intro y hy
      simp only [Option.mem_some] at hy
      subst y
      dsimp [x]
      rw [hs,hpair c]⟩

theorem far_budget (i : LayersIndex V) (u : Far G root i.val) (hu : u.val≠root)
    (hg : G.IsRegularOfDegree (2*k+2)) (r : LocalRanks (D.owner hC))
    (hbad : ∀ a : (D.slices i.val).centers × Bool,
      (D.slices i.val).links.Bad (D.slices i.val).sigma k ((D.slices i.val).endVertex a) →
      D.label hC r ((D.slices i.val).rawLink a)+k≤D.lastLink hC i.val)
    (hf : FarAccount (D.lo hC i.val) (D.num hC i.val) k
      (D.scheme.trailInc i.val u.val).card (∑ e∈D.scheme.trailInc i.val u.val,D.label hC r e)
      (¬ (D.slices i.val).links.Used u) ((D.slices i.val).links.Bad (D.slices i.val).sigma k u)) :
    (∑ e∈D.scheme.trailInc i.val u.val,D.label hC r e)+
      (∑ e∈D.scheme.linkInc i.val u.val,D.label hC r e)+
      (∑ e∈D.scheme.otherInc i.val u.val hu,D.label hC r e) ≤
        k*pairBudget (D.lo hC i.val) (D.num hC i.val) + D.lastLink hC i.val := by
  classical
  let B := D.lo hC i.val
  let b := D.num hC i.val
  let c := D.numLink hC i.val
  let w := ∑ e∈D.scheme.trailInc i.val u.val,D.label hC r e
  let d := (D.scheme.trailInc i.val u.val).card
  let W := ∑ e∈D.scheme.linkInc i.val u.val,D.label hC r e
  let L := (D.scheme.linkInc i.val u.val).card
  let q := ∑ e∈D.scheme.otherInc i.val u.val hu,D.label hC r e
  let n := (D.scheme.otherInc i.val u.val hu).card
  have HL := (mem_layer G root).mp u.prop
  change FarAccount B b k d w _ _ at hf
  change w+W+q≤k*pairBudget B b+upperLabel B b c
  have cnt := (hg u.val).symm.trans (D.scheme.incidence_card D.proper i.val u.val hu)
  change 2*k+2=d+L+n+1 at cnt
  have hq : q≤n*B := by
    unfold q
    calc
      _ ≤ ∑ _e ∈ D.scheme.otherInc i.val u.val hu,B :=
        sum_le_sum fun _ he => D.scheme.label_other_begin D.proper hC hu HL r he
      _ = _ := by simp [n]
  obtain ⟨a,ha,haW,haMax,haEmpty⟩ := D.far_options hC i u r
  change slots a=L at ha
  change amount a=W at haW
  cases hf with
  | ordinary m p e hc hw hp he =>
    have h := far_ordinary B b c k m n p q e a (by omega) hp hq he haMax
    omega
  | exceptional m p t hc hw hp ht hs =>
    have HA : ∀ x∈a, 2≤n := by
      intro x hx
      have h1 : slots a=1 := by cases a <;> simp_all [slots]
      rcases hs with hs|hs
      · omega
      · simp [haEmpty hs] at hx
    have h := far_wrap B b c k m n p q t a (by omega) HA hp hq ht haMax
    omega
  | congested hb hp =>
    have hd := ((D.bad_on_restGraph i.val u).mp hb).1 u.val SimpleGraph.Reachable.rfl
    rw [D.rest_degree_eq_trailInc] at hd
    change d=2*k at hd
    obtain ⟨j,hj⟩ := ((D.bad_on_restGraph i.val u).mp hb).2 u SimpleGraph.Reachable.rfl
    have hj' : u.val=((D.slices i.val).endVertex j).val := congrArg Subtype.val hj.symm
    have H1 := D.far_linkInc_single HL j hj'
    have HL1 : L=1 := by simp [L,H1]
    have Hn : n=0 := by omega
    have Hq : q=0 := by rw [Hn,zero_mul] at hq; omega
    have HW : W=D.label hC r ((D.slices i.val).rawLink j) := by simp [W,H1]
    have hb' : (D.slices i.val).links.Bad (D.slices i.val).sigma k ((D.slices i.val).endVertex j) := by
      change (D.slices i.val).links.Bad (D.slices i.val).sigma k ((D.slices i.val).links.endpoint j)
      rwa [hj]
    have H := far_bad B b c k w W hp (by rw [HW]; exact hbad j hb')
    omega

theorem near_budget (i : LayersIndex V) (v : Near G root i.val) (hv : v.val≠root)
    (hg : G.IsRegularOfDegree (2*k+2)) (r : LocalRanks (D.owner hC))
    (hpair : ∀ a : (D.slices i.val).centers,
      D.label hC r ((D.slices i.val).rawLink (a,false))+
      D.label hC r ((D.slices i.val).rawLink (a,true))=
        2*D.hi hC i.val+D.numLink hC i.val+1)
    (hf : NearAccount (D.lo hC i.val) (D.num hC i.val) k
      (D.scheme.trailInc i.val v.val).card (∑ e∈D.scheme.trailInc i.val v.val,D.label hC r e)) :
    k*pairBudget (D.lo hC i.val) (D.num hC i.val)+D.lastLink hC i.val ≤
      (∑ e∈D.scheme.trailInc i.val v.val,D.label hC r e)+
      (∑ e∈D.scheme.linkInc i.val v.val,D.label hC r e)+
      (∑ e∈D.scheme.otherInc i.val v.val hv,D.label hC r e) := by
  classical
  let B := D.lo hC i.val
  let b := D.num hC i.val
  let c := D.numLink hC i.val
  let w := ∑ e∈D.scheme.trailInc i.val v.val,D.label hC r e
  let d := (D.scheme.trailInc i.val v.val).card
  let W := ∑ e∈D.scheme.linkInc i.val v.val,D.label hC r e
  let L := (D.scheme.linkInc i.val v.val).card
  let q := ∑ e∈D.scheme.otherInc i.val v.val hv,D.label hC r e
  let n := (D.scheme.otherInc i.val v.val hv).card
  have HL := (mem_layer G root).mp v.prop
  change NearAccount B b k d w at hf
  change k*pairBudget B b+upperLabel B b c≤w+W+q
  have cnt := (hg v.val).symm.trans (D.scheme.incidence_card D.proper i.val v.val hv)
  change 2*k+2=d+L+n+1 at cnt
  have hq : n*(upperLabel B b c+1)≤q := by
    unfold q
    calc
      n*(upperLabel B b c+1) = ∑ _e∈D.scheme.otherInc i.val v.val hv,(upperLabel B b c+1) := by
        simp [n]
      _ ≤ _ := by
        apply sum_le_sum
        intro e he
        have H := D.scheme.label_other_end hC i.prop hv HL r he
        rw [D.scheme.prefix_sigma,D.scheme.prefix_link] at H
        exact H
  obtain ⟨a,ha,haW,haMin⟩ := D.near_options hC i v r hpair
  change 2*slots a=L at ha
  change amount a=W at haW
  have hc : 0<n ∨ a.isSome := by
    by_cases hn : 0<n
    · exact Or.inl hn
    have hnE : D.scheme.otherInc i.val v.val hv=∅ :=
      Finset.card_eq_zero.mp (by change n=0; omega)
    have HLp := D.link_nonempty_of_other_empty hg hv HL hnE
    have Hpos : 0<L := Finset.card_pos.mpr HLp
    exact Or.inr (by cases a <;> simp_all [slots])
  cases hf with
  | ordinary m p e hd hw hp he =>
    have H := near_ordinary B b c k m n p q e a (by omega) hc hp hq he haMin
    omega
  | exceptional m p t hd hw hp ht hs =>
    have H := near_wrap B b c k m n p q t a (by omega) (by omega) hp hq ht haMin
    omega

theorem prove_with_accounts (hg : G.IsRegularOfDegree (2*k+2))
    (F : LayersIndex V → Sym2 V → ℕ)
    (hF : ∀ i, Set.BijOn (F i) (↑(D.scheme.evenRestEdges i.val) : Set (Sym2 V))
      (Set.Icc (D.lo hC i.val+1) (D.hi hC i.val)))
    (hA : ∀ i, 0 < i.val → D.AdditiveRestAccounts hC i (F i)) : IsAntimagic G := by
  obtain ⟨r,hr,hl,hb,hs⟩ := D.choose_all_ranks hC F hF
  apply D.scheme.isAntimagic_of_layers hC (by omega) hg r hs
  intro u v hh hp
  have hu : u≠root := by intro he; rw [he,level_root] at hh; omega
  have hv : v≠root := by intro he; rw [he,level_root] at hp; omega
  let i : LayersIndex V := ⟨level G root v,by rw [←hh]; exact (level_lt_card G root hC u).le⟩
  let x : Far G root i.val := ⟨u,(mem_layer G root).mpr hh⟩
  let y : Near G root i.val := ⟨v,(mem_layer G root).mpr rfl⟩
  have checked := D.accounts_congr hC i (F i) (D.label hC r) (hr i) (hA i hp)
  have l := D.far_budget hC i x hu hg r (hb i) (checked.1 x)
  have g := D.near_budget hC i y hv hg r (hl i) (checked.2 y)
  rw [← fullLabelOf_sum,← fullLabelOf_sum,D.scheme.incidence_weight D.proper _ i.val u hu,
    D.scheme.incidence_weight D.proper _ i.val v hv]
  have Lt := D.scheme.selected_label_lt hC hu hv (by omega : level G root v<level G root u) r
  change (∑ e∈D.scheme.trailInc i.val u,D.label hC r e)+
    (∑ e∈D.scheme.linkInc i.val u,D.label hC r e)+
    (∑ e∈D.scheme.otherInc i.val u hu,D.label hC r e)+D.label hC r (D.scheme.selected u hu).val <
    (∑ e∈D.scheme.trailInc i.val v,D.label hC r e)+
    (∑ e∈D.scheme.linkInc i.val v,D.label hC r e)+
    (∑ e∈D.scheme.otherInc i.val v hv,D.label hC r e)+D.label hC r (D.scheme.selected v hv).val
  dsimp only [x,y] at l g
  exact Nat.add_lt_add_of_le_of_lt (l.trans g) Lt

end Context
end
end AntimagicResearch.RegularEven
