import Conjectures.Cuts.Refutef791760f0c49074db6c6cfb0.Extension

/- SPDX-License-Identifier: Apache-2.0

Start with a single positive point. At the next level we must also ensure
that every other point sees only negative children at sufficiently large
ranks. This is where both numerical restrictions on meetings enter.
-/

open Set Filter Function
open scoped Classical
noncomputable section
namespace CellBound

def initial (a : Site) (m : ℕ) : Signal :=
  fun c r x => m ≤ r ∧ c = a.1 ∧ a.2.val.piece r x

theorem regular_initial (a : Site) (m : ℕ) : RegularSignal (initial a m) :=
  fun _ r => (steady_const _).and ((steady_const _).and (a.2.val.piece_steady r))

theorem initial_high {a : Site} {Q : Set Site} {m : ℕ}
    (h : ∀ r ≥ m, ∀ b, Step a r b → b ∈ Q) : Spread (initial a m) allTrue ⊆ Q := by
  apply spread_subset
  rintro c r x ⟨hr,rfl,hx⟩ b hb
  exact h r hr b ⟨x,hx,hb⟩

theorem apart_if_ne {a b : Site} (h : a ≠ b) :
    ∀ᶠ r in atTop, ∀ x, a.2.val.piece r x → a.1 = b.1 → ¬ b.2.val.piece r x := by
  by_cases hc : a.1 = b.1
  · have hn : a.2 ≠ b.2 := fun e => h (Prod.ext hc e)
    filter_upwards [show ∀ᶠ r in atTop, ∀ x, a.2.val.piece r x → ¬b.2.val.piece r x from
      controls_apart hn] with r hr
    exact fun x hx _ => hr _ hx
  exact Eventually.of_forall fun _ _ _ e => (hc e).elim

theorem initial_low {a b : Site} {m : ℕ}
    (hm : ∀ r ≥ m, ∀ x, a.2.val.piece r x → slot x = slot a.2.val.base)
    (hne : b ≠ a) :
    ∀ᶠ r in atTop, ∀ z, Step b r z → z ∉ Spread (initial a m) allTrue := by
  obtain ⟨k,hk⟩ := a.2.val.budget_bound (slot b.2.val.base)
  filter_upwards [apart_if_ne hne, b.2.val.eventually_const steady_slot,
    eventually_gt_atTop (slot a.2.val.base), eventually_gt_atTop k] with r hr hs h1 h2
  rintro z ⟨x,hx,hw⟩ hz
  obtain ⟨c,s,y,hy,hc,he,hp⟩ := send_source hz
  subst c
  rcases hw.compare hy with ⟨e,rfl,rfl⟩|⟨e,_⟩|⟨e,l⟩
  · exact hr x hx e hp
  · exact h1.ne ((hm s hc y hp).symm.trans e)
  · have es := e.symm.trans (hs x hx)
    rw [es] at hp l
    exact h2.not_ge (l.trans (hk y hp))

def Painted (P : Set Site) : Prop :=
  ∃ A G, RegularSignal A ∧ RegularSignal G ∧ P = Spread A G

theorem begin_spread (a : Site) {Q : Set Site}
    (h : ∀ᶠ r in atTop, ∀ b, Step a r b → b ∈ Q) :
    ∃ P, P ⊆ Q ∧ Painted P ∧ Follows {a} P := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp (h.and (a.2.val.eventually_const steady_slot))
  refine ⟨_, initial_high (fun r hr => (hm r hr).1),
    ⟨_,_,regular_initial a m,regular_true,rfl⟩, ?_⟩
  intro b
  by_cases e : b = a
  · subst b
    filter_upwards [eventually_ge_atTop m] with r hr
    rintro z ⟨x,hx,hw⟩
    exact iff_of_true (hw.send_true (A := initial a m) ⟨hr,rfl,hx⟩) (mem_singleton a)
  · filter_upwards [initial_low (m := m) (fun r hr => (hm r hr).2) e] with r hr
    exact fun z hz => iff_of_false (hr z hz) e

theorem Painted.extend {P Q : Set Site} (hp : Painted P) (h : Reach P Q) :
    ∃ R, R ⊆ Q ∧ Painted R ∧ Follows P R := by
  obtain ⟨A,G,ha,hg,rfl⟩ := hp
  obtain ⟨B,hb,hsub,hf⟩ := extend_spread ha hg h
  exact ⟨_,hsub,⟨_,_,hb,ha,rfl⟩,hf⟩

def State (U : Set Tower) (x : Tower) (i : ℕ) :=
  {P : Set Site // P ⊆ slice U i ∧ (i < x.level → P = ∅) ∧
    (i = x.level → P = {x.site}) ∧ (x.level < i → Painted P)}

theorem state_zero {U : Set Tower} {x : Tower} (hx : x ∈ U) :
    Nonempty (State U x 0) := by
  rcases x with ⟨_|n,a⟩
  · exact ⟨⟨{a},singleton_subset_iff.mpr hx,fun h => (lt_irrefl _ h).elim,
      fun _ => rfl,fun h => (lt_irrefl _ h).elim⟩⟩
  · exact ⟨⟨∅,empty_subset _,fun _ => rfl,fun h => (Nat.zero_ne_add_one _ h).elim,
      fun h => (Nat.not_lt_zero _ h).elim⟩⟩

theorem next_state {U : Set Tower} {x : Tower} (h : IsOpen U) (hx : x ∈ U)
    (i : ℕ) (p : State U x i) : ∃ q : State U x (i+1), Follows p.val q.val := by
  have hp := p.property
  rcases lt_trichotomy (i+1) x.level with he|he|he
  · refine ⟨⟨∅, empty_subset _,fun _ => rfl,fun e => (he.ne e).elim,
      fun e => (he.not_ge e.le).elim⟩, ?_⟩
    rw [hp.2.1 (lt_trans (Nat.lt_succ_self i) he)]
    exact fun _ => Eventually.of_forall fun _ _ _ => Iff.rfl
  · have ha : x.site ∈ slice U (i+1) := by rw [he]; exact hx
    refine ⟨⟨{x.site}, singleton_subset_iff.mpr ha,fun e => (e.ne he).elim,
      fun _ => rfl, fun e => (e.ne he.symm).elim⟩, ?_⟩
    rw [hp.2.1 ((Nat.lt_succ_self i).trans_eq he)]
    exact from_empty _
  · have hr : Reach p.val (slice U (i+1)) := fun a ha => open_iff.mp h i a (hp.1 ha)
    have hq : ∃ Q, Q ⊆ slice U (i+1) ∧ Painted Q ∧ Follows p.val Q := by
      rcases (Nat.le_of_lt_succ he).eq_or_lt with e|e
      · rw [hp.2.2.1 e.symm] at hr ⊢
        exact begin_spread _ (hr _ (mem_singleton _))
      exact (hp.2.2.2 e).extend hr
    obtain ⟨Q,hQ,hp',hf⟩ := hq
    exact ⟨⟨Q,hQ,fun e => (e.not_ge he.le).elim,
      fun e => (he.ne e.symm).elim,fun _ => hp'⟩,hf⟩

theorem clopen_neighborhood (x : Tower) (U : Set Tower) (h : IsOpen U) (hx : x ∈ U) :
    ∃ V, IsClopen V ∧ x ∈ V ∧ V ⊆ U := by
  choose f hf using next_state h hx
  let p := Nat.rec (motive := State U x) (Classical.choice (state_zero hx)) f
  let P : ℕ → Set Site := fun n => (p n).val
  refine ⟨familySet P, clopen_family (fun n => hf n (p n)), ?_, ?_⟩
  · change x.site ∈ (p x.level).val
    rw [(p x.level).property.2.2.1 rfl]
    exact mem_singleton _
  · exact fun y hy => (p y.level).property.1 hy

theorem tower_t35 : T35Space Tower := t35_of_clopen clopen_neighborhood

end CellBound
