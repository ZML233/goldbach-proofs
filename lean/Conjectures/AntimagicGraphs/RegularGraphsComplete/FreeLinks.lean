import Conjectures.AntimagicGraphs.RegularGraphsComplete.FreeLinksCore

namespace AntimagicResearch.RegularEven.SliceLinks

open Finset SimpleGraph
variable {A X Y : Type*} [Fintype A] [Fintype X] [Fintype Y]
variable [DecidableEq A] [DecidableEq X] [DecidableEq Y]
variable {R : X → Y → Prop} [DecidableRel R]
variable {host : A ↪ X} (F : SliceLinks R host) (σ : Y → X)

def Bad (k : ℕ) (u : Y) : Prop :=
  (∀ v, (F.graph σ).Reachable (.inr u) v → F.degreeAt σ v = 2*k) ∧
  (∀ v : Y, (F.graph σ).Reachable (.inr u) (.inr v) → F.Used v)

noncomputable def freeBad (k : ℕ) : Finset A :=
  F.freeCenters (fun u=>¬F.Bad σ k u)

omit [DecidableRel R] in
private theorem residual_preserved (i : A × Bool) (w : Y) (hw : ¬F.Used w)
    (hh : R (host i.1) w) {x : X} {y : Y} (hx : x≠host i.1)
    (he : F.residual σ x y) : (F.replace i w hw hh).residual σ x y := by
  refine ⟨he.1,he.2.1,?_⟩
  rintro ⟨j,hj,hj'⟩
  have hn : j≠i := fun h=>hx (h ▸ hj).symm
  rw [replace_other F i w hw hh j hn] at hj'
  exact he.2.2 ⟨j,hj,hj'⟩

private theorem keep_reach (i : A × Bool) (w : Y) (hw : ¬F.Used w)
    (hh : R (host i.1) w) {u : Y}
    (hout : ¬(F.graph σ).Reachable (.inr u) (.inl (host i.1))) :
    ∀ z, (F.graph σ).Reachable (.inr u) z →
      ((F.replace i w hw hh).graph σ).Reachable (.inr u) z := by
  intro z hz
  obtain H := (reachable_iff_reflTransGen ..).mp hz
  induction H with
  | refl => exact Reachable.rfl
  | @tail a b hab edge ih =>
    have hreach := (reachable_iff_reflTransGen ..).mpr hab
    have hreachB := hreach.trans edge.reachable
    have enew : ((F.replace i w hw hh).graph σ).Adj a b := by
      rcases a with a|a <;> rcases b with b|b
      · exact edge
      · exact residual_preserved F σ i w hw hh (fun h=>hout (h ▸ hreach)) edge
      · exact residual_preserved F σ i w hw hh (fun h=>hout (h ▸ hreachB)) edge
      · exact edge
    exact (ih hreach).trans enew.reachable

private theorem bad_has_left_neighbor (k : ℕ) (hk : 0<k) (u : Y) (hu : F.Bad σ k u) :
    ∃ x : X, F.residual σ x u := by
  classical
  let H := F.graph σ
  let _ : DecidableRel H.Adj := Classical.decRel _
  have h := hu.1 (.inr u) Reachable.rfl
  have hp : 0 < F.degreeAt σ (.inr u) := by omega
  change 0 < H.degree (.inr u) at hp
  obtain ⟨q,hq⟩ := (H.degree_pos_iff_exists_adj (.inr u)).mp hp
  cases q with
  | inl q => exact ⟨q,hq⟩
  | inr q => exact False.elim hq

/-- Chang et al., Lemma 3.2: a maximizing link family has at least k
free links if an all-linked 2k-regular residual component exists. -/
theorem free_links_bound (k : ℕ) (hk : 0<k)
    (hd : ∀ a, (leftNeighbors R (host a)).card = 2*k+1)
    (hr : ∀ a y, R (host a) y → σ y≠host a)
    (hmax : ∀ F' : SliceLinks R host, (F'.freeBad σ k).card ≤ (F.freeBad σ k).card)
    {u : Y} (hu : F.Bad σ k u) : k≤(F.freeBad σ k).card := by
  classical
  obtain ⟨i,hi⟩ := hu.2 u Reachable.rfl
  let v := host i.1
  have hv : F.degreeAt σ (.inl v)=2*k-1 := by
    rw [F.center_profile σ i.1 (hr i.1),hd i.1]
    omega
  have hout : ¬(F.graph σ).Reachable (.inr u) (.inl v) := by
    intro h
    have h' := hu.1 (.inl v) h
    omega
  by_cases hall : ∀ w, R v w → F.Used w
  · let W := F.leftFin σ v
    have hW : W.card=2*k-1 := (F.degree_left σ v).symm.trans hv
    have h (w : Y) (hw : w∈W) : F.Used w ∧ ¬F.Bad σ k w := by
      have hres := (F.mem_leftFin σ v w).mp hw
      refine ⟨hall w hres.1,?_⟩
      intro hbad
      have hA : (F.graph σ).Adj (.inl v) (.inr w) := hres
      have h := hbad.1 (.inl v) hA.symm.reachable
      omega
    have hb := F.free_count_bound (fun w=>¬F.Bad σ k w) W h
    change W.card ≤ 2*(F.freeBad σ k).card at hb
    omega
  · push Not at hall
    obtain ⟨w,hw,hun⟩ := hall
    let F' := F.replace i w hun hw
    have lostU : ¬F'.Used u := by
      rw [←hi]
      exact F.unlinked_after_replacement i w hun hw
    obtain ⟨x,hxu⟩ := bad_has_left_neighbor F σ k hk u hu
    have hre : (F.graph σ).Reachable (.inr u) (.inl x) := by
      have h : (F.graph σ).Adj (.inl x) (.inr u) := hxu
      exact h.symm.reachable
    let W := (F.leftFin σ x).erase u
    have hW : W.card=2*k-1 := by
      have hm := (F.mem_leftFin σ x u).mpr hxu
      unfold W
      rw [card_erase_of_mem hm,←F.degree_left σ x,hu.1 _ hre]
    have hret (y : Y) (hy : y∈W) : F'.Used y ∧ ¬F'.Bad σ k y := by
      have hm := mem_erase.mp hy
      have hxy : (F.graph σ).Adj (.inl x) (.inr y) :=
        (F.mem_leftFin σ x y).mp hm.2
      have hry := hre.trans hxy.reachable
      obtain ⟨j,hj⟩ := hu.2 y hry
      have hji : j≠i := by intro e; exact hm.1 ((e ▸ hj).symm.trans hi)
      refine ⟨⟨j,?_⟩,?_⟩
      · rw [show F'.endpoint j=F.endpoint j from F.replace_other i w hun hw j hji]
        exact hj
      · intro hbad
        have rn := keep_reach F σ i w hun hw hout (.inr y) hry
        exact lostU (hbad.2 u rn.symm)
    have hb := F'.free_count_bound (fun w=>¬F'.Bad σ k w) W hret
    change W.card ≤ 2*(F'.freeBad σ k).card at hb
    have hm := hmax F'
    omega

/-- Selecting the finite extremum is independent of how the candidate
link family was initially obtained. -/
theorem exists_maximum_free (k : ℕ) (seed : SliceLinks R host) :
    ∃ F₁ : SliceLinks R host, ∀ F' : SliceLinks R host,
      (F'.freeBad σ k).card ≤ (F₁.freeBad σ k).card := by
  classical
  let P (n : ℕ) := ∃ (Q : SliceLinks R host), (Q.freeBad σ k).card=n
  obtain ⟨Q,hQ⟩ := Nat.findGreatest_spec (P:=P) (Finset.card_le_univ (seed.freeBad σ k)) ⟨seed,rfl⟩
  refine ⟨Q,fun F'=>?_⟩
  rw [hQ]
  exact Nat.le_findGreatest (Finset.card_le_univ _) ⟨F',rfl⟩

/-- In a degree-bounded residual component, failure of badness gives a
permitted starting point for the closed-trail labeling. -/
theorem admissible_closed_start (k : ℕ) {u : Y} (h : ¬F.Bad σ k u)
    (hcap : ∀ v, (F.graph σ).Reachable (.inr u) v → F.degreeAt σ v≤2*k) :
    ∃ v, (F.graph σ).Reachable (.inr u) v ∧
      (F.degreeAt σ v<2*k ∨ ∃ y : Y, v=.inr y ∧ ¬F.Used y) := by
  classical
  by_contra! hh
  apply h
  constructor
  · intro v hv
    exact le_antisymm (hcap v hv) ((hh v hv).1)
  · intro v hv
    exact (hh (.inr v) hv).2 v rfl

end AntimagicResearch.RegularEven.SliceLinks

namespace AntimagicResearch.RegularEven

open Finset

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable (R : X → Y → Prop) [DecidableRel R]

/-- View the chosen full-degree vertices as original vertices. -/
def fullCenterIncl {d : ℕ} (S : Finset (Full R d)) : S ↪ X :=
  ⟨fun a=>a.val.val,fun _ _ h=>Subtype.ext (Subtype.ext h)⟩

/-- Complete slice geometry: one real reserved edge at every right vertex,
node-disjoint links, all full-degree left vertices covered, and the
quantitative free-link conclusion. No labels are chosen in this step. -/
theorem exists_even_slice (k : ℕ) (hk : 0<k)
    (rd : ∀ y : Y, load R univ y≤2*k+2) (hY : ∀ y, ∃ x, R x y) :
    ∃ (S : Finset (Full R (2*k+1))) (σ : Y → X)
      (F : SliceLinks R (fullCenterIncl R S)),
      (∀ y, R (σ y) y) ∧
      (∀ c : S, ∀ y, R c.val.val y → σ y≠c.val.val) ∧
      (∀ x : X, (leftNeighbors R x).card=2*k+1 →
        (∃ c : S, c.val.val=x) ∨ ∃ y, σ y=x) ∧
      (∀ u, F.Bad σ k u → k≤(F.freeBad σ k).card) := by
  classical
  obtain ⟨S,f0,m,σ,hadj,_,hσ,hcenter⟩ :=
    covering_reservation R (d:=2*k+1) (by omega) (by simpa [Nat.add_assoc] using rd) hY
  let e := fullCenterIncl R S
  let F0 : SliceLinks R e := ⟨f0.endpoints,f0.adjacent⟩
  obtain ⟨F,hF⟩ := SliceLinks.exists_maximum_free σ k F0
  refine ⟨S,σ,F,hσ,hcenter,?_,?_⟩
  · intro x hx
    let xx : Full R (2*k+1) := ⟨x,hx⟩
    by_cases he : xx∈S
    · exact Or.inl ⟨⟨xx,he⟩,rfl⟩
    · exact Or.inr ⟨m ⟨xx,he⟩,(hadj ⟨xx,he⟩).2⟩
  · intro u hu
    exact F.free_links_bound σ k hk (fun a=>a.val.prop) hcenter hF hu

end AntimagicResearch.RegularEven
