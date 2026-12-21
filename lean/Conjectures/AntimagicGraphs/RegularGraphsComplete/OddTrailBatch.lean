import Conjectures.AntimagicGraphs.RegularGraphsComplete.OddTrailLabels

namespace AntimagicResearch.RegularOdd
open SimpleGraph Set

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
variable (U W : Set V) (hUW : Disjoint U W)
variable (hB : ∀ {u v}, G.Adj u v → (u  ∈  U ∧ v  ∈  W) ∨ (v  ∈  U ∧ u  ∈  W))

def trailSet (T : List (Trail G)) : Set (Sym2 V) := {e | e  ∈  bag G T}

def Packed (A : List (Trail G)) (D : Set ℕ) (c : ℕ) : Prop :=
  ∃ f : Sym2 V → ℕ, Set.BijOn f (trailSet A) D ∧ ∀ t ∈ A, WalkGood U t.p f c

theorem bag_append (A B : List (Trail G)) : bag G (A++B) = bag G A ++ bag G B :=
  List.flatMap_append ..

theorem edge_mem_trailSet {A : List (Trail G)} {t : Trail G}
    (ht : t ∈ A) : t.p.edgeSet ⊆ trailSet A := fun _ h => List.mem_flatMap.mpr ⟨t,ht,h⟩

theorem packed_singleton {f : Sym2 V → ℕ} {t : Trail G} {R : Set ℕ} {c : ℕ}
    (h : Set.BijOn f t.p.edgeSet R) (h' : WalkGood U t.p f c) :
    Packed U [t] R c := by
  have hs : trailSet [t] = t.p.edgeSet := by
    ext e; simp [trailSet,bag,Trail.edges]
  refine ⟨f,hs.symm ▸ h,?_⟩
  intro a ha
  have he : a=t := List.mem_singleton.mp ha
  subst a
  exact h'

theorem packed_perm {A B : List (Trail G)} {D : Set ℕ} {c : ℕ}
    (h : A.Perm B) (hP : Packed U A D c) : Packed U B D c := by
  have hs : trailSet A = trailSet B := Set.ext (fun _ => (h.flatMap_right (Trail.edges G)).mem_iff)
  obtain ⟨f,hf,hg⟩ := hP
  exact ⟨f,hs ▸ hf,fun t ht => hg t (h.mem_iff.mpr ht)⟩

theorem packed_append {A B : List (Trail G)} {D E : Set ℕ} {c : ℕ}
    (hND : (bag G (A++B)).Nodup) (hDE : Disjoint D E)
    (hA : Packed U A D c) (hB : Packed U B E c) :
    Packed U (A++B) (D∪E) c := by
  classical
  have hh : (bag G A).Disjoint (bag G B) :=
    (List.nodup_append'.mp (by simpa only [bag_append] using hND)).2.2
  have hAB : Disjoint (trailSet A) (trailSet B) := Set.disjoint_left.mpr hh
  obtain ⟨f,hf,hf'⟩ := hA
  obtain ⟨g,hg,hg'⟩ := hB
  let q := (trailSet A).piecewise f g
  have hq₁ : EqOn f q (trailSet A) := fun _ h => (Set.piecewise_eq_of_mem _ _ _ h).symm
  have hq₂ : EqOn g q (trailSet B) := fun _ h =>
    (Set.piecewise_eq_of_notMem _ _ _ (fun h' => Set.disjoint_left.mp hAB h' h)).symm
  have hb₁ := hf.congr hq₁
  have hb₂ := hg.congr hq₂
  have hq : InjOn q (trailSet A ∪ trailSet B) := by
    intro e he a ha h
    rcases he with he | he <;> rcases ha with ha | ha
    · exact hb₁.injOn he ha h
    · exact False.elim (Set.disjoint_left.mp hDE (hb₁.mapsTo he) (h.symm ▸ hb₂.mapsTo ha))
    · exact False.elim (Set.disjoint_left.mp hDE (hb₁.mapsTo ha) (h ▸ hb₂.mapsTo he))
    · exact hb₂.injOn he ha h
  have hs : trailSet (A++B) = trailSet A ∪ trailSet B := by
    ext e; simp [trailSet,bag_append]
  refine ⟨q,hs.symm ▸ hb₁.union hb₂ hq,?_⟩
  intro t ht
  rcases List.mem_append.mp ht with ha | hb
  · exact (hf' t ha).congr U (fun _ he => hq₁ (edge_mem_trailSet ha he))
  · exact (hg' t hb).congr U (fun _ he => hq₂ (edge_mem_trailSet hb he))

include hUW hB in
theorem packed_odd_single (t : Trail G) (ho : Odd t.p.length)
    (s l c : ℕ) (hs : 1  ≤  s) (hl : s+t.p.length ≤ l+1) (b : Bool)
    (hc : c=s+l ∨ (b=false ∧ c=s+l+1)) :
    Packed U [t] (EdgeWindow.used b s l t.p.length) c := by
  classical
  by_cases hb : b=true ↔ t.first ∈ U
  · obtain ⟨f,hf,hg⟩ := label_single U W hUW hB s l c hs t hl b hb hc
    exact packed_singleton U hf hg
  · let t' : Trail G := ⟨t.last,t.first,t.p.reverse,t.isTrail.reverse _,
      by simpa [Walk.not_nil_iff_lt_length] using t.notNil⟩
    have hrev : t'.p.length=t.p.length := Walk.length_reverse _
    have hflip := odd_end_side U W hUW hB t.p ho
    have hb' : b=true ↔ t'.first ∈ U := by
      change b=true ↔ t.last ∈ U
      rw [hflip]
      tauto
    obtain ⟨f,hf,hg⟩ := label_single U W hUW hB s l c hs t' (by rw [hrev]; exact hl) b hb' hc
    have hd : t'.p.edgeSet=t.p.edgeSet := Walk.edgeSet_reverse _
    rw [hrev,hd] at hf
    exact packed_singleton U hf (WalkGood.reverse U hg)

private theorem packed_empty (U : Set V) {s l c : ℕ} (h : l<s) :
    Packed (G:=G) U [] (Icc s l) c := by
  refine ⟨fun _ => 0,⟨?_,?_,?_⟩,?_⟩
  · intro e he; simp [trailSet,bag] at he
  · intro e he; simp [trailSet,bag] at he
  · intro n hn
    have h₁ := hn.1
    have h₂ := hn.2
    omega
  · intro t ht; simp at ht

theorem length_bag_cons (t : Trail G) (T : List (Trail G)) :
    (bag G (t::T)).length = t.p.length + (bag G T).length := by
  simp [bag,Trail.edges]

include hUW hB in
theorem label_odd_batch (T : List (Trail G)) (s l : ℕ) (hs : 1  ≤  s)
    (hLen : s+(bag G T).length=l+1) (hND : (bag G T).Nodup)
    (hOdd : ∀ t ∈ T, Odd t.p.length) :
    Packed U T (Icc s l) (s+l) := by
  induction T using List.twoStepInduction generalizing s l with
  | nil =>
    simp [bag] at hLen
    exact packed_empty U (by omega)
  | singleton t =>
    obtain ⟨a,ha⟩ := (hOdd t (by simp)).exists_bit1
    rw [length_bag_cons] at hLen
    simp only [bag,List.flatMap_nil,List.length_nil,Nat.add_zero,ha] at hLen
    have hFit : s+t.p.length ≤ l+1 := by omega
    obtain ⟨f,hf,hg⟩ := packed_odd_single U W hUW hB t (hOdd t (by simp))
      s l (s+l) hs hFit true (Or.inl rfl)
    have hr : EdgeWindow.remaining true s l t.p.length=∅ := by
      rw [ha,EdgeWindow.odd_high_remaining]
      ext e
      simp only [mem_Icc,mem_empty_iff_false,iff_false]
      omega
    have h := (EdgeWindow.used_remaining true s l t.p.length hs hFit).2
    rw [hr,Set.union_empty] at h
    exact ⟨f,h ▸ hf,hg⟩
  | cons_cons t u R ih _ =>
    have ho₁ := hOdd t (by simp)
    have ho₂ := hOdd u (by simp)
    obtain ⟨a,ha⟩ := ho₁.exists_bit1
    obtain ⟨b,hb⟩ := ho₂.exists_bit1
    rw [length_bag_cons,length_bag_cons,ha,hb] at hLen
    let s₁ := s+a
    let l₁ := l-(a+1)
    let s₂ := s₁+b+1
    let l₂ := l₁-b
    have h01 : EdgeWindow.remaining true s l t.p.length = Icc s₁ l₁ := by
      rw [ha,EdgeWindow.odd_high_remaining]
    have h12 : EdgeWindow.remaining false s₁ l₁ u.p.length = Icc s₂ l₂ := by
      rw [hb,EdgeWindow.odd_low_remaining]
    have ht : s+t.p.length ≤ l+1 := by omega
    have hu : s₁+u.p.length ≤ l₁+1 := by dsimp [s₁,l₁]; omega
    have hs₁ : 1 ≤ s₁ := by dsimp [s₁]; omega
    have hs₂ : 1 ≤ s₂ := by dsimp [s₁,s₂]; omega
    have he₂ : s₂+(bag G R).length=l₂+1 := by dsimp [s₁,s₂,l₁,l₂]; omega
    have hh₂ : s₂+l₂=s+l := by dsimp [s₁,s₂,l₁,l₂]; omega
    have hh₁ : s₁+l₁+1=s+l := by dsimp [s₁,l₁]; omega
    have hND' : (bag G (u::R)).Nodup :=
      (List.nodup_append'.mp (show (t.edges G++bag G (u::R)).Nodup from hND)).2.1
    have hND'' : (bag G R).Nodup :=
      (List.nodup_append'.mp (show (u.edges G++bag G R).Nodup from hND')).2.1
    have hOR : ∀ t ∈ R, Odd t.p.length := fun v hv => hOdd v (by simp [hv])
    have hR := ih s₂ l₂ hs₂ he₂ hND'' hOR
    rw [hh₂,←h12] at hR
    have hU := packed_odd_single U W hUW hB u ho₂ s₁ l₁ (s+l) hs₁ hu false (Or.inr ⟨rfl,hh₁.symm⟩)
    have hT := packed_odd_single U W hUW hB t ho₁ s l (s+l) hs ht true (Or.inl rfl)
    obtain ⟨hd₁,he₁⟩ := EdgeWindow.used_remaining false s₁ l₁ u.p.length hs₁ hu
    obtain ⟨hd₀,he₀⟩ := EdgeWindow.used_remaining true s l t.p.length hs ht
    have hp := packed_append U (A:=[u]) (B:=R) hND' hd₁ hU hR
    rw [he₁,←h01] at hp
    have hq := packed_append U (A:=[t]) (B:=u::R) hND hd₀ hT hp
    rwa [he₀] at hq

include hUW hB in
theorem label_even_prefix (E T : List (Trail G)) (s l : ℕ) (hs : 1  ≤  s)
    (hLen : s+(bag G (E++T)).length=l+1) (hND : (bag G (E++T)).Nodup)
    (hEven : ∀ t ∈ E, Even t.p.length) (hOdd : ∀ t ∈ T, Odd t.p.length) :
    Packed U (E++T) (Icc s l) (s+l) := by
  induction E generalizing s l with
  | nil => exact label_odd_batch U W hUW hB T s l hs hLen hND hOdd
  | cons t E ih =>
    classical
    obtain ⟨a,ha⟩ := even_iff_exists_two_mul.mp (hEven t (by simp))
    change s+(bag G (t::(E++T))).length=l+1 at hLen
    rw [length_bag_cons,ha] at hLen
    have hfit : s+t.p.length ≤ l+1 := by omega
    let b := decide (t.first ∈ U)
    obtain ⟨f,hf,hg⟩ := label_single U W hUW hB s l (s+l) hs t hfit b (by simp [b]) (Or.inl rfl)
    have hh : s+a+(bag G (E++T)).length=l-a+1 := by omega
    have hb : s+a+(l-a)=s+l := by omega
    have hD : (bag G (E++T)).Nodup :=
      (List.nodup_append'.mp (show (t.edges G++bag G (E++T)).Nodup from hND)).2.1
    have hE : ∀ t ∈ E, Even t.p.length := fun p hp => hEven p (by simp [hp])
    have hr := ih (s+a) (l-a) (by omega) hh hD hE
    rw [hb] at hr
    have hrr : EdgeWindow.remaining b s l t.p.length = Icc (s+a) (l-a) := by
      rw [ha,EdgeWindow.even_remaining]
    rw [←hrr] at hr
    obtain ⟨hdisj,hEq⟩ := EdgeWindow.used_remaining b s l t.p.length hs hfit
    have h := packed_append U (A:=[t]) (B:=E++T) hND hdisj (packed_singleton U hf hg) hr
    rwa [hEq] at h

include hUW hB in
theorem label_trail_batch (Q : List (Trail G)) (s l : ℕ) (hs : 1 ≤ s)
    (hLen : s+(bag G Q).length=l+1) (hND : (bag G Q).Nodup) :
    Packed U Q (Icc s l) (s+l) := by
  classical
  let f (t : Trail G) : Bool := decide (Even t.p.length)
  let E := Q.filter f
  let O := Q.filter (fun x => !f x)
  have hperm : (E++O).Perm Q := List.filter_append_perm f Q
  have hp := hperm.flatMap_right (Trail.edges G)
  have hlen : s+(bag G (E++O)).length=l+1 := by
    change s+((E++O).flatMap (Trail.edges G)).length=l+1
    rw [hp.length_eq]
    exact hLen
  have hND' : (bag G (E++O)).Nodup := hp.nodup_iff.mpr hND
  have hE : ∀ t ∈ E, Even t.p.length := fun t ht => of_decide_eq_true (List.mem_filter.mp ht).2
  have hO : ∀ t ∈ O, Odd t.p.length := fun t ht => by
    have h := (List.mem_filter.mp ht).2
    simpa [f,Nat.not_even_iff_odd] using h
  exact packed_perm U hperm (label_even_prefix U W hUW hB E O s l hs hlen hND' hE hO)

end AntimagicResearch.RegularOdd
