import Mathlib

/- Prove consistent bounded predecessor search. -/

section
namespace PRD
variable {k : ℕ}
abbrev C (k : ℕ) := Fin k × (ℤ → Bool)
abbrev S (k : ℕ) := Fin k × Bool
abbrev A (k : ℕ) := Bool × Bool × Fin k
abbrev M (k : ℕ) := S k → Option (A k)
abbrev B (k : ℕ) := Set (S k × A k)
def step (T : M k) (x : C k) :=
  (T (x.1,x.2 0)).map fun (b,r,s) =>
    let d : ℤ := if r then 1 else -1
    (s,fun i : ℤ => if i+d = 0 then b else x.2 (i+d))
def run (T : M k) (x : C k) (t : ℕ) :=
  Nat.rec (motive := fun _ => Option (C k)) (some x) (fun _ z => z.bind (step T)) t
def covers (T : M k) (U : B k) := ∀ u a, (u,a) ∈ U → T u = some a
abbrev Al (k : ℕ) := S k → Option (A k) → Prop
def good (allow : Al k) (T : M k) := ∀ u, allow u (T u)
def back (allow : Al k) (y : C k) (t : ℕ) :=
  Nat.rec (motive := fun _ => C k → B k → Prop)
    (fun x U => x = y ∧ U = ∅)
    (fun _ R x U => R x U ∨
      ∃ (z : C k) (V : B k) (u : S k) (r : Bool),
      let d : ℤ := if r then 1 else -1
      let a : A k := (z.2 (-d),r,z.1)
      R z V ∧ allow u (some a) ∧ (∀ c, (u,c) ∈ V → c = a) ∧
      x = (u.1,fun i : ℤ => if i = 0 then u.2 else z.2 (i-d)) ∧
      U = insert (u,a) V) t
end PRD
end

section
namespace PRD
open Finset
variable {k : ℕ}

private def prevPair (p : (S k × Bool) × C k × B k) : C k × B k :=
  let d : ℤ := if p.1.2 then 1 else -1
  let u := p.1.1
  let z := p.2.1
  let a : A k := (z.2 (-d),p.1.2,z.1)
  ((u.1,fun i : ℤ => if i = 0 then u.2 else z.2 (i-d)), insert (u,a) p.2.2)

open scoped Classical in
private noncomputable def hist (y : C k) : ℕ → Finset (C k × B k)
  | 0 => {(y,∅)}
  | n+1 => insert (y,∅) ((univ ×ˢ hist y n).image prevPair)

private lemma hist_mono (y : C k) (n : ℕ) : hist y n ⊆ hist y (n+1) := by
  classical
  induction n with
  | zero => simp [hist]
  | succ n ih =>
    rw [hist,hist]
    intro z hz
    rcases mem_insert.mp hz with rfl | hx
    · exact mem_insert_self _ _
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
    exact mem_insert_of_mem (mem_image.mpr ⟨w,mem_product.mpr
      ⟨mem_univ _,ih (mem_product.mp hw).2⟩,rfl⟩)

private lemma sub_hist (allow : Al k) (y : C k) (n : ℕ) :
    ∀ x U, back allow y n x U → (x,U) ∈ hist y n := by
  classical
  induction n with
  | zero =>
    intro x U hx
    change x = y ∧ U = ∅ at hx
    simp [hist,hx.1,hx.2]
  | succ n ih =>
    intro x U hx
    rcases hx with h | ⟨z,V,u,r,hz,_,_,rfl,rfl⟩
    · exact hist_mono y n (ih x U h)
    rw [hist]
    exact mem_insert_of_mem (mem_image.mpr ⟨((u,r),z,V),
      mem_product.mpr ⟨mem_univ _,ih z V hz⟩,rfl⟩)

private lemma bound_hist (y : C k) (n : ℕ) :
    (hist y n).card ≤ ∑ i ∈ range (n+1), (4*k)^i := by
  classical
  induction n with
  | zero => simp [hist]
  | succ n ih =>
    rw [hist,sum_range_succ' _ (n+1)]
    simp only [pow_succ,pow_zero,← sum_mul]
    refine (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans ?_) 1)
    rw [card_product,card_univ]
    have he : Fintype.card (S k × Bool) = 4*k := by simp [S];ring
    rw [he,mul_comm]
    exact Nat.mul_le_mul_right _ ih

theorem count {k : ℕ} (allow : Al k) (y : C k) (n : ℕ) :
    let W : Set (C k × B k) := {w | back allow y n w.1 w.2}
    W.Finite ∧ W.ncard ≤ ∑ i ∈ Finset.range (n+1), (4*k)^i := by
  let W : Set (C k × B k) := {w | back allow y n w.1 w.2}
  have hs : W ⊆ (hist y n : Set (C k × B k)) := fun w hw =>
    sub_hist allow y n w.1 w.2 hw
  have hf := (hist y n).finite_toSet
  exact ⟨hf.subset hs,(Set.ncard_le_ncard hs hf).trans (by
    rw [Set.ncard_coe_finset];exact bound_hist y n)⟩

end PRD
end

section
namespace PRD

theorem regular {k : ℕ} (allow : Al k) (y : C k) (h : ∀ u, ∃ a, allow u a)
    (n : ℕ) (x : C k) (U : B k) (hb : back allow y n x U) :
    ∃ T : M k, good allow T ∧ covers T U := by
  classical
  induction n generalizing x U with
  | zero =>
    change x = y ∧ U = ∅ at hb
    choose T hT using h
    exact ⟨T,hT,by rw [hb.2]; simp [covers]⟩
  | succ n ih =>
    rcases hb with hb | ⟨z,V,u,r,hz,ha,hc,_,hU⟩
    · exact ih x U hb
    obtain ⟨T,hT,hV⟩ := ih z V hz
    let a : A k := (z.2 (-(if r then 1 else -1)),r,z.1)
    refine ⟨Function.update T u (some a),?_,?_⟩
    · intro v
      by_cases hv : v = u
      · subst v
        rw [Function.update_self]
        exact ha
      · rw [Function.update_of_ne hv]
        exact hT v
    · intro v b hb
      rw [hU] at hb
      rcases Set.mem_insert_iff.mp hb with hnew | hold
      · obtain ⟨hvu,hba⟩ := Prod.mk.inj hnew
        subst v
        rw [Function.update_self,hba]
      · by_cases hv : v = u
        · subst v
          rw [Function.update_self,hc b hold]
        · rw [Function.update_of_ne hv]
          exact hV v b hold

end PRD
end

section
namespace PRD

theorem inverse {k : ℕ} (allow : Al k) (T : M k) (h : good allow T)
    (x z : C k) (V : B k) (hc : covers T V) :
    step T x = some z ↔ ∃ (u : S k) (r : Bool),
      let d : ℤ := if r then 1 else -1
      let a : A k := (z.2 (-d),r,z.1)
      allow u (some a) ∧ (∀ c, (u,c) ∈ V → c = a) ∧
      x = (u.1,fun i : ℤ => if i = 0 then u.2 else z.2 (i-d)) ∧
      covers T (insert (u,a) V) := by
  constructor
  · intro hs
    unfold step at hs
    obtain ⟨⟨b,r,s⟩,ht,rfl⟩ := Option.map_eq_some_iff.mp hs
    refine ⟨(x.1,x.2 0),r,?_⟩
    simp only [neg_add_cancel,ite_true,sub_add_cancel]
    refine ⟨ht ▸ h _,fun c hv => Option.some.inj ((hc _ _ hv).symm.trans ht),?_,?_⟩
    · refine Prod.ext rfl ?_
      funext i
      by_cases hi : i = 0 <;> simp [hi]
    · intro u c hu
      rcases Set.mem_insert_iff.mp hu with huc | hv
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj huc
        exact ht
      exact hc _ _ hv
  · rintro ⟨u,r,_,_,rfl,hc'⟩
    let d : ℤ := if r then 1 else -1
    have ht := hc' u (z.2 (-d),r,z.1) (Set.mem_insert _ _)
    unfold step
    simp only [ite_true,Prod.mk.eta,ht,Option.map_some]
    refine congrArg some (Prod.ext rfl ?_)
    funext i
    change (if i+d = 0 then z.2 (-d) else
      (if i+d = 0 then u.2 else z.2 (i+d-d))) = z.2 i
    by_cases hi : i+d = 0
    · rw [ite_eq_left hi,show -d = i by omega]
    simp [hi]

end PRD
end

section
namespace PRD
variable {k : ℕ}
theorem first (T : M k) (x : C k) (j : ℕ) :
    run T x (j+1) = (step T x).bind (fun z => run T z j) := by
  induction j with
  | zero => change step T x = _; cases step T x <;> rfl
  | succ j ih =>
    change (run T x (j+1)).bind _ = _
    rw [ih]
    cases step T x <;> rfl
theorem front (T : M k) (x y : C k) (j : ℕ) :
    run T x (j+1) = some y ↔ ∃ z, step T x = some z ∧ run T z j = some y := by
  rw [first]
  cases step T x <;> simp
theorem stable (T : M k) (y : C k) (n : ℕ)
    (hs : ∀ x, (∃ j ≤ n+1, run T x j = some y) → ∃ j ≤ n, run T x j = some y) :
    ∀ x, (∃ j, run T x j = some y) ↔ ∃ j ≤ n, run T x j = some y := by
  intro x
  constructor
  · rintro ⟨j,hj⟩
    induction j generalizing x with
    | zero => exact ⟨0,Nat.zero_le _,hj⟩
    | succ j ih =>
      obtain ⟨z,hz,hr⟩ := (front T x y j).mp hj
      obtain ⟨t,ht,h⟩ := ih z hr
      exact hs x ⟨t+1,Nat.succ_le_succ ht,(front T x y t).mpr ⟨z,hz,h⟩⟩
  · rintro ⟨j,_,h⟩
    exact ⟨j,h⟩
end PRD
end

section
namespace PRD
theorem reach {k : ℕ} (allow : Al k) (y : C k) (n : ℕ) (T : M k) (x : C k) (h : good allow T) :
    (∃ j ≤ n, run T x j = some y) ↔ ∃ U : B k, back allow y n x U ∧ covers T U := by
  induction n generalizing x with
  | zero =>
    constructor
    · rintro ⟨j,hj,hr⟩
      obtain rfl : j = 0 := by omega
      exact ⟨∅,⟨Option.some.inj hr,rfl⟩,fun u a ha => False.elim ha⟩
    · rintro ⟨U,hb,_⟩
      change x = y ∧ _ at hb
      rw [hb.1]
      exact ⟨0,le_rfl,rfl⟩
  | succ n ih =>
    constructor
    · rintro ⟨j,hj,hr⟩
      cases j with
      | zero =>
        obtain ⟨V,hb,hc⟩ := (ih x).mp ⟨0,Nat.zero_le _,hr⟩
        exact ⟨V,Or.inl hb,hc⟩
      | succ j =>
        obtain ⟨z,hz,hr'⟩ := (front T x y j).mp hr
        obtain ⟨V,hb,hc⟩ := (ih z).mp ⟨j,Nat.le_of_succ_le_succ hj,hr'⟩
        obtain ⟨u,r,ha,hv,he,hc'⟩ := (PRD.inverse allow T h x z V hc).mp hz
        exact ⟨_,Or.inr ⟨z,V,u,r,hb,ha,hv,he,rfl⟩,hc'⟩
    · rintro ⟨U,hb,hc⟩
      rcases hb with hb | ⟨z,V,u,r,hb,ha,hv,he,rfl⟩
      · obtain ⟨j,hj,hr⟩ := (ih x).mpr ⟨U,hb,hc⟩
        exact ⟨j,by omega,hr⟩
      · have hc' : covers T V := fun p b hp => hc p b (Set.mem_insert_of_mem _ hp)
        obtain ⟨j,hj,hr⟩ := (ih z).mpr ⟨V,hb,hc'⟩
        exact ⟨j+1,Nat.succ_le_succ hj,(front T x y j).mpr
          ⟨z,(PRD.inverse allow T h x z V hc').mpr ⟨u,r,ha,hv,he,hc⟩,hr⟩⟩
end PRD
end

section
open PRD

theorem Conjectures.Goldbach.TmConsistentPredecessors : (by
  classical
  exact
    ∀ (k : ℕ),
    let C := Fin k × (ℤ → Bool)
    let S := Fin k × Bool
    let A := Bool × Bool × Fin k
    let M := S → Option A
    let B := Set (S × A)
    let step := fun (T : M) (x : C) =>
      (T (x.1,x.2 0)).map fun (b,r,s) =>
        let d : ℤ := if r then 1 else -1
        (s,fun i : ℤ => if i+d = 0 then b else x.2 (i+d))
    let run := fun (T : M) (x : C) (t : ℕ) =>
      Nat.rec (motive := fun _ => Option C) (some x) (fun _ z => z.bind (step T)) t
    let covers := fun (T : M) (U : B) => ∀ u a, (u,a) ∈ U → T u = some a
    ∀ (allow : S → Option A → Prop) (y : C),
    (∀ u, ∃ a, allow u a) →
    let good := fun T : M => ∀ u, allow u (T u)
    let back := fun t : ℕ =>
      Nat.rec (motive := fun _ => C → B → Prop)
        (fun x U => x = y ∧ U = ∅)
        (fun _ R x U => R x U ∨
          ∃ (z : C) (V : B) (u : S) (r : Bool),
          let d : ℤ := if r then 1 else -1
          let a : A := (z.2 (-d),r,z.1)
          R z V ∧ allow u (some a) ∧ (∀ c, (u,c) ∈ V → c = a) ∧
          x = (u.1,fun i : ℤ => if i = 0 then u.2 else z.2 (i-d)) ∧
          U = insert (u,a) V) t
    ∀ n : ℕ,
      (let W : Set (C × B) := {w | back n w.1 w.2}
       W.Finite ∧ W.ncard ≤ ∑ i ∈ Finset.range (n+1), (4*k)^i) ∧
      (∀ (T : M) (x : C), good T →
        ((∃ j ≤ n, run T x j = some y) ↔ ∃ U : B, back n x U ∧ covers T U)) ∧
      ((∀ x U, back (n+1) x U → ∃ V : B, V ⊆ U ∧ back n x V) →
        (∀ (T : M) (x : C), good T →
          ((∃ j, run T x j = some y) ↔ ∃ j ≤ n, run T x j = some y)) ∧
        ∀ x : C, ((∃ T : M, good T ∧ ∃ j, run T x j = some y) ↔ ∃ U : B, back n x U))) := by

  intro k C S A M B step run covers allow y hall good back n
  refine ⟨PRD.count allow y n,PRD.reach allow y n,?_⟩
  intro hs
  have hh (T : M) (x : C) (h : good T) :
      (∃ j, run T x j = some y) ↔ ∃ j ≤ n, run T x j = some y := by
    apply PRD.stable T y n _ x
    intro z hz
    obtain ⟨U,hb,hc⟩ := (PRD.reach allow y (n+1) T z h).mp hz
    obtain ⟨V,hv,hb'⟩ := hs z U hb
    exact (PRD.reach allow y n T z h).mpr ⟨V,hb',fun u a ha => hc u a (hv ha)⟩
  refine ⟨hh,?_⟩
  intro x
  constructor
  · rintro ⟨T,h,hz⟩
    obtain ⟨U,hb,_⟩ := (PRD.reach allow y n T x h).mp ((hh T x h).mp hz)
    exact ⟨U,hb⟩
  · rintro ⟨U,hb⟩
    obtain ⟨T,h,hc⟩ := PRD.regular allow y hall n x U hb
    exact ⟨T,h,(hh T x h).mpr ((PRD.reach allow y n T x h).mpr ⟨U,hb,hc⟩)⟩
end
