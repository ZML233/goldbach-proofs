import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Range
import Mathlib.Tactic.Linarith
set_option maxHeartbeats 2300000 in

theorem Conjectures.Goldbach.TmTernaryMinimalInconsistentFamilies : (by
  exact
    ∀ h : ℕ, 1 ≤ h →
      let extreme := fun m : ℕ =>
        ∃ (X : Fin m → List Bool) (c : Fin m → Fin 3),
          Function.Injective X ∧ (∀ i, (X i).length = h+1) ∧
          let ok := fun (f : List Bool → Bool) (i : Fin m) =>
            (((List.range (h+1)).filter (fun j => f ((X i).take (j+1)))).length % 3) = (c i).val
          (¬ ∃ f, ∀ i, ok f i) ∧ (∀ i, ∃ f, ∀ j, j ≠ i → ok f j)
      (∀ m, extreme m → m ≤ 2^h) ∧ extreme (2^h)) := by
  classical
  intro h hh extreme
  constructor
  · rintro m ⟨X,c,hinj,hlen,hbad,hdel⟩
    have head (i j : Fin m) : (X i).headD false = (X j).headD false := by
      by_contra ne
      obtain ⟨u,hu⟩ := hdel i
      obtain ⟨v,hv⟩ := hdel j
      let f := fun w : List Bool => if w.headD false = (X i).headD false then v w else u w
      apply hbad
      refine ⟨f,?_⟩
      intro k
      have he (r : ℕ) : ((X k).take (r+1)).headD false = (X k).headD false := by
        cases X k <;> rfl
      by_cases t : (X k).headD false = (X i).headD false
      · have nk : k ≠ j := by rintro rfl; exact ne t.symm
        simpa only [f,he,t,↓reduceIte] using hv k nk
      · have nk : k ≠ i := by rintro rfl; exact t rfl
        simpa only [f,he,ite_eq_right t] using hu k nk
    let g : Fin m → List.Vector Bool h := fun i => ⟨(X i).tail, by simp [hlen]⟩
    have recov (i : Fin m) : (X i).headD false :: (g i).toList = X i := by
      change (X i).headD false :: (X i).tail = X i
      have := hlen i
      cases hw : X i with
      | nil => rw [hw] at this; simp at this
      | cons => rfl
    have hi : Function.Injective g := by
      intro i j he
      apply hinj
      exact (recov i).symm.trans (by rw [head i j,he,recov])
    simpa using Fintype.card_le_of_injective g hi
  · let votes := fun (f : List Bool → Bool) (w : List Bool) =>
      ((List.range (w.length+1)).filter (fun j => f (w.take j))).length
    let score := fun (w : List Bool) => (w.filter id).length
    have vs (f : List Bool → Bool) (a : Bool) (w : List Bool) :
        votes f (a::w) = (f []).toNat + votes (fun v => f (a::v)) w := by
      unfold votes
      rw [List.length_cons,List.range_succ_eq_map]
      cases he : f [] <;> simp [he,List.filter_map,Function.comp_def,Nat.add_comm]
    have sc (a : Bool) (w : List Bool) : score (a::w) = a.toNat + score w := by
      cases a <;> simp [score,Nat.add_comm]
    have adversary (l : ℕ) (f : List Bool → Bool) :
        ∃ w : List Bool, w.length = l ∧ (votes f w) % 3 ≠ (score w + 2) % 3 := by
      induction l generalizing f with
      | zero =>
        refine ⟨[], rfl, ?_⟩
        cases he : f [] <;> simp [votes,score,he]
      | succ l ih =>
        obtain ⟨w,hw,hne⟩ := ih (fun v => f (f [] :: v))
        refine ⟨f [] :: w,by simp [hw],?_⟩
        rw [vs,sc]
        generalize f [] = z at *
        cases z <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
    have can (w : List Bool) (t : ℕ) :
        ∃ f, ∀ z, List.length z = w.length → (t % 3 ≠ 0 ∨ z ≠ w) →
          (t + votes f z) % 3 = (score z + 2) % 3 := by
      induction w generalizing t with
      | nil =>
        refine ⟨fun _ => decide (t % 3 = 1),?_⟩
        intro z hz ht
        obtain rfl : z = [] := List.length_eq_zero_iff.mp hz
        simp only [ne_eq,not_true_eq_false,or_false] at ht
        by_cases h : t % 3 = 1 <;> simp [votes,score,h] <;> omega
      | cons a w ih =>
        let u := if t % 3 = 0 then a else decide (t % 3 = 1)
        let next := fun b : Bool => t+u.toNat+3-b.toNat
        choose g hg using fun b : Bool => ih (next b)
        let F := fun z : List Bool => match z with | [] => u | b::v => g b v
        refine ⟨F,?_⟩
        rintro (_|⟨b,z⟩) hz ht
        · simp at hz
        simp only [List.length_cons,Nat.succ.injEq] at hz
        have hu : (next b) % 3 ≠ 0 ∨ z ≠ w := by
          by_cases h : z = w
          · subst z
            cases a <;> cases b <;> by_cases h0 : t % 3 = 0 <;>
              by_cases h1 : t % 3 = 1 <;> simp [next,u,h0,h1] at ht ⊢ <;> omega
          · exact .inr h
        have hv := hg b z hz hu
        rw [vs F b z,sc b z]
        change (t+(u.toNat + votes (g b) z)) % 3 = _
        unfold next at hv
        cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] at * <;> omega
    let e : Fin (2^h) ≃ List.Vector Bool h := Fintype.equivOfCardEq (by simp)
    let w := fun i => (e i).toList
    have he (i) : (w i).length = h := (e i).2
    have hi : Function.Injective w := List.Vector.toList_injective.comp e.injective
    refine ⟨fun i => false :: w i, fun i => ⟨(score (w i)+2) % 3,by omega⟩,
      fun i j h => hi (List.cons.inj h).2,fun i => by simp [he],?_⟩
    intro ok
    have ho (f : List Bool → Bool) (i) :
        ok f i ↔ votes (fun v => f (false::v)) (w i) % 3 = (score (w i)+2) % 3 := by
      simp only [ok,votes,he,List.take_succ_cons]
    constructor
    · rintro ⟨f,hf⟩
      obtain ⟨z,hz,hn⟩ := adversary h (fun v => f (false::v))
      obtain ⟨i,heq⟩ := e.surjective ⟨z,hz⟩
      have hwi : w i = z := congrArg List.Vector.toList heq
      apply hn
      rw [← hwi]
      exact (ho _ _).mp (hf i)
    · intro i
      obtain ⟨f,hf⟩ := can (w i) 0
      refine ⟨fun z => f z.tail,?_⟩
      intro j hj
      apply (ho (fun z => f z.tail) j).mpr
      simpa using hf (w j) (by rw [he,he]) (.inr (fun h => hj (hi h)))
