import Mathlib
/- An observation profile at depth t is a function on words of length at least t.
Restriction drops one level. Until complete forgetting each restriction loses
at least one profile. The proof works for arbitrary input and output types. -/
namespace FutureProfiles
open Finset
theorem threshold {S A B : Type*} [Fintype S] [Nonempty S]
    (D : S → A → S) (W : S → B)
    (forget : ℕ → Prop)
    (spec : ∀ t, forget t ↔ ∀ w : List A, t ≤ w.length → ∀ p q,
      W (w.foldl D p) = W (w.foldl D q))
    (h : ∃ d, forget d) : forget (Fintype.card S - 1) := by
  classical
  let F := fun (t : ℕ) (p : S) (w : List A) (_ : t ≤ w.length) => W (w.foldl D p)
  let C := fun t => univ.image (F t)
  let cut := fun (t : ℕ) (f : ∀ w : List A, t ≤ w.length → B)
    (w : List A) (hw : t+1 ≤ w.length) => f w (by omega)
  have dec (t) (bad : ¬forget t) : (C (t+1)).card < (C t).card := by
    have e : C (t+1) = (C t).image (cut t) := by
      simp only [C, image_image]
      rfl
    rw [e]
    refine lt_of_le_of_ne card_image_le (fun eq => bad ?_)
    have inj := card_image_iff.mp eq
    have down (j : ℕ) (hj : t ≤ j) (h' : forget (j+1)) : forget j := by
      apply (spec j).mpr
      intro w hw p q
      let u := w.take (j-t)
      let r := w.drop (j-t)
      have hu : u.length = j-t := List.length_take_of_le (by omega)
      have hr : t ≤ r.length := by simp [r]; omega
      have eqw : F t (u.foldl D p) = F t (u.foldl D q) := by
        refine inj (mem_image_of_mem _ (mem_univ _)) (mem_image_of_mem _ (mem_univ _)) ?_
        funext v hv
        simpa [cut,F,List.foldl_append] using (spec _).mp h' (u ++ v)
          (by rw [List.length_append]; omega) p q
      have eq0 := congrFun (congrFun eqw r) hr
      simpa only [F, ← List.foldl_append, show u ++ r = w from List.take_append_drop _ _] using eq0
    obtain ⟨d,hd⟩ := h
    have big : forget (t+d) := (spec _).mpr fun w hw => (spec _).mp hd w (by omega)
    suffices back : ∀ k : ℕ, t ≤ k → forget k → forget t from back _ (by omega) big
    intro k hk hf
    induction k, hk using Nat.le_induction with
    | base => exact hf
    | succ k hk ih => exact ih (down k hk hf)
  let d := Nat.find h
  have cost (t : ℕ) (ht : t ≤ d) : t + (C t).card ≤ Fintype.card S := by
    induction t with
    | zero => simpa [C] using (card_image_le (s := univ) (f := F 0))
    | succ t ih =>
      have hlt := dec t (Nat.find_min h ht)
      specialize ih (by omega)
      omega
  have hc := cost d le_rfl
  obtain ⟨p⟩ := ‹Nonempty S›
  have pos : 0 < (C d).card := card_pos.mpr ⟨F d p,mem_image_of_mem _ (mem_univ p)⟩
  exact (spec _).mpr fun w hw => (spec d).mp (Nat.find_spec h) w (by omega)
end FutureProfiles

theorem Conjectures.Goldbach.TmFiniteHistorySuffixThreshold : (by
  exact
    ∀ n : ℕ, 1 ≤ n →
      let forget := fun (D : Fin n → Bool → Fin n) (W : Fin n → Bool) (d : ℕ) =>
        ∀ (w : List Bool), d ≤ w.length → ∀ p q, W (w.foldl D p) = W (w.foldl D q)
      (∀ D W, (∃ d, forget D W d) → forget D W (n-1)) ∧
      (∃ D W, ∀ d, (forget D W d ↔ n-1 ≤ d))) := by
  intro n hn forget
  letI : NeZero n := ⟨by omega⟩
  constructor
  · intro D W h
    simpa using (FutureProfiles.threshold D W (forget D W) (fun _ => Iff.rfl) h)
  · let D := fun (p : Fin n) (_ : Bool) => (⟨p.val-1,by omega⟩ : Fin n)
    let W := fun p : Fin n => decide (p.val = 0)
    have ev (w : List Bool) (p : Fin n) : (w.foldl D p).val = p.val - w.length := by
      induction w generalizing p with
      | nil => simp
      | cons a w ih =>
        rw [List.foldl_cons,ih,List.length_cons]
        simp only [D]
        omega
    refine ⟨D,W,fun t => ⟨fun h => ?_,fun ht w hw p q => ?_⟩⟩
    · have hh := h (List.replicate t false) (by simp) ⟨n-1,by omega⟩ ⟨0,by omega⟩
      simp only [W,ev,List.length_replicate,decide_eq_decide] at hh
      simp at hh
      omega
    · simp only [W,ev]
      rw [Nat.sub_eq_zero_of_le (by omega : p.val ≤ w.length),
        Nat.sub_eq_zero_of_le (by omega : q.val ≤ w.length)]
