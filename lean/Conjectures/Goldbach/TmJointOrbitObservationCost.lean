import Mathlib.Tactic.Choose
import Mathlib.Data.Fin.Basic


theorem Conjectures.Goldbach.TmJointOrbitObservationCost : (by
  exact
    ∀ (n k : ℕ) (Y : Fin n → ℕ → Bool),
      let tail := fun f : ℕ → Bool => ∃ (i : Fin n) (s : ℕ), ∀ t, f t = Y i (s+t)
      let fits := ∃ (D : Fin k → Fin k) (W : Fin k → Bool) (p : Fin n → Fin k),
        ∀ i t, W (Nat.rec (motive := fun _ => Fin k) (p i) (fun _ x => D x) t) = Y i t
      (fits ↔ (∃ e : {f : ℕ → Bool // tail f} → Fin k, Function.Injective e))) := by
  classical
  intro n k Y tail fits
  let S := {f : ℕ → Bool // tail f}
  constructor
  · rintro ⟨D,W,p,h⟩
    let run (i : Fin n) (t : ℕ) := Nat.rec (motive := fun _ => Fin k) (p i) (fun _ x => D x) t
    have desc (f : S) : ∃ i s, ∀ t, f.val t = Y i (s+t) := f.property
    choose i s hi using desc
    refine ⟨fun f => run (i f) (s f),?_⟩
    intro f g eq
    have extn (t : ℕ) : run (i f) (s f+t) = run (i g) (s g+t) := by
      induction t with
      | zero => exact eq
      | succ t ih => exact congrArg D ih
    apply Subtype.ext
    funext t
    rw [hi f t,hi g t,← h,← h]
    exact congrArg W (extn t)
  · rintro ⟨e,he⟩
    let seq (i : Fin n) (s : ℕ) : S := ⟨fun t => Y i (s+t),i,s,fun _ => rfl⟩
    let shift (f : S) : S := ⟨fun t => f.val (t+1),by
      obtain ⟨i,s,h⟩ := f.property
      exact ⟨i,s+1,fun t => by dsimp; rw [h,show s+(t+1)=s+1+t by omega]⟩⟩
    let D (x : Fin k) := if h : ∃ f, e f=x then e (shift h.choose) else x
    let W (x : Fin k) := if h : ∃ f, e f=x then h.choose.val 0 else false
    have hd (f : S) : D (e f)=e (shift f) := by
      have h : ∃ g, e g=e f := ⟨f,rfl⟩
      unfold D
      rw [dite_eq_left h,he h.choose_spec]
    have hw (f : S) : W (e f)=f.val 0 := by
      have h : ∃ g, e g=e f := ⟨f,rfl⟩
      unfold W
      rw [dite_eq_left h,he h.choose_spec]
    refine ⟨D,W,fun i => e (seq i 0),?_⟩
    intro i t
    have atTime (a : ℕ) : Nat.rec (motive := fun _ => Fin k) (e (seq i 0))
        (fun _ x => D x) a = e (seq i a) := by
      induction a with
      | zero => rfl
      | succ a ih =>
        simp only [ih,hd]
        congr 1
        apply Subtype.ext
        funext j
        change Y i (a+(j+1))=Y i (a+1+j)
        rw [show a+(j+1)=a+1+j by omega]
    rw [atTime,hw]
    rfl
