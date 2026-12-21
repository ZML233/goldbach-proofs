import Conjectures.AbelianCayleyHamilton.EvenStronglyMinimal.Bridge

namespace EvenLift
open Equiv Finset
open scoped Fin.CommRing

open HamOdd (Vec Uniform Cap trace_close)
variable {Q : Type} {w : ℕ} [NeZero w] {T : Strip w} {L : List Q} {paint : Q → ℤ}

/- The starting heights along the extra edges form a walk. It either
   returns to its first height or ends at the last height of the
   second arm. The latter case will absorb the whole walk there. -/
structure Track (L : List Q) (T : Strip w) (paint : Q → ℤ) : Prop where
  cut : T.cut = T.len
  parity : T.parity = 0
  pos : 0 < L.length
  first : (paint L[0] : Fin w) = T.tip
  stop : ∀ j (hj : j < L.length), j+1=L.length →
    (T.more=true → paint L[j]=paint L[0]) ∧
    (T.more=false → paint L[0]=paint L[j]+1)
  step : ∀ j (hj : j+1 < L.length), paint L[j+1]=paint L[j]+1 ∨ paint L[j]=paint L[j+1]+1

namespace Track
variable (H : Track L T paint)
include H

lemma steps : Steps L (fun x => (paint x : Fin w)) := by
  intro j hj
  dsimp
  rcases H.step j hj with e|e
  · left; rw [e,Int.cast_add,Int.cast_one]
  right; rw [e,Int.cast_add,Int.cast_one]

lemma last_arm : T.side true (T.tip-1) := by
  have h := T.two
  have e := Nat.even_iff.mp T.even
  refine ⟨T.len-1,by omega,?_,?_⟩
  · simp [Strip.armAt,H.parity]; omega
  rw [Strip.atRank,Strip.tip,H.cut,stamp,if_pos (by omega),eq_sub_iff_add_eq,
    ←T.level_step,Nat.sub_add_cancel (by omega)]

lemma clear : ¬ T.mid T.tip := by
  have small : T.len < w := T.length.trans_lt T.bound
  have a (b) (z : T.side b T.tip) : False := by
    obtain ⟨j,hj,_,e⟩ := z
    rw [Strip.atRank,H.cut,stamp,if_pos hj,Strip.tip,H.cut,Strip.level,Strip.level] at e
    have eq := congrArg Fin.val (add_left_cancel e)
    rw [Fin.val_natCast,Fin.val_natCast,Nat.mod_eq_of_lt (hj.trans small),Nat.mod_eq_of_lt small] at eq
    exact (ne_of_lt hj) eq
  exact fun h => h.elim (a _) (a _)

lemma collapse [Fintype Q] (hl : 3 ≤ w)
    (Y : Vec w) (V : ℕ → Vec w) (h : Ribbon (T.side true) Y (V 0))
    (edge : ∀ j (hj : j < L.length), Cap (paint L[j] : Fin w) (V j) (V (j+1))) :
    ∃ Z, Ribbon (T.side true) Y Z ∧ Ribbon T.tail Z (V L.length) ∧
      ∀ c, Uniform Z c → Uniform (V L.length) c → ∀ j, j ≤ L.length → Uniform (V j) c := by
  let n := L.length
  have pos : 0<n := H.pos
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  change n=k+1 at hk
  have lt : k<L.length := by change k<n; omega
  let s (j) := paint (HamOdd.entry L L[0] j)
  have eq (j) (hj : j<L.length) : s j=paint L[j] := by unfold s; rw [HamOdd.entry_lt _ _ hj]
  have path (j) (hj : j<k) : s (j+1) = s j+1 ∨ s j = s (j+1)+1 := by
    rw [eq _ (by omega),eq _ (by omega)]
    exact H.step _ (by omega)
  have caps (j) (hj : j ≤ k) : Cap (s j : Fin w) (V j) (V (j+1)) := by
    rw [eq _ (by omega)]
    exact edge _ (by omega)
  have stop := H.stop k lt hk.symm
  cases m : T.more with
  | true =>
    have ends : s k=s 0 := by rw [eq _ lt,eq _ H.pos,stop.1 m]
    obtain ⟨cap,restore⟩ := trace_close hl k s V ends path caps
    rw [eq _ H.pos,H.first,←hk] at cap
    rw [←hk] at restore
    exact ⟨V 0,h,Ribbon.ofCap cap (fun j => by simp [Strip.tail,m,eq_comm]),restore⟩
  | false =>
    let b := (s k : Fin w)
    have hb : T.side true b := by
      rw [show b=T.tip-1 by
        rw [eq_sub_iff_add_eq,←H.first,stop.2 m,Int.cast_add,Int.cast_one]
        unfold b; rw [eq _ lt]]
      exact H.last_arm
    let W : Vec w := fun j => if j=b ∨ j=b+1 then V n 0 else V 0 j
    let R : ℕ → Vec w := fun j => Nat.casesOn j W V
    let a : ℕ → ℤ := fun j => Nat.casesOn j (s k) s
    have ends : a (k+1) = a 0 := rfl
    have go (j) (hj : j < k+1) : a (j+1)=a j+1 ∨ a j=a (j+1)+1 := by
      cases j with
      | zero =>
        left
        change s 0 = s k+1
        rw [eq _ H.pos,eq _ lt,stop.2 m]
      | succ j => exact path j (by omega)
    have cross (j) (hj : j ≤ k+1) : Cap (Int.cast (R:=Fin w) (a j)) (R j) (R (j+1)) := by
      cases j with
      | zero =>
        change Cap b W (V 0)
        exact ⟨by simp [W],h.right b hb,fun t u z => by simp [W,u,z]⟩
      | succ j => exact caps j (by omega)
    obtain ⟨cap,restore⟩ := trace_close hl (k+1) a R ends go cross
    change Cap b W (V (k+1)) at cap
    rw [←hk] at cap
    have straight (j) (h₁ : j≠b) (h₂ : j≠b+1) : V 0 j = V n j := by
      simpa [W,h₁,h₂] using cap.straight _ h₁ h₂
    have z : Cap b (V 0) (V n) := ⟨h.right b hb,cap.right,straight⟩
    refine ⟨V n,h.absorb z hb (T.sparse _),Ribbon.idle _ (fun j t => by
      have := t.1; simp [m] at this),?_⟩
    intro c u _ j hj
    have hw : Uniform W c := by
      intro t
      unfold W
      split
      · exact u _
      next no => exact (straight t (not_or.mp no).1 (not_or.mp no).2).trans (u _)
    have he : Uniform (R (k+1+1)) c := by change Uniform (V (k+1)) c; rw [←hk]; exact u
    exact restore c hw he (j+1) (by change j ≤ n at hj; omega)

end Track

end EvenLift
