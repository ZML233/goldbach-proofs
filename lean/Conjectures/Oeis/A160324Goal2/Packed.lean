import Conjectures.Oeis.A160324Goal2.Residue

-- SPDX-License-Identifier: Apache-2.0
-- A byte gives a proposed orientation for one residue triple. The walk
-- checks every triple in the canonical sector with the prescribed norm.

namespace SeriesPolygonal

def signedAt (j : Nat) (v : Vec) : Vec :=
  match j with
  | 0 => v
  | 1 => ⟨v.x,v.y,-v.z⟩
  | 2 => ⟨v.x,-v.y,v.z⟩
  | 3 => ⟨v.x,-v.y,-v.z⟩
  | 4 => ⟨-v.x,v.y,v.z⟩
  | 5 => ⟨-v.x,v.y,-v.z⟩
  | 6 => ⟨-v.x,-v.y,v.z⟩
  | _ => ⟨-v.x,-v.y,-v.z⟩

def permAt (j : Nat) (v : Vec) : Vec :=
  match j with
  | 0 => v
  | 1 => ⟨v.x,v.z,v.y⟩
  | 2 => ⟨v.y,v.x,v.z⟩
  | 3 => ⟨v.y,v.z,v.x⟩
  | 4 => ⟨v.z,v.x,v.y⟩
  | _ => ⟨v.z,v.y,v.x⟩

theorem signedAt_ok (f : Vec → Bool) (v : Vec) (j : Nat)
    (h : f (signedAt j v) = true) : signs f v = true := by
  simp only [signs,Bool.or_eq_true]
  unfold signedAt at h
  split at h
  · exact (.inl (.inl (.inl (.inl (.inl (.inl (.inl h)))))))
  · exact (.inl (.inl (.inl (.inl (.inl (.inl (.inr h)))))))
  · exact (.inl (.inl (.inl (.inl (.inl (.inr h))))))
  · exact (.inl (.inl (.inl (.inl (.inr h)))))
  · exact (.inl (.inl (.inl (.inr h))))
  · exact (.inl (.inl (.inr h)))
  · exact (.inl (.inr h))
  · exact (.inr h)

theorem permAt_ok (f : Vec → Bool) (v : Vec) (j : Nat)
    (h : f (permAt j v) = true) : perms f v = true := by
  simp only [perms,Bool.or_eq_true]
  unfold permAt at h
  split at h
  · exact (.inl (.inl (.inl (.inl (.inl h)))))
  · exact (.inl (.inl (.inl (.inl (.inr h)))))
  · exact (.inl (.inl (.inl (.inr h))))
  · exact (.inl (.inl (.inr h)))
  · exact (.inl (.inr h))
  · exact (.inr h)

def direct (f : Vec → Bool) (j : Nat) (v : Vec) :=
  f (signedAt (j % 8) (permAt (j/8) v))

def via (f : Vec → Bool) (j : Nat) (v : Vec) :=
  ((v.x+v.y+v.z) % 3 == 0) && direct f (j % 48) (flip v)

def proposed (f : Vec → Bool) (j : Nat) (v : Vec) :=
  match j/48 with
  | 0 => direct f j v
  | 1 => via f j v
  | 2 => via f j ⟨v.x,v.y,-v.z⟩
  | 3 => via f j ⟨v.x,-v.y,v.z⟩
  | _ => via f j ⟨v.x,-v.y,-v.z⟩

theorem direct_ok (f : Vec → Bool) (j : Nat) (v : Vec)
    (h : direct f j v = true) : search f v = true :=
  permAt_ok _ _ (j/8) (signedAt_ok _ _ (j % 8) h)

theorem via_ok (f : Vec → Bool) (j : Nat) (v : Vec)
    (h : via f j v = true) : attempt f v = true := by
  rw [via,Bool.and_eq_true] at h
  rw [attempt,Bool.and_eq_true]
  exact ⟨h.1,direct_ok _ _ _ h.2⟩

theorem proposed_ok (f : Vec → Bool) (j : Nat) (v : Vec)
    (h : proposed f j v = true) : explore f v = true := by
  simp only [explore,Bool.or_eq_true]
  unfold proposed at h
  split at h
  · exact .inl (.inl (.inl (.inl (direct_ok _ _ _ h))))
  · exact .inl (.inl (.inl (.inr (via_ok _ _ _ h))))
  · exact .inl (.inl (.inr (via_ok _ _ _ h)))
  · exact .inl (.inr (via_ok _ _ _ h))
  · exact .inr (via_ok _ _ _ h)

def walk (f : Nat → Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => a
  | n+1 => f n (walk f a n)

theorem walk_zero {f : Nat → Nat → Nat} (hf : ∀ n, f n 0 = 0)
    (l : Nat) : walk f 0 l = 0 := by
  induction l with
  | zero => rfl
  | succ l ih => rw [walk,ih,hf]

theorem walk_get {f : Nat → Nat → Nat} {a l i : Nat}
    (hf : ∀ n, f n 0 = 0) (h : walk f a l ≠ 0) (hi : i < l) :
    ∃ b : Nat, f i b ≠ 0 := by
  induction l with
  | zero => omega
  | succ l ih =>
    rw [walk] at h
    by_cases he : i = l
    · subst i
      exact ⟨_,h⟩
    · apply ih _ (by omega)
      intro h0
      rw [h0,hf] at h
      exact h rfl

def oneStep (test : Nat → Vec → Bool) (M R y z x a : Nat) :=
  if (x*x+y*y+z*z) % M == R then
    if test (a % 256) ⟨x,y,z⟩ then a / 256 else 0
  else a

def oneRow (test : Nat → Vec → Bool) (M R z y a : Nat) :=
  walk (oneStep test M R y z) a (y+1)

def oneLayer (test : Nat → Vec → Bool) (M R z a : Nat) :=
  walk (oneRow test M R z) a (z+1)

def packed (test : Nat → Vec → Bool) (M R B a : Nat) :=
  walk (oneLayer test M R) a (B+1)

theorem step_zero (t : Nat → Vec → Bool) (M R y z x : Nat) :
    oneStep t M R y z x 0 = 0 := by
  simp [oneStep]

theorem row_zero (t : Nat → Vec → Bool) (M R z y : Nat) :
    oneRow t M R z y 0 = 0 := walk_zero (step_zero t M R y z) _

theorem layer_zero (t : Nat → Vec → Bool) (M R z : Nat) :
    oneLayer t M R z 0 = 0 := walk_zero (row_zero t M R z) _

theorem upto_intro {f : Nat → Bool} {n : Nat}
    (h : ∀ m, m ≤ n → f m = true) : upto f n = true := by
  induction n with
  | zero => exact h 0 (by omega)
  | succ n ih =>
    rw [upto,Bool.and_eq_true]
    exact ⟨h (n+1) (by omega),ih (fun m hm => h m (by omega))⟩

theorem pack_ok {t : Nat → Vec → Bool} {g : Vec → Bool} {M R B a : Nat}
    (ht : ∀ j v, t j v = true → g v = true) (h : packed t M R B a ≠ 0) :
    verify B M R g = true := by
  unfold verify
  apply upto_intro
  intro z hz
  obtain ⟨b,hb⟩ := walk_get (layer_zero t M R) h (i:=z) (by omega)
  apply upto_intro
  intro y hy
  obtain ⟨c,hc⟩ := walk_get (row_zero t M R z) hb (i:=y) (by omega)
  apply upto_intro
  intro x hx
  obtain ⟨d,hd⟩ := walk_get (step_zero t M R y z) hc (i:=x) (by omega)
  unfold oneStep at hd
  split
  · rename_i he
    rw [ite_eq_left he] at hd
    apply ht (d % 256)
    split at hd
    · assumption
    · exact False.elim (hd rfl)
  · rfl

end SeriesPolygonal
