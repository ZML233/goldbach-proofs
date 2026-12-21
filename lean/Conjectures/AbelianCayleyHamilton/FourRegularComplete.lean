import Conjectures.AbelianCayleyHamilton.ProductAndQuotientEngine.Squares

section


namespace HamDecomp

def flipFour (c i : Fin 4) : Fin 4 :=
  if c = 0 then i else if c = 1 then 1 - i else if c = 2 then i + 2 else 3 - i

def nextFour {k : ℕ} [NeZero k] (c : Fin 4) (x : Fin k × Fin 4) : Fin k × Fin 4 :=
  (x.1 + 1, if x.1.val + 1 = k then flipFour c x.2 else x.2)

def fourTorus (k : ℕ) [NeZero k] (c : Fin 4) : SimpleGraph (Fin k × Fin 4) where
  Adj x y := x ≠ y ∧ ((x.1 = y.1 ∧ (SimpleGraph.cycleGraph 4).Adj x.2 y.2) ∨
      nextFour c x = y ∨ nextFour c y = x)
  symm := by
    constructor
    intro x y h
    rcases h with ⟨hne, ⟨e,h⟩|h|h⟩
    · exact ⟨hne.symm, Or.inl ⟨e.symm,h.symm⟩⟩
    · exact ⟨hne.symm, Or.inr (Or.inr h)⟩
    · exact ⟨hne.symm, Or.inr (Or.inl h)⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end HamDecomp

end

section


namespace HamTorus
open HamDecomp

variable {A : Type} [AddCommGroup A] [Fintype A] {a b : A}

lemma singly (d : Directions a b) (hs : Spans a b) (hn : width a b ≤ 2) :
    (exchange a b {0}).Connected := by
  classical
  have hb : Apart b {0} := by simp [Apart, d.b0]
  apply connected_of_constant d
  intro f hf
  have hw : OddCap 1 (width a b) := ⟨by decide,by decide, width_pos a b,hn⟩
  have hz : weight a {0} f (0 • row a b) = 0 := by
    apply weight_zero hw hf hb
    intro x hx _
    simp only [Finset.mem_singleton] at hx
    exact ⟨0,by decide,by simp [hx]⟩
  have he : f a = f 0 := by simpa [weight,sub_eq_zero] using hz
  apply constant_rows hs
  · intro x
    rw [← sub_eq_zero, difference hf hb]
    have zero (w : A) : changeAt a {0} f w = 0 := by
      by_cases hw : w = 0 <;> simp [changeAt,hw,he]
    rw [zero,zero,add_zero]
  · intro i hi
    have hi' : i = 0 := by omega
    simpa [hi'] using (hf.switched 0 (Finset.mem_singleton_self _)).1

theorem solveFour (hs : Spans a b) (ha : 3 ≤ addOrderOf a) (hb : 3 ≤ addOrderOf b)
    (h1 : a ≠ b) (h2 : a ≠ -b) :
    PermDecomp (SimpleGraph.addCayley ({a,-a,b,-b} : Set A)) 2 := by
  by_cases hp : 3 ≤ width a b
  · exact solve hs ha hp
  by_cases hq : 3 ≤ width b a
  · have hset : ({a,-a,b,-b} : Set A) = {b,-b,a,-a} := by
      ext x
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      tauto
    rw [hset]
    exact solve hs.symm hb hq
  obtain ⟨h0a,haa⟩ := nondegenerate ha
  obtain ⟨h0b,hbb⟩ := nondegenerate hb
  have d : Directions a b := ⟨h0a,h0b,haa,hbb,h1,h2⟩
  have pa : Apart a {0} := by simp [Apart, h0a]
  have pb : Apart b {0} := by simp [Apart, h0b]
  exact twoDecomp (singly d hs (by omega)) (singly d.flip hs.symm (by omega))
    (two d pa pb) (two d.flip pb pa) (cover d) (disjoint d)

end HamTorus

end

section


namespace HamDecomp.Quad

abbrev Col := Fin 4 → Bool

def bit (n : ℕ) (j : Fin 4) : Bool := n.testBit j.val

structure Tile where
  left : ℕ
  right : ℕ
  vert : ℕ

def Law (t : Tile) : Prop :=
  ∀ j : Fin 4, (bit t.left j).toNat + (bit t.right j).toNat +
    (bit t.vert j).toNat + (bit t.vert (j-1)).toNat = 2

instance (t : Tile) : Decidable (Law t) := by unfold Law; infer_instance

def Step (t : Tile) (w : Bool) (f g : Col) : Prop :=
  (∀ j, bit t.vert j = w → f j = f (j+1)) ∧
  (∀ j, bit t.right j = w → f j = g j)

structure Good (k : ℕ) (c : Fin 4) (t : ℕ → Tile) : Prop where
  start : (t 0).left = 3
  finish : ∀ j, bit (t (k-1)).right j = bit 3 (flipFour c j)
  matchRow : ∀ i, i+1 < k → (t i).right = (t (i+1)).left
  law : ∀ i, i < k → Law (t i)
  close : ∀ (w : Bool) (g : ℕ → Col),
    (∀ i, i < k → Step (t i) w (g i) (g (i+1))) →
    (∀ j, bit 3 (flipFour c j) = w → g k j = g 0 (flipFour c j)) →
    ∀ i, i < k → ∀ j, g i j = g 0 0

def put (a : Tile) (t : ℕ → Tile) : ℕ → Tile
| 0 => a
| i+1 => t i

def grow (t : ℕ → Tile) := put ⟨3,9,6⟩ (put ⟨9,3,6⟩ t)

lemma shift (t : ℕ → Tile) (i : ℕ) : grow t (i+2) = t i := rfl

lemma tile_eq {t : Tile} {w : Bool} {f g : Col} (h : Step t w f g) :
    (bit t.vert 0 = w → f 0 = f 1) ∧
    (bit t.vert 1 = w → f 1 = f 2) ∧
    (bit t.vert 2 = w → f 2 = f 3) ∧
    (bit t.vert 3 = w → f 3 = f 0) ∧
    (bit t.right 0 = w → f 0 = g 0) ∧
    (bit t.right 1 = w → f 1 = g 1) ∧
    (bit t.right 2 = w → f 2 = g 2) ∧
    (bit t.right 3 = w → f 3 = g 3) :=
  ⟨h.1 0,h.1 1,h.1 2,h.1 3,h.2 0,h.2 1,h.2 2,h.2 3⟩

lemma pump_edge (w : Bool) (x y z : Col)
    (h : Step ⟨3,9,6⟩ w x y) (g : Step ⟨9,3,6⟩ w y z) :
    (∀ j, bit 3 j = w → x j = z j) ∧
    ((∀ i, z i = z 0) → ∀ j, x j = z 0 ∧ y j = z 0) := by
  have eh := tile_eq h
  have eg := tile_eq g
  cases w <;> constructor
  all_goals
    first | intro j hj; change bit 3 _ = _ at hj | intro hu j
    fin_cases j <;> norm_num [bit,Nat.testBit] at * <;> grind

end HamDecomp.Quad

end

section

namespace HamDecomp.Quad

theorem Good.growPair {k : ℕ} {c : Fin 4} {t : ℕ → Tile} (h : Good k c t)
    (hk : 2 ≤ k) : Good (k+2) c (grow t) where
  start := rfl
  finish := by
    rw [show k+2-1=k-1+2 by omega,shift]
    exact h.finish
  matchRow := by
    intro i hi
    match i with
    | 0 => rfl
    | 1 => exact h.start.symm
    | i+2 => exact h.matchRow i (by omega)
  law := by
    intro i hi
    match i with
    | 0 => exact (by decide : Law ⟨3,9,6⟩)
    | 1 => exact (by decide : Law ⟨9,3,6⟩)
    | i+2 => exact h.law i (by omega)
  close := by
    intro w g hs he
    obtain ⟨same,full⟩ := pump_edge w (g 0) (g 1) (g 2)
      (hs 0 (by omega)) (hs 1 (by omega))
    have old := h.close w (fun i => g (i+2)) (fun i hi => hs (i+2) (by omega))
      (fun j hj => (he j hj).trans (same _ hj))
    have pair := full (old 0 (by omega))
    have start := (pair 0).1.symm
    intro i hi j
    match i with
    | 0 => exact (pair j).1.trans start
    | 1 => exact (pair j).2.trans start
    | i+2 => exact (old i (by omega) j).trans start

end HamDecomp.Quad

end

section

namespace HamDecomp.Quad

lemma basic21 : ∃ t, Good 2 1 t := by
  refine ⟨(put ⟨3,12,5⟩ (fun _ => ⟨12,3,10⟩)),rfl,by decide,?_,?_,?_⟩
  · intro i hi
    have bound : i < 1 := by omega
    interval_cases i <;> rfl
  · intro i hi
    interval_cases i <;> decide
  intro w g hs he
  cases w
  · have s0 := hs 0 (by decide)
    have s1 := hs 1 (by decide)
    have e4 : g 1 0 = g 0 0 := (s0.2 0 rfl).symm
    have e3 : g 0 3 = g 0 0 := s0.1 3 rfl
    have e5 : g 1 1 = g 0 0 := ((s1.1 0 rfl).symm).trans e4
    have e6 : g 1 2 = g 0 0 := ((s1.2 2 rfl).trans (he 2 rfl)).trans e3
    have e1 : g 0 1 = g 0 0 := (s0.2 1 rfl).trans e5
    have e7 : g 1 3 = g 0 0 := ((s1.1 2 rfl).symm).trans e6
    have e2 : g 0 2 = g 0 0 := (((s1.2 3 rfl).trans (he 3 rfl)).symm).trans e7
    intro i hi j
    interval_cases i <;> fin_cases j
    · rfl
    · exact e1
    · exact e2
    · exact e3
    · exact e4
    · exact e5
    · exact e6
    · exact e7
  · have s0 := hs 0 (by decide)
    have s1 := hs 1 (by decide)
    have e1 : g 0 1 = g 0 0 := (s0.1 0 rfl).symm
    have e4 : g 1 0 = g 0 0 := ((s1.2 0 rfl).trans (he 0 rfl)).trans e1
    have e5 : g 1 1 = g 0 0 := (s1.2 1 rfl).trans (he 1 rfl)
    have e7 : g 1 3 = g 0 0 := (s1.1 3 rfl).trans e4
    have e3 : g 0 3 = g 0 0 := (s0.2 3 rfl).trans e7
    have e6 : g 1 2 = g 0 0 := ((s1.1 1 rfl).symm).trans e5
    have e2 : g 0 2 = g 0 0 := (s0.1 2 rfl).trans e3
    intro i hi j
    interval_cases i <;> fin_cases j
    · rfl
    · exact e1
    · exact e2
    · exact e3
    · exact e4
    · exact e5
    · exact e6
    · exact e7

lemma basic22 : ∃ t, Good 2 2 t := by
  refine ⟨(put ⟨3,15,4⟩ (fun _ => ⟨15,12,1⟩)),rfl,by decide,?_,?_,?_⟩
  · intro i hi
    have bound : i < 1 := by omega
    interval_cases i <;> rfl
  · intro i hi
    interval_cases i <;> decide
  intro w g hs he
  cases w
  · have s0 := hs 0 (by decide)
    have s1 := hs 1 (by decide)
    have e1 : g 0 1 = g 0 0 := (s0.1 0 rfl).symm
    have e2 : g 0 2 = g 0 0 := ((s0.1 1 rfl).symm).trans e1
    have e3 : g 0 3 = g 0 0 := s0.1 3 rfl
    have e4 : g 1 0 = g 0 0 := ((s1.2 0 rfl).trans (he 0 rfl)).trans e2
    have e5 : g 1 1 = g 0 0 := ((s1.2 1 rfl).trans (he 1 rfl)).trans e3
    have e7 : g 1 3 = g 0 0 := (s1.1 3 rfl).trans e4
    have e6 : g 1 2 = g 0 0 := ((s1.1 1 rfl).symm).trans e5
    intro i hi j
    interval_cases i <;> fin_cases j
    · rfl
    · exact e1
    · exact e2
    · exact e3
    · exact e4
    · exact e5
    · exact e6
    · exact e7
  · have s0 := hs 0 (by decide)
    have s1 := hs 1 (by decide)
    have e4 : g 1 0 = g 0 0 := (s0.2 0 rfl).symm
    have e5 : g 1 1 = g 0 0 := ((s1.1 0 rfl).symm).trans e4
    have e6 : g 1 2 = g 0 0 := (s1.2 2 rfl).trans (he 2 rfl)
    have e1 : g 0 1 = g 0 0 := (s0.2 1 rfl).trans e5
    have e2 : g 0 2 = g 0 0 := (s0.2 2 rfl).trans e6
    have e7 : g 1 3 = g 0 0 := ((s1.2 3 rfl).trans (he 3 rfl)).trans e1
    have e3 : g 0 3 = g 0 0 := ((s0.1 2 rfl).symm).trans e2
    intro i hi j
    interval_cases i <;> fin_cases j
    · rfl
    · exact e1
    · exact e2
    · exact e3
    · exact e4
    · exact e5
    · exact e6
    · exact e7

lemma basic23 : ∃ t, Good 2 3 t := by
  refine ⟨(put ⟨3,15,4⟩ (fun _ => ⟨15,12,1⟩)),rfl,by decide,?_,?_,?_⟩
  · intro i hi
    have bound : i < 1 := by omega
    interval_cases i <;> rfl
  · intro i hi
    interval_cases i <;> decide
  intro w g hs he
  cases w
  · have s0 := hs 0 (by decide)
    have s1 := hs 1 (by decide)
    have e1 : g 0 1 = g 0 0 := (s0.1 0 rfl).symm
    have e2 : g 0 2 = g 0 0 := ((s0.1 1 rfl).symm).trans e1
    have e3 : g 0 3 = g 0 0 := s0.1 3 rfl
    have e4 : g 1 0 = g 0 0 := ((s1.2 0 rfl).trans (he 0 rfl)).trans e3
    have e5 : g 1 1 = g 0 0 := ((s1.2 1 rfl).trans (he 1 rfl)).trans e2
    have e7 : g 1 3 = g 0 0 := (s1.1 3 rfl).trans e4
    have e6 : g 1 2 = g 0 0 := ((s1.1 1 rfl).symm).trans e5
    intro i hi j
    interval_cases i <;> fin_cases j
    · rfl
    · exact e1
    · exact e2
    · exact e3
    · exact e4
    · exact e5
    · exact e6
    · exact e7
  · have s0 := hs 0 (by decide)
    have s1 := hs 1 (by decide)
    have e4 : g 1 0 = g 0 0 := (s0.2 0 rfl).symm
    have e5 : g 1 1 = g 0 0 := ((s1.1 0 rfl).symm).trans e4
    have e7 : g 1 3 = g 0 0 := (s1.2 3 rfl).trans (he 3 rfl)
    have e1 : g 0 1 = g 0 0 := (s0.2 1 rfl).trans e5
    have e3 : g 0 3 = g 0 0 := (s0.2 3 rfl).trans e7
    have e6 : g 1 2 = g 0 0 := ((s1.2 2 rfl).trans (he 2 rfl)).trans e1
    have e2 : g 0 2 = g 0 0 := (s0.1 2 rfl).trans e3
    intro i hi j
    interval_cases i <;> fin_cases j
    · rfl
    · exact e1
    · exact e2
    · exact e3
    · exact e4
    · exact e5
    · exact e6
    · exact e7

lemma basic30 : ∃ t, Good 3 0 t := by
  refine ⟨(put ⟨3,12,5⟩ (put ⟨12,9,3⟩ (fun _ => ⟨9,3,6⟩))),rfl,by decide,?_,?_,?_⟩
  · intro i hi
    have bound : i < 2 := by omega
    interval_cases i <;> rfl
  · intro i hi
    interval_cases i <;> decide
  intro w g hs he
  cases w
  · have s0 := hs 0 (by decide)
    have s1 := hs 1 (by decide)
    have s2 := hs 2 (by decide)
    have e4 : g 1 0 = g 0 0 := (s0.2 0 rfl).symm
    have e3 : g 0 3 = g 0 0 := s0.1 3 rfl
    have e7 : g 1 3 = g 0 0 := (s1.1 3 rfl).trans e4
    have e11 : g 2 3 = g 0 0 := ((s2.2 3 rfl).trans (he 3 rfl)).trans e3
    have e6 : g 1 2 = g 0 0 := (s1.1 2 rfl).trans e7
    have e10 : g 2 2 = g 0 0 := ((s1.2 2 rfl).symm).trans e6
    have e2 : g 0 2 = g 0 0 := (((s2.2 2 rfl).trans (he 2 rfl)).symm).trans e10
    have e8 : g 2 0 = g 0 0 := ((s2.1 3 rfl).symm).trans e11
    have e1 : g 0 1 = g 0 0 := (s0.1 1 rfl).trans e2
    have e5 : g 1 1 = g 0 0 := ((s0.2 1 rfl).symm).trans e1
    have e9 : g 2 1 = g 0 0 := ((s1.2 1 rfl).symm).trans e5
    intro i hi j
    interval_cases i <;> fin_cases j
    · rfl
    · exact e1
    · exact e2
    · exact e3
    · exact e4
    · exact e5
    · exact e6
    · exact e7
    · exact e8
    · exact e9
    · exact e10
    · exact e11
  · have s0 := hs 0 (by decide)
    have s1 := hs 1 (by decide)
    have s2 := hs 2 (by decide)
    have e1 : g 0 1 = g 0 0 := (s0.1 0 rfl).symm
    have e8 : g 2 0 = g 0 0 := (s2.2 0 rfl).trans (he 0 rfl)
    have e9 : g 2 1 = g 0 0 := ((s2.2 1 rfl).trans (he 1 rfl)).trans e1
    have e4 : g 1 0 = g 0 0 := (s1.2 0 rfl).trans e8
    have e10 : g 2 2 = g 0 0 := ((s2.1 1 rfl).symm).trans e9
    have e11 : g 2 3 = g 0 0 := ((s2.1 2 rfl).symm).trans e10
    have e5 : g 1 1 = g 0 0 := ((s1.1 0 rfl).symm).trans e4
    have e6 : g 1 2 = g 0 0 := ((s1.1 1 rfl).symm).trans e5
    have e7 : g 1 3 = g 0 0 := (s1.2 3 rfl).trans e11
    have e2 : g 0 2 = g 0 0 := (s0.2 2 rfl).trans e6
    have e3 : g 0 3 = g 0 0 := (s0.2 3 rfl).trans e7
    intro i hi j
    interval_cases i <;> fin_cases j
    · rfl
    · exact e1
    · exact e2
    · exact e3
    · exact e4
    · exact e5
    · exact e6
    · exact e7
    · exact e8
    · exact e9
    · exact e10
    · exact e11

lemma basic31 : ∃ t, Good 3 1 t := by
  refine ⟨(put ⟨3,15,4⟩ (put ⟨15,9,2⟩ (fun _ => ⟨9,3,6⟩))),rfl,by decide,?_,?_,?_⟩
  · intro i hi
    have bound : i < 2 := by omega
    interval_cases i <;> rfl
  · intro i hi
    interval_cases i <;> decide
  intro w g hs he
  cases w
  · have s0 := hs 0 (by decide)
    have s1 := hs 1 (by decide)
    have s2 := hs 2 (by decide)
    have e1 : g 0 1 = g 0 0 := (s0.1 0 rfl).symm
    have e2 : g 0 2 = g 0 0 := ((s0.1 1 rfl).symm).trans e1
    have e3 : g 0 3 = g 0 0 := s0.1 3 rfl
    have e10 : g 2 2 = g 0 0 := ((s2.2 2 rfl).trans (he 2 rfl)).trans e3
    have e11 : g 2 3 = g 0 0 := ((s2.2 3 rfl).trans (he 3 rfl)).trans e2
    have e6 : g 1 2 = g 0 0 := (s1.2 2 rfl).trans e10
    have e8 : g 2 0 = g 0 0 := ((s2.1 3 rfl).symm).trans e11
    have e7 : g 1 3 = g 0 0 := ((s1.1 2 rfl).symm).trans e6
    have e4 : g 1 0 = g 0 0 := ((s1.1 3 rfl).symm).trans e7
    have e9 : g 2 1 = g 0 0 := ((s2.1 0 rfl).symm).trans e8
    have e5 : g 1 1 = g 0 0 := ((s1.1 0 rfl).symm).trans e4
    intro i hi j
    interval_cases i <;> fin_cases j
    · rfl
    · exact e1
    · exact e2
    · exact e3
    · exact e4
    · exact e5
    · exact e6
    · exact e7
    · exact e8
    · exact e9
    · exact e10
    · exact e11
  · have s0 := hs 0 (by decide)
    have s1 := hs 1 (by decide)
    have s2 := hs 2 (by decide)
    have e4 : g 1 0 = g 0 0 := (s0.2 0 rfl).symm
    have e8 : g 2 0 = g 0 0 := ((s1.2 0 rfl).symm).trans e4
    have e1 : g 0 1 = g 0 0 := (((s2.2 0 rfl).trans (he 0 rfl)).symm).trans e8
    have e9 : g 2 1 = g 0 0 := (s2.2 1 rfl).trans (he 1 rfl)
    have e5 : g 1 1 = g 0 0 := ((s0.2 1 rfl).symm).trans e1
    have e6 : g 1 2 = g 0 0 := ((s1.1 1 rfl).symm).trans e5
    have e10 : g 2 2 = g 0 0 := ((s2.1 1 rfl).symm).trans e9
    have e11 : g 2 3 = g 0 0 := ((s2.1 2 rfl).symm).trans e10
    have e2 : g 0 2 = g 0 0 := (s0.2 2 rfl).trans e6
    have e7 : g 1 3 = g 0 0 := (s1.2 3 rfl).trans e11
    have e3 : g 0 3 = g 0 0 := ((s0.1 2 rfl).symm).trans e2
    intro i hi j
    interval_cases i <;> fin_cases j
    · rfl
    · exact e1
    · exact e2
    · exact e3
    · exact e4
    · exact e5
    · exact e6
    · exact e7
    · exact e8
    · exact e9
    · exact e10
    · exact e11

lemma basic32 : ∃ t, Good 3 2 t := by
  refine ⟨(put ⟨3,12,5⟩ (put ⟨12,9,3⟩ (fun _ => ⟨9,12,3⟩))),rfl,by decide,?_,?_,?_⟩
  · intro i hi
    have bound : i < 2 := by omega
    interval_cases i <;> rfl
  · intro i hi
    interval_cases i <;> decide
  intro w g hs he
  cases w
  · have s0 := hs 0 (by decide)
    have s1 := hs 1 (by decide)
    have s2 := hs 2 (by decide)
    have e4 : g 1 0 = g 0 0 := (s0.2 0 rfl).symm
    have e3 : g 0 3 = g 0 0 := s0.1 3 rfl
    have e7 : g 1 3 = g 0 0 := (s1.1 3 rfl).trans e4
    have e9 : g 2 1 = g 0 0 := ((s2.2 1 rfl).trans (he 1 rfl)).trans e3
    have e5 : g 1 1 = g 0 0 := (s1.2 1 rfl).trans e9
    have e6 : g 1 2 = g 0 0 := (s1.1 2 rfl).trans e7
    have e10 : g 2 2 = g 0 0 := ((s1.2 2 rfl).symm).trans e6
    have e11 : g 2 3 = g 0 0 := ((s2.1 2 rfl).symm).trans e10
    have e8 : g 2 0 = g 0 0 := ((s2.1 3 rfl).symm).trans e11
    have e1 : g 0 1 = g 0 0 := (s0.2 1 rfl).trans e5
    have e2 : g 0 2 = g 0 0 := (((s2.2 0 rfl).trans (he 0 rfl)).symm).trans e8
    intro i hi j
    interval_cases i <;> fin_cases j
    · rfl
    · exact e1
    · exact e2
    · exact e3
    · exact e4
    · exact e5
    · exact e6
    · exact e7
    · exact e8
    · exact e9
    · exact e10
    · exact e11
  · have s0 := hs 0 (by decide)
    have s1 := hs 1 (by decide)
    have s2 := hs 2 (by decide)
    have e1 : g 0 1 = g 0 0 := (s0.1 0 rfl).symm
    have e10 : g 2 2 = g 0 0 := (s2.2 2 rfl).trans (he 2 rfl)
    have e11 : g 2 3 = g 0 0 := ((s2.2 3 rfl).trans (he 3 rfl)).trans e1
    have e7 : g 1 3 = g 0 0 := (s1.2 3 rfl).trans e11
    have e9 : g 2 1 = g 0 0 := (s2.1 1 rfl).trans e10
    have e3 : g 0 3 = g 0 0 := (s0.2 3 rfl).trans e7
    have e8 : g 2 0 = g 0 0 := (s2.1 0 rfl).trans e9
    have e2 : g 0 2 = g 0 0 := (s0.1 2 rfl).trans e3
    have e6 : g 1 2 = g 0 0 := ((s0.2 2 rfl).symm).trans e2
    have e4 : g 1 0 = g 0 0 := (s1.2 0 rfl).trans e8
    have e5 : g 1 1 = g 0 0 := (s1.1 1 rfl).trans e6
    intro i hi j
    interval_cases i <;> fin_cases j
    · rfl
    · exact e1
    · exact e2
    · exact e3
    · exact e4
    · exact e5
    · exact e6
    · exact e7
    · exact e8
    · exact e9
    · exact e10
    · exact e11

lemma basic33 : ∃ t, Good 3 3 t := by
  refine ⟨(put ⟨3,15,4⟩ (put ⟨15,9,2⟩ (fun _ => ⟨9,12,3⟩))),rfl,by decide,?_,?_,?_⟩
  · intro i hi
    have bound : i < 2 := by omega
    interval_cases i <;> rfl
  · intro i hi
    interval_cases i <;> decide
  intro w g hs he
  cases w
  · have s0 := hs 0 (by decide)
    have s1 := hs 1 (by decide)
    have s2 := hs 2 (by decide)
    have e1 : g 0 1 = g 0 0 := (s0.1 0 rfl).symm
    have e2 : g 0 2 = g 0 0 := ((s0.1 1 rfl).symm).trans e1
    have e3 : g 0 3 = g 0 0 := s0.1 3 rfl
    have e8 : g 2 0 = g 0 0 := ((s2.2 0 rfl).trans (he 0 rfl)).trans e3
    have e9 : g 2 1 = g 0 0 := ((s2.2 1 rfl).trans (he 1 rfl)).trans e2
    have e11 : g 2 3 = g 0 0 := (s2.1 3 rfl).trans e8
    have e5 : g 1 1 = g 0 0 := (s1.2 1 rfl).trans e9
    have e10 : g 2 2 = g 0 0 := (s2.1 2 rfl).trans e11
    have e4 : g 1 0 = g 0 0 := (s1.1 0 rfl).trans e5
    have e6 : g 1 2 = g 0 0 := (s1.2 2 rfl).trans e10
    have e7 : g 1 3 = g 0 0 := (s1.1 3 rfl).trans e4
    intro i hi j
    interval_cases i <;> fin_cases j
    · rfl
    · exact e1
    · exact e2
    · exact e3
    · exact e4
    · exact e5
    · exact e6
    · exact e7
    · exact e8
    · exact e9
    · exact e10
    · exact e11
  · have s0 := hs 0 (by decide)
    have s1 := hs 1 (by decide)
    have s2 := hs 2 (by decide)
    have e4 : g 1 0 = g 0 0 := (s0.2 0 rfl).symm
    have e8 : g 2 0 = g 0 0 := ((s1.2 0 rfl).symm).trans e4
    have e9 : g 2 1 = g 0 0 := ((s2.1 0 rfl).symm).trans e8
    have e10 : g 2 2 = g 0 0 := ((s2.1 1 rfl).symm).trans e9
    have e1 : g 0 1 = g 0 0 := (((s2.2 2 rfl).trans (he 2 rfl)).symm).trans e10
    have e11 : g 2 3 = g 0 0 := (s2.2 3 rfl).trans (he 3 rfl)
    have e5 : g 1 1 = g 0 0 := ((s0.2 1 rfl).symm).trans e1
    have e6 : g 1 2 = g 0 0 := ((s1.1 1 rfl).symm).trans e5
    have e7 : g 1 3 = g 0 0 := (s1.2 3 rfl).trans e11
    have e2 : g 0 2 = g 0 0 := (s0.2 2 rfl).trans e6
    have e3 : g 0 3 = g 0 0 := (s0.2 3 rfl).trans e7
    intro i hi j
    interval_cases i <;> fin_cases j
    · rfl
    · exact e1
    · exact e2
    · exact e3
    · exact e4
    · exact e5
    · exact e6
    · exact e7
    · exact e8
    · exact e9
    · exact e10
    · exact e11

lemma basic40 : ∃ t, Good 4 0 t := by
  refine ⟨(put ⟨3,15,4⟩ (put ⟨15,12,1⟩ (put ⟨12,9,3⟩ (fun _ => ⟨9,3,6⟩)))),rfl,by decide,?_,?_,?_⟩
  · intro i hi
    have bound : i < 3 := by omega
    interval_cases i <;> rfl
  · intro i hi
    interval_cases i <;> decide
  intro w g hs he
  cases w
  · have s0 := hs 0 (by decide)
    have s1 := hs 1 (by decide)
    have s2 := hs 2 (by decide)
    have s3 := hs 3 (by decide)
    have e1 : g 0 1 = g 0 0 := (s0.1 0 rfl).symm
    have e2 : g 0 2 = g 0 0 := ((s0.1 1 rfl).symm).trans e1
    have e3 : g 0 3 = g 0 0 := s0.1 3 rfl
    have e14 : g 3 2 = g 0 0 := ((s3.2 2 rfl).trans (he 2 rfl)).trans e2
    have e15 : g 3 3 = g 0 0 := ((s3.2 3 rfl).trans (he 3 rfl)).trans e3
    have e10 : g 2 2 = g 0 0 := (s2.2 2 rfl).trans e14
    have e12 : g 3 0 = g 0 0 := ((s3.1 3 rfl).symm).trans e15
    have e11 : g 2 3 = g 0 0 := ((s2.1 2 rfl).symm).trans e10
    have e8 : g 2 0 = g 0 0 := ((s2.1 3 rfl).symm).trans e11
    have e13 : g 3 1 = g 0 0 := ((s3.1 0 rfl).symm).trans e12
    have e4 : g 1 0 = g 0 0 := (s1.2 0 rfl).trans e8
    have e7 : g 1 3 = g 0 0 := (s1.1 3 rfl).trans e4
    have e9 : g 2 1 = g 0 0 := (s2.2 1 rfl).trans e13
    have e5 : g 1 1 = g 0 0 := (s1.2 1 rfl).trans e9
    have e6 : g 1 2 = g 0 0 := (s1.1 2 rfl).trans e7
    intro i hi j
    interval_cases i <;> fin_cases j
    · rfl
    · exact e1
    · exact e2
    · exact e3
    · exact e4
    · exact e5
    · exact e6
    · exact e7
    · exact e8
    · exact e9
    · exact e10
    · exact e11
    · exact e12
    · exact e13
    · exact e14
    · exact e15
  · have s0 := hs 0 (by decide)
    have s1 := hs 1 (by decide)
    have s2 := hs 2 (by decide)
    have s3 := hs 3 (by decide)
    have e4 : g 1 0 = g 0 0 := (s0.2 0 rfl).symm
    have e5 : g 1 1 = g 0 0 := ((s1.1 0 rfl).symm).trans e4
    have e12 : g 3 0 = g 0 0 := (s3.2 0 rfl).trans (he 0 rfl)
    have e1 : g 0 1 = g 0 0 := (s0.2 1 rfl).trans e5
    have e8 : g 2 0 = g 0 0 := (s2.2 0 rfl).trans e12
    have e13 : g 3 1 = g 0 0 := ((s3.2 1 rfl).trans (he 1 rfl)).trans e1
    have e9 : g 2 1 = g 0 0 := ((s2.1 0 rfl).symm).trans e8
    have e10 : g 2 2 = g 0 0 := ((s2.1 1 rfl).symm).trans e9
    have e14 : g 3 2 = g 0 0 := ((s3.1 1 rfl).symm).trans e13
    have e15 : g 3 3 = g 0 0 := ((s3.1 2 rfl).symm).trans e14
    have e6 : g 1 2 = g 0 0 := (s1.2 2 rfl).trans e10
    have e11 : g 2 3 = g 0 0 := (s2.2 3 rfl).trans e15
    have e2 : g 0 2 = g 0 0 := (s0.2 2 rfl).trans e6
    have e7 : g 1 3 = g 0 0 := (s1.2 3 rfl).trans e11
    have e3 : g 0 3 = g 0 0 := ((s0.1 2 rfl).symm).trans e2
    intro i hi j
    interval_cases i <;> fin_cases j
    · rfl
    · exact e1
    · exact e2
    · exact e3
    · exact e4
    · exact e5
    · exact e6
    · exact e7
    · exact e8
    · exact e9
    · exact e10
    · exact e11
    · exact e12
    · exact e13
    · exact e14
    · exact e15

theorem arrange (k : ℕ) (c : Fin 4) (hk : 2 ≤ k) (hc : k=2 → c ≠ 0) :
    ∃ t, Good k c t := by
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    by_cases two : n=2
    · subst n
      have := hc rfl
      fin_cases c
      · exact (this rfl).elim
      · exact basic21
      · exact basic22
      · exact basic23
    by_cases three : n=3
    · subst n
      fin_cases c
      · exact basic30
      · exact basic31
      · exact basic32
      · exact basic33
    by_cases four : n=4 ∧ c=0
    · obtain ⟨rfl,rfl⟩ := four
      exact basic40
    obtain ⟨t,ht⟩ := ih (n-2) (by omega) (by omega) (by intro h h0; exact four ⟨by omega,h0⟩)
    have he := ht.growPair (by omega)
    rw [show n-2+2=n by omega] at he
    exact ⟨_,he⟩

end HamDecomp.Quad

end

section

namespace HamDecomp.Quad

variable {k : ℕ} [NeZero k]
abbrev V (k : ℕ) := Fin k × Fin 4

def back (c : Fin 4) (x : V k) : V k :=
  (x.1 - 1, if x.1 = 0 then flipFour c x.2 else x.2)

def up (x : V k) : V k := (x.1, x.2+1)
def down (x : V k) : V k := (x.1, x.2-1)

lemma twist (c j : Fin 4) : flipFour c (flipFour c j) = j := by
  revert c j
  decide

lemma twist_ne (c : Fin 4) (hc : c ≠ 0) (j : Fin 4) : flipFour c j ≠ j := by
  revert j hc c
  decide

lemma atZero (i : Fin k) : i+1 = 0 ↔ i.val+1 = k := by
  rw [Fin.ext_iff,Fin.val_add,Fin.val_one',Nat.add_mod_mod,Fin.val_zero]
  rcases lt_or_eq_of_le (show i.val + 1 ≤ k by omega) with h|h
  · rw [Nat.mod_eq_of_lt h]
    omega
  · simp [h]

lemma fromZero (i : Fin k) : (i-1).val+1=k ↔ i=0 := by
  rw [←atZero,sub_add_cancel]

lemma back_next (c : Fin 4) (x : V k) : back c (nextFour c x) = x := by
  simp only [back,nextFour,atZero]
  split <;> simp [twist]

lemma next_back (c : Fin 4) (x : V k) : nextFour c (back c x) = x := by
  simp only [back,nextFour,sub_add_cancel,fromZero]
  split <;> simp [twist]

lemma notSelf (hk : 2 ≤ k) (i : Fin k) : i+1 ≠ i := by
  have h : (1 : Fin k) ≠ 0 := by
    intro e
    have h := (atZero (0 : Fin k)).mp (by simpa using e)
    simp only [Fin.val_zero] at h
    omega
  exact fun he => h (add_left_cancel (he.trans (add_zero i).symm))

lemma backNe (hk : 2 ≤ k) (i : Fin k) : i-1 ≠ i := by
  intro e
  have h := sub_add_cancel i 1
  rw [e] at h
  exact notSelf hk i h
    
lemma apart (hk : 2 ≤ k) (c : Fin 4) (hc : k=2 → c ≠ 0) (x : V k) :
    nextFour c x ≠ back c x := by
  intro e
  by_cases ht : k=2
  · subst k
    have h := twist_ne c (hc rfl) x.2
    obtain ⟨i,j⟩ := x
    fin_cases i <;> simp [nextFour,back] at e h <;> grind
  have hx : x.1+1 = x.1-1 := congrArg Prod.fst e
  have he : (1:Fin k)+1 = 0 := by
    apply add_left_cancel (a:=x.1)
    rw [← add_assoc,hx,sub_add_cancel,add_zero]
  have hw := (atZero (1:Fin k)).mp he
  rw [Fin.val_one',Nat.mod_eq_of_lt (by omega)] at hw
  omega

lemma prior {t : ℕ → Tile} {c : Fin 4} (h : Good k c t) (x : V k) :
    bit (t (back c x).1.val).right (back c x).2 = bit (t x.1.val).left x.2 := by
  simp only [back]
  split
  next e =>
    have hi := (fromZero x.1).mpr e
    rw [show (x.1-1).val=k-1 by omega,h.finish,e,Fin.val_zero,h.start,twist]
  next e =>
    have he := (fromZero x.1).not.mpr e
    have hi : (x.1-1).val + 1 = x.1.val := by
      have hv := Fin.val_add (x.1-1) 1
      rw [sub_add_cancel,Fin.val_one',Nat.add_mod_mod,Nat.mod_eq_of_lt (by omega)] at hv
      exact hv.symm
    rw [h.matchRow _ (by omega),hi]

end HamDecomp.Quad

end

section


namespace HamDecomp.Quad
variable {k : ℕ} [NeZero k] {c : Fin 4} {t : ℕ → Tile}

def Rel (c : Fin 4) (t : ℕ → Tile) (w : Bool) (x y : V k) :=
  (y = nextFour c x ∧ bit (t x.1.val).right x.2 = w) ∨
  (y = up x ∧ bit (t x.1.val).vert x.2 = w)

def factor (k : ℕ) [NeZero k] (c : Fin 4) (t : ℕ → Tile) (w : Bool) :=
  SimpleGraph.fromRel (Rel (k:=k) c t w)

lemma noLoop (hk : 2 ≤ k) (c : Fin 4) (x : V k) :
    x ≠ nextFour c x ∧ x ≠ back c x ∧ x ≠ up x ∧ x ≠ down x := by
  refine ⟨fun e => notSelf hk x.1 (congrArg Prod.fst e.symm),
      fun e => backNe hk x.1 (congrArg Prod.fst e.symm),
      fun e => notSelf (by decide : 2 ≤ 4) x.2 (congrArg Prod.snd e.symm),
      fun e => backNe (by decide : 2 ≤ 4) x.2 (congrArg Prod.snd e.symm)⟩

lemma revF (c : Fin 4) (x y : V k) : x = nextFour c y ↔ y = back c x :=
  ⟨fun e => by rw [e,back_next],fun e => by rw [e,next_back]⟩

omit [NeZero k] in
lemma revU (x y : V k) : x = up y ↔ y = down x :=
  ⟨fun e => by rw [e]; simp [up,down],fun e => by rw [e]; simp [up,down]⟩

lemma edges (hk : 2 ≤ k) (h : Good k c t) (w : Bool) (x y : V k) :
    (factor k c t w).Adj x y ↔
      (y = back c x ∧ bit (t x.1.val).left x.2 = w) ∨
      (y = nextFour c x ∧ bit (t x.1.val).right x.2 = w) ∨
      (y = up x ∧ bit (t x.1.val).vert x.2 = w) ∨
      (y = down x ∧ bit (t x.1.val).vert (x.2-1) = w) := by
  obtain ⟨ha,hb,hu,hd⟩ := noLoop hk c x
  rw [factor,SimpleGraph.fromRel_adj]
  unfold Rel
  rw [revF c x y, revU x y]
  have f := prior h x
  constructor
  · rintro ⟨_,(h'|h')|⟨rfl,h'⟩|⟨rfl,h'⟩⟩
    · exact .inr (.inl h')
    · exact .inr (.inr (.inl h'))
    · exact .inl ⟨rfl,f.symm.trans h'⟩
    · exact .inr (.inr (.inr ⟨rfl,h'⟩))
  · rintro (⟨rfl,h'⟩|⟨rfl,h'⟩|⟨rfl,h'⟩|⟨rfl,h'⟩)
    · exact ⟨hb,.inr (.inl ⟨rfl,f.trans h'⟩)⟩
    · exact ⟨ha,.inl (.inl ⟨rfl,h'⟩)⟩
    · exact ⟨hu,.inl (.inr ⟨rfl,h'⟩)⟩
    · exact ⟨hd,.inr (.inr ⟨rfl,h'⟩)⟩

lemma allEdges (hk : 2 ≤ k) (c : Fin 4) (x y : V k) :
    (fourTorus k c).Adj x y ↔
      y = back c x ∨ y = nextFour c x ∨ y = up x ∨ y = down x := by
  obtain ⟨ha,hb,hu,hd⟩ := noLoop hk c x
  have hh : (x.1 = y.1 ∧ (SimpleGraph.cycleGraph 4).Adj x.2 y.2) ↔ y = up x ∨ y = down x := by
    have base : ∀ i j : Fin 4, (SimpleGraph.cycleGraph 4).Adj i j ↔
        j = i+1 ∨ j = i-1 := by decide
    rw [base,Prod.ext_iff,Prod.ext_iff]
    unfold up down
    simp only
    grind
  change x ≠ y ∧ (_ ∨ nextFour c x = y ∨ nextFour c y = x) ↔ _
  rw [hh,(eq_comm : nextFour c y = x ↔ x = nextFour c y),revF c x y]
  grind

lemma separate (hk : 2 ≤ k) (hc : k=2 → c ≠ 0) (x : V k) :
    back c x ≠ nextFour c x ∧ back c x ≠ up x ∧ back c x ≠ down x ∧
    nextFour c x ≠ up x ∧ nextFour c x ≠ down x ∧ up x ≠ down x := by
  have j : ∀ i : Fin 4, i+1 ≠ i-1 := by decide
  exact ⟨(apart hk c hc x).symm,
    fun e => backNe hk x.1 (congrArg Prod.fst e),
    fun e => backNe hk x.1 (congrArg Prod.fst e),
    fun e => notSelf hk x.1 (congrArg Prod.fst e),
    fun e => notSelf hk x.1 (congrArg Prod.fst e),
    fun e => j x.2 (congrArg Prod.snd e)⟩

lemma cover (hk : 2 ≤ k) (h : Good k c t) (x y : V k) :
    (fourTorus k c).Adj x y ↔ (factor k c t true).Adj x y ∨ (factor k c t false).Adj x y := by
  rw [allEdges hk, edges hk h, edges hk h]
  grind

lemma disjoint (hk : 2 ≤ k) (hc : k=2 → c ≠ 0) (h : Good k c t) (x y : V k) :
    (factor k c t true).Adj x y → ¬ (factor k c t false).Adj x y := by
  rw [edges hk h, edges hk h]
  obtain ⟨a,b,d,e,f,g⟩ := separate hk hc x
  grind

end HamDecomp.Quad

end

section


namespace HamDecomp
namespace Quad
variable {k : ℕ} [NeZero k] {c : Fin 4} {t : ℕ → Tile}

lemma marked {I : Type} (p : I → Prop) (a b d e : I)
    (ab : a ≠ b) (ad : a ≠ d) (ae : a ≠ e) (bd : b ≠ d) (be : b ≠ e) (de : d ≠ e)
    (l r z u w : Bool) (bal : l.toNat + r.toNat + z.toNat + u.toNat = 2)
    (h : ∀ y, p y ↔ (y = a ∧ l=w) ∨ (y=b ∧ r=w) ∨ (y=d ∧ z=w) ∨ (y=e ∧ u=w)) :
    ∃ i j, i ≠ j ∧ ∀ y, p y ↔ y=i ∨ y=j := by
  cases l <;> cases r <;> cases z <;> cases u <;> simp at bal
  all_goals cases w <;> simp only [h] <;> simp
  all_goals first
  | exact ⟨a,b,ab,fun _ => Iff.rfl⟩
  | exact ⟨a,d,ad,fun _ => Iff.rfl⟩
  | exact ⟨a,e,ae,fun _ => Iff.rfl⟩
  | exact ⟨b,d,bd,fun _ => Iff.rfl⟩
  | exact ⟨b,e,be,fun _ => Iff.rfl⟩
  | exact ⟨d,e,de,fun _ => Iff.rfl⟩

lemma regular (hk : 2 ≤ k) (hc : k=2 → c ≠ 0) (h : Good k c t) (w : Bool) :
    Two (factor k c t w) := by
  intro x
  obtain ⟨ab,ad,ae,bd,be,de⟩ := separate hk hc x
  exact marked _ _ _ _ _ ab ad ae bd be de _ _ _ _ w
    (h.law x.1.val x.1.isLt x.2) (edges hk h w x)

lemma constant (hk : 2 ≤ k) (h : Good k c t) (w : Bool) (f : V k → Bool)
    (hf : ∀ x y, (factor k c t w).Adj x y → f x = f y) (x : V k) :
    f x = f (0,0) := by
  let g : ℕ → Col := fun i j => if hi : i < k then f (⟨i,hi⟩,j) else f (0,flipFour c j)
  have he : ∀ i, i < k → Step (t i) w (g i) (g (i+1)) := by
    intro i hi
    let u : Fin k := ⟨i,hi⟩
    constructor
    · intro j hj
      simp only [g,dite_eq_left hi]
      exact hf (u,j) (up (u,j)) ((edges hk h w _ _).mpr (.inr (.inr (.inl ⟨rfl,hj⟩))))
    · intro j hj
      have east := hf (u,j) (nextFour c (u,j))
        ((edges hk h w _ _).mpr (.inr (.inl ⟨rfl,hj⟩)))
      simp only [g,dite_eq_left hi]
      refine east.trans ?_
      by_cases e : i+1 = k
      · have hz : u+1=0 := (atZero u).mpr e
        rw [dite_eq_right (by omega)]
        simp only [nextFour,hz,show u.val = i from rfl,ite_eq_left e]
      · have hl : i+1 < k := by omega
        have ha : u+1 = ⟨i+1,hl⟩ := by
          ext
          rw [Fin.val_add,Fin.val_one',Nat.add_mod_mod,Nat.mod_eq_of_lt hl]
        rw [dite_eq_left hl]
        simp only [nextFour,ha,show u.val = i from rfl,ite_eq_right e]
  have hz : 0 < k := by omega
  have hc := h.close w g he (by intro j _; simp [g,hz]) x.1.val x.1.isLt x.2
  simpa [g,hz,x.1.isLt] using hc

lemma connected (hk : 2 ≤ k) (h : Good k c t) (w : Bool) :
    (factor k c t w).Connected := by
  classical
  constructor
  intro x y
  let G := factor k c t w
  let f : V k → Bool := fun z => decide (G.Reachable x z)
  have hf (u v : V k) (e : G.Adj u v) : f u = f v := by
    have h' : G.Reachable x u ↔ G.Reachable x v :=
      ⟨fun a => a.trans e.reachable,fun a => a.trans e.reachable.symm⟩
    simp [f,h']
  have he := (constant hk h w f hf x).trans (constant hk h w f hf y).symm
  have hr : G.Reachable x x := .rfl
  simpa [f,hr] using he

end Quad

open Quad in
theorem four_torus (k : ℕ) [NeZero k] (c : Fin 4) (hk : 2 ≤ k) (hc : k=2 → c ≠ 0) :
    HasHamiltonDecomp (fourTorus k c) 2 := by
  obtain ⟨t,h⟩ := arrange k c hk hc
  apply (perm_iff _ _ (by simp; omega)).mpr
  exact twoDecomp (connected hk h true) (connected hk h false)
    (regular hk hc h true) (regular hk hc h false) (cover hk h) (disjoint hk hc h)

end HamDecomp

end

section


namespace HamFour
open HamDecomp SimpleGraph

lemma transport {V W : Type} {P : SimpleGraph V} {G : SimpleGraph W}
    (e : V ≃ W) (adj : ∀ x y, P.Adj x y ↔ G.Adj (e x) (e y)) {k : ℕ}
    (h : PermDecomp P k) : PermDecomp G k := by
  obtain ⟨π,hc,ha,hd,he⟩ := h
  let E := e.permCongrHom
  have eE (p : Equiv.Perm V) (x : V) : E p (e x) = e (p x) := by
    change (e.permCongr p) _ = _
    rw [Equiv.permCongr_apply,e.symm_apply_apply]
  refine ⟨fun i => E (π i), ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨(E (π i)).bijective.bijOn_univ, ?_⟩
    intro x _ y _
    obtain ⟨a,rfl⟩ := e.surjective x
    obtain ⟨b,rfl⟩ := e.surjective y
    obtain ⟨z,hz⟩ := (hc i).2 (Set.mem_univ a) (Set.mem_univ b)
    exact ⟨z, by rw [← map_zpow,eE,hz]⟩
  · intro i x
    obtain ⟨a,rfl⟩ := e.surjective x
    rw [eE]
    exact (adj _ _).mp (ha i a)
  · intro i j hij x
    obtain ⟨a,rfl⟩ := e.surjective x
    rw [← map_inv,eE,eE,eE]
    exact ⟨fun h => (hd i j hij a).1 (e.injective h), fun h => (hd i j hij a).2 (e.injective h)⟩
  · intro d
    induction d using Sym2.inductionOn with
    | _ x y =>
      intro hxy
      obtain ⟨a,rfl⟩ := e.surjective x
      obtain ⟨b,rfl⟩ := e.surjective y
      obtain ⟨i,t,h⟩ := he s(a,b) ((adj _ _).mpr hxy)
      refine ⟨i,e t,?_⟩
      rw [eE]
      exact congrArg (Sym2.map e) h

def TorusSolved : Prop := ∀ (k : ℕ) [NeZero k] (c : Fin 4), 2 ≤ k →
  (k = 2 → c ≠ 0) → HasHamiltonDecomp (fourTorus k c) 2

def PairSolved : Prop := ∀ {A : Type} [AddCommGroup A] [Fintype A] {a b : A},
  HamTorus.Spans a b → 3 ≤ addOrderOf a → 3 ≤ addOrderOf b → a ≠ b → a ≠ -b →
    PermDecomp (SimpleGraph.addCayley ({a,-a,b,-b} : Set A)) 2

variable {A : Type} [AddCommGroup A] {r s : A}

def col (r s : A) (i : Fin 4) : A :=
  if i=0 then 0 else if i=1 then r else if i=2 then r+s else s

structure Square (r s : A) : Prop where
  r0 : r ≠ 0
  s0 : s ≠ 0
  rs : r ≠ s
  nr : -r = r
  ns : -s = s

namespace Square
variable (d : Square r s)
include d

lemma rr : r+r = 0 := by simpa only [d.nr] using neg_add_cancel r 
lemma ss : s+s = 0 := by simpa only [d.ns] using neg_add_cancel s 

lemma injective : Function.Injective (col r s) := by
  intro i j h
  have hr := d.r0
  have hs := d.s0
  have hrs := d.rs
  have hz : r+s ≠ 0 := by rw [ne_eq, add_eq_zero_iff_eq_neg, d.ns]; exact hrs
  fin_cases i <;> fin_cases j <;> norm_num [col] at h ⊢ <;> grind

lemma add_r (i) : col r s (flipFour 1 i) = col r s i + r := by
  have h : r+s+r=s := by rw [add_right_comm,d.rr,zero_add]
  fin_cases i <;> norm_num [col,flipFour, d.rr, h, add_comm s r]
lemma add_s (i) : col r s (flipFour 3 i) = col r s i + s := by
  have h : r+s+s=r := by rw [add_assoc,d.ss,add_zero]
  fin_cases i <;> norm_num [col,flipFour, d.ss, h]

lemma add (c i) : col r s (flipFour c i) = col r s i + col r s c := by
  have e : flipFour 2 i = flipFour 3 (flipFour 1 i) := by fin_cases i <;> decide
  fin_cases c
  · simp [flipFour,col]
  · exact d.add_r i
  · change col r s (flipFour 2 i) = col r s i + (r+s)
    rw [e,d.add_s,d.add_r,add_assoc]
  · exact d.add_s i

lemma neg (i) : -col r s i = col r s i := by
  fin_cases i <;> norm_num [col,d.nr,d.ns,neg_add,add_comm s r]

def K : AddSubgroup A := by
  refine { carrier := Set.range (col r s), zero_mem' := ⟨0,rfl⟩, add_mem' := ?_, neg_mem' := ?_ }
  · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    exact ⟨flipFour j i,d.add j i⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨i,(d.neg i).symm⟩

lemma mem_iff (x) : x ∈ d.K ↔ x=0 ∨ x=r ∨ x=r+s ∨ x=s := by
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> norm_num [col]
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩

lemma neg_mem {x : A} (h : x ∈ d.K) : -x = x := by
  obtain ⟨i,rfl⟩ := h
  exact d.neg i

end Square
end HamFour

end

section


namespace HamFour
open HamDecomp SimpleGraph AddSubgroup
open scoped Fin.CommRing

variable {A : Type} [AddCommGroup A] {r s : A} {S : Set A}
variable {k : ℕ} [NeZero k] {c : Fin 4} {b : Fin k → A}

structure Valid (S : Set A) : Prop where
  nz : 0 ∉ S
  neg : ∀ x ∈ S, -x ∈ S
  top : closure S = ⊤

def coord (r s : A) (b : Fin k → A) (x : Fin k × Fin 4) := b x.1 + col r s x.2

def step (r s : A) (b : Fin k → A) (c : Fin 4) (i : Fin k) :=
  b (i+1) + (if i.val+1=k then col r s c else 0) - b i

structure Layout (S : Set A) (d : Square r s) (b : Fin k → A) (c : Fin 4) : Prop where
  start : b 0 = 0
  rows : ∀ i j, b i - b j ∈ d.K → i = j
  edges : ∀ i, S = {r,s,-step r s b c i,step r s b c (i+1)}

lemma square_adj : ∀ i j : Fin 4, (cycleGraph 4).Adj i j ↔
    j = flipFour 1 i ∨ j = flipFour 3 i := by decide

lemma flip_involutive : ∀ c i : Fin 4, flipFour c (flipFour c i) = i := by decide

lemma next_injective : Function.Injective (nextFour (k:=k) c) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  have hij : i = j := add_right_cancel (show i+1=j+1 from congrArg Prod.fst h)
  subst j
  have hxy := congrArg Prod.snd h
  simp only [nextFour] at hxy
  split at hxy
  · have := congrArg (flipFour c) hxy
    simp only [flip_involutive] at this
    exact Prod.ext rfl this
  · exact Prod.ext rfl hxy

namespace Layout
variable {d : Square r s} (L : Layout S d b c)

include L in
lemma inj : Function.Injective (coord r s b) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  change b i + col r s x = b j + col r s y at h
  have hi : b i - b j = col r s y - col r s x := by
    rw [sub_eq_sub_iff_add_eq_add]
    exact h.trans (add_comm _ _)
  have ij := L.rows i j (by
    rw [hi]
    exact d.K.sub_mem (show col r s y ∈ d.K from ⟨y,rfl⟩) (show col r s x ∈ d.K from ⟨x,rfl⟩))
  subst j
  exact Prod.ext rfl (d.injective (add_left_cancel h))

lemma next (d : Square r s) (c : Fin 4) (b : Fin k → A) (x : Fin k × Fin 4) :
    coord r s b (nextFour c x) = coord r s b x + step r s b c x.1 := by
  simp only [coord,step,nextFour]
  split
  · rw [d.add]
    abel
  · abel

include L in
lemma cover (x : Fin k × Fin 4) (v : A) :
    -coord r s b x + v ∈ S ↔
    ∃ y : Fin k × Fin 4, ((x.1=y.1 ∧ (cycleGraph 4).Adj x.2 y.2) ∨
        nextFour c x = y ∨ nextFour c y = x) ∧ coord r s b y = v := by
  obtain ⟨z,hz⟩ := Finite.surjective_of_injective (next_injective (k:=k) (c:=c)) x
  have hz1 : z.1+1=x.1 := congrArg Prod.fst hz
  have hz2 : coord r s b x + -step r s b c z.1 = coord r s b z := by
    rw [← hz,next d]
    abel
  have er : coord r s b x + r = coord r s b (x.1,flipFour 1 x.2) := by
    simp only [coord,d.add_r,add_assoc]
  have es : coord r s b x + s = coord r s b (x.1,flipFour 3 x.2) := by
    simp only [coord,d.add_s,add_assoc]
  rw [L.edges z.1,hz1]
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,neg_add_eq_iff_eq_add,er,es,hz2,← next d]
  constructor
  · rintro (e|e|e|e)
    · exact ⟨(x.1,flipFour 1 x.2), Or.inl ⟨rfl, (square_adj _ _).mpr (Or.inl rfl)⟩, e.symm⟩
    · exact ⟨(x.1,flipFour 3 x.2), Or.inl ⟨rfl, (square_adj _ _).mpr (Or.inr rfl)⟩, e.symm⟩
    · exact ⟨_, Or.inr (Or.inr hz), e.symm⟩
    · exact ⟨_, Or.inr (Or.inl rfl), e.symm⟩
  · rintro ⟨y,⟨e,h⟩|e|e,rfl⟩
    · rcases (square_adj _ _).mp h with u|u
      · exact Or.inl (congrArg _ (Prod.ext e.symm u))
      · exact Or.inr (Or.inl (congrArg _ (Prod.ext e.symm u)))
    · exact Or.inr (Or.inr (Or.inr (congrArg _ e.symm)))
    · exact Or.inr (Or.inr (Or.inl (congrArg _ (next_injective (e.trans hz.symm)))))

include L in
lemma surj (h : Valid S) : Function.Surjective (coord r s b) := by
  have move (x y : A) (hy : y ∈ S) (hx : ∃ a, coord r s b a = x) :
      ∃ a, coord r s b a = x+y := by
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨u,_,hu⟩ := (L.cover a (coord r s b a+y)).mp (by simpa using hy)
    exact ⟨u,hu⟩
  intro v
  have hm : v ∈ closure S := by rw [h.top]; trivial
  exact closure_induction_right (p:=fun x _ => ∃ a, coord r s b a=x)
    ⟨(0,0),by simp [coord,L.start,col]⟩
    (fun x _ y hy hx => move x y hy hx)
    (fun x _ y hy hx => move x (-y) (h.neg _ hy) hx) hm

include L in
lemma adj (h : Valid S) (x y : Fin k × Fin 4) :
    (fourTorus k c).Adj x y ↔
      (addCayley S).Adj (coord r s b x) (coord r s b y) := by
  rw [addCayley_adj]
  constructor
  · rintro ⟨ne,hxy⟩
    exact ⟨fun e => ne (L.inj e), Or.inl ((L.cover _ _).mpr ⟨y,hxy,rfl⟩)⟩
  · rintro ⟨ne,hxy⟩
    have f : -coord r s b x + coord r s b y ∈ S := by
      rcases hxy with u|u
      · exact u
      · have a := h.neg _ u
        rwa [neg_add_rev,neg_neg] at a
    obtain ⟨z,hz,e⟩ := (L.cover _ _).mp f
    have := L.inj e
    subst z
    exact ⟨fun e => ne (congrArg _ e),hz⟩

include L in
lemma solve (torus : TorusSolved) (h : Valid S) (hk : 2 ≤ k) (hc : k = 2 → c ≠ 0) :
    PermDecomp (addCayley S) 2 := by
  have hn : 3 ≤ Fintype.card (Fin k × Fin 4) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    omega
  have q := (perm_iff _ 2 hn).mp (torus k c hk hc)
  exact transport (Equiv.ofBijective _ ⟨L.inj,L.surj h⟩) (L.adj h) q

end Layout
end HamFour

end

section


namespace HamFour
open HamDecomp SimpleGraph AddSubgroup
open scoped Fin.CommRing

variable {A : Type} [AddCommGroup A] [Fintype A] {r s a : A} {S : Set A}

lemma square_mixed (torus : TorusSolved) (h : Valid S)
    (d : Square r s) (ha : -a ≠ a) (hs : S = {r,s,a,-a}) :
    PermDecomp (addCayley S) 2 := by
  let π := QuotientAddGroup.mk' d.K
  let k := addOrderOf (π a)
  have hka : k • π a = 0 := addOrderOf_nsmul_eq_zero _
  have hk : 2 ≤ k := by
    have hp : 0 < k := addOrderOf_pos _
    by_contra! hk
    have he : k = 1 := by omega
    rw [he,one_nsmul] at hka
    exact ha (d.neg_mem ((QuotientAddGroup.eq_zero_iff a).mp hka))
  let _ : NeZero k := ⟨by omega⟩
  have hw : k • a ∈ d.K := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change π (k • a) = _
    rw [map_nsmul,hka]
  obtain ⟨c,hc⟩ := hw
  have hc' (he : k = 2) : c ≠ 0 := by
    rintro rfl
    rw [he,two_nsmul] at hc
    exact ha (neg_eq_iff_add_eq_zero.mpr hc.symm)
  let b := fun i : Fin k => i.val • a
  have hd (i : Fin k) : step r s b c i = a := by
    have val : (i+1).val = (i.val+1) % k := by
      rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < k)]
    unfold step b
    rw [val]
    split
    next he =>
      rw [he,Nat.mod_self,zero_smul,zero_add,hc,congrArg (fun n : ℕ => n • a) he.symm,succ_nsmul]
      abel
    next he =>
      rw [Nat.mod_eq_of_lt (show i.val+1<k by omega),succ_nsmul]
      abel
  have H : Layout S d b c := by
    refine ⟨by simp [b], ?_, ?_⟩
    · intro i j hij
      have z : π (b i - b j) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr hij
      unfold b at z
      rw [map_sub,map_nsmul,map_nsmul,sub_eq_zero] at z
      exact Fin.ext ((nsmul_eq_nsmul_iff_modEq.mp z).eq_of_lt_of_lt i.isLt j.isLt)
    · intro i
      rw [hd,hd,hs]
      ext x
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      tauto
  exact H.solve torus h hk hc'

end HamFour

end

section


namespace HamFour
open HamDecomp SimpleGraph AddSubgroup

variable {A : Type} [AddCommGroup A] {r s a b : A} {S : Set A}

lemma swap_last (r s a b : A) : ({r,s,a,b} : Set A) = {r,s,b,a} := by
  ext x
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  tauto

lemma square_self (torus : TorusSolved) (h : Valid S)
    (d : Square r s) (e : Square a b) (hs : S = {r,s,a,b})
    (ha : a ∉ d.K) (hb : b ∉ d.K) :
    PermDecomp (addCayley S) 2 := by
  by_cases hab : a+b ∈ d.K
  · obtain ⟨c,hc⟩ := hab
    have hc' : c ≠ 0 := by
      intro he
      rw [he] at hc
      have z : a+b=0 := hc.symm
      rw [add_eq_zero_iff_eq_neg,e.ns] at z
      exact e.rs z
    let u := fun i : Fin 2 => if i=0 then 0 else a
    have f0 : step r s u c 0 = a := by
      change a+0-0 = a
      simp
    have f1 : step r s u c 1 = b := by
      change 0 + col r s c - a = b
      rw [hc]
      abel
    have f01 : S = {r,s,-step r s u c 0,step r s u c 1} := by rw [hs,f0,f1,e.nr]
    have f10 : S = {r,s,-step r s u c 1,step r s u c 0} := by rw [hs,f0,f1,e.ns,swap_last]
    have l : Layout S d u c := by
      refine ⟨rfl,?_,?_⟩
      · intro i j hij
        fin_cases i <;> fin_cases j
        · rfl
        · change 0-a ∈ d.K at hij
          rw [zero_sub,e.nr] at hij
          exact (ha hij).elim
        · change a-0 ∈ d.K at hij
          rw [sub_zero] at hij
          exact (ha hij).elim
        · rfl
      · intro i
        fin_cases i
        · exact f01
        · exact f10
    exact l.solve torus h le_rfl (fun _ => hc')
  · let u := col a b
    have f0 : step r s u 0 0 = a := by
      change a+0-0 = a
      simp
    have f1 : step r s u 0 1 = b := by
      change (a+b)+0-a = b
      abel
    have f2 : step r s u 0 2 = a := by
      change b+0-(a+b)=a
      rw [show b+0-(a+b) = -a by abel,e.nr]
    have f3 : step r s u 0 3 = b := by
      change (0:A)+0-b=b
      rw [zero_add,zero_sub,e.ns]
    have f01 : S = {r,s,-step r s u 0 0,step r s u 0 1} := by rw [hs,f0,f1,e.nr]
    have f12 : S = {r,s,-step r s u 0 1,step r s u 0 2} := by rw [hs,f1,f2,e.ns,swap_last]
    have f23 : S = {r,s,-step r s u 0 2,step r s u 0 3} := by rw [hs,f2,f3,e.nr]
    have f30 : S = {r,s,-step r s u 0 3,step r s u 0 0} := by rw [hs,f3,f0,e.ns,swap_last]
    have l : Layout S d u 0 := by
      refine ⟨rfl,?_,?_⟩
      · intro i j hij
        have z : u i - u j ∈ e.K := e.K.sub_mem (show u i ∈ e.K from ⟨i,rfl⟩)
          (show u j ∈ e.K from ⟨j,rfl⟩)
        rcases (e.mem_iff _).mp z with z|z|z|z
        · exact e.injective (sub_eq_zero.mp z)
        · exact (ha (z ▸ hij)).elim
        · exact (hab (z ▸ hij)).elim
        · exact (hb (z ▸ hij)).elim
      · intro i
        fin_cases i
        · exact f01
        · exact f12
        · exact f23
        · exact f30
    exact l.solve torus h (by decide) (by decide)

lemma square_switch (torus : TorusSolved) (h : Valid S)
    (d : Square r s) (e : Square a b) (hs : S = {r,s,a,b})
    (hra : r ≠ a) (hrb : r ≠ b) (hsa : s ≠ a) (hsb : s ≠ b)
    (ha : a ∈ d.K) : PermDecomp (addCayley S) 2 := by
  have h' : a = r+s := by
    rcases (d.mem_iff _).mp ha with z|z|z|z
    · exact (e.r0 z).elim
    · exact (hra z.symm).elim
    · exact z
    · exact (hsa z.symm).elim
  have d' : Square r b := ⟨d.r0,e.s0,hrb,d.nr,e.ns⟩
  have e' : Square s a := ⟨d.s0,e.r0,hsa,d.ns,e.nr⟩
  apply square_self torus h d' e'
  · rw [hs]
    ext x
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    tauto
  · rw [d'.mem_iff]
    rintro (z|z|z|z)
    · exact d.s0 z
    · exact d.rs z.symm
    · apply e.rs
      rw [h',z,← add_assoc,d.rr,zero_add]
    · exact hsb z
  · rw [d'.mem_iff]
    rintro (z|z|z|z)
    · exact e.r0 z
    · exact hra z.symm
    · exact hsb (add_left_cancel (h'.symm.trans z))
    · exact e.rs z

lemma all_self (torus : TorusSolved) (h : Valid S)
    (d : Square r s) (e : Square a b) (hs : S = {r,s,a,b})
    (hra : r ≠ a) (hrb : r ≠ b) (hsa : s ≠ a) (hsb : s ≠ b) :
    PermDecomp (addCayley S) 2 := by
  by_cases ha : a ∈ d.K
  · exact square_switch torus h d e hs hra hrb hsa hsb ha
  by_cases hb : b ∈ d.K
  · have e' : Square b a := ⟨e.s0,e.r0,e.rs.symm,e.ns,e.nr⟩
    exact square_switch torus h d e' (hs.trans (swap_last _ _ _ _)) hrb hra hsb hsa hb
  exact square_self torus h d e hs ha hb

end HamFour

end

section


namespace HamFour
open HamDecomp SimpleGraph AddSubgroup Finset

variable {A : Type} [AddCommGroup A] [Fintype A] {r s a b : A}

lemma order_ge_three (ha : -a ≠ a) : 3 ≤ addOrderOf a := by
  have hp := addOrderOf_pos a
  have h := addOrderOf_nsmul_eq_zero a
  by_contra! hlt
  rcases (show addOrderOf a = 1 ∨ addOrderOf a = 2 by omega) with he|he
  · rw [he,one_nsmul] at h
    exact ha (by rw [h,neg_zero])
  · rw [he,two_nsmul] at h
    exact ha (neg_eq_iff_add_eq_zero.mpr h)

omit [Fintype A] in
lemma pair_span {S : Set A} (h : Valid S) (hs : S = {a,-a,b,-b}) : HamTorus.Spans a b := by
  intro x
  have hx : x ∈ closure S := by rw [h.top]; trivial
  refine closure_induction (p:=fun x _ => ∃ i j : ℤ, x = i • a + j • b) ?_ ?_ ?_ ?_ hx
  · intro y hy
    rw [hs] at hy
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · exact ⟨1,0,by simp⟩
    · exact ⟨-1,0,by simp⟩
    · exact ⟨0,1,by simp⟩
    · exact ⟨0,-1,by simp⟩
  · exact ⟨0,0,by simp⟩
  · rintro x y _ _ ⟨i,j,rfl⟩ ⟨m,n,rfl⟩
    exact ⟨i+m,j+n,by rw [add_smul,add_smul]; abel⟩
  · rintro x _ ⟨i,j,rfl⟩
    exact ⟨-i,-j,by rw [neg_smul,neg_smul]; abel⟩

lemma solve_nonself (pair : PairSolved) (torus : TorusSolved)
    {S : Set A} (h : Valid S) (ha : -a ≠ a) (hs : S = {a,-a,r,s})
    (hr : r ≠ a) (hr' : r ≠ -a) (ht : s ≠ a) (ht' : s ≠ -a) (hrs : r ≠ s) :
    PermDecomp (addCayley S) 2 := by
  have f (x : A) (hx : x = r ∨ x = s) (p : x ≠ a) (q : x ≠ -a) : -x = r ∨ -x = s := by
    have mem := h.neg x (by rw [hs]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
    rw [hs] at mem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at mem
    rcases mem with e|e|e
    · exact (q (neg_eq_iff_eq_neg.mp e)).elim
    · exact (p (neg_inj.mp e)).elim
    · exact e
  rcases f r (Or.inl rfl) hr hr' with nr|nr
  · have ns := (f s (Or.inr rfl) ht ht').resolve_left (fun e => hrs (nr.symm.trans (neg_eq_iff_eq_neg.mp e).symm))
    have r0 : r ≠ 0 := by
      intro e
      exact h.nz (by rw [hs]; simp [e])
    have s0 : s ≠ 0 := by
      intro e
      exact h.nz (by rw [hs]; simp [e])
    apply square_mixed torus h (r:=r) (s:=s) ⟨r0,s0,hrs,nr,ns⟩ ha
    rw [hs]
    ext x
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    tauto
  · have eq : S = {a,-a,r,-r} := by rw [nr,hs]
    rw [eq]
    exact pair (pair_span h eq) (order_ge_three ha) (order_ge_three (nr ▸ hrs.symm))
      hr.symm (fun e => hr' (neg_eq_iff_eq_neg.mp e.symm))

variable [DecidableEq A]

lemma solve (pair : PairSolved) (torus : TorusSolved) (S : Finset A)
    (h : Valid (S : Set A)) (hc : S.card = 4) : PermDecomp (addCayley (S : Set A)) 2 := by
  by_cases ex : ∃ a ∈ S, -a ≠ a
  · obtain ⟨a,ha,hn⟩ := ex
    have ha' : -a ∈ S.erase a := mem_erase.mpr ⟨hn,h.neg _ ha⟩
    let R := (S.erase a).erase (-a)
    have cr : R.card = 2 := by
      unfold R
      rw [card_erase_of_mem ha',card_erase_of_mem ha,hc]
    obtain ⟨r,s,hrs,he⟩ := card_eq_two.mp cr
    have hr : r ∈ R := by rw [he]; simp
    have ht : s ∈ R := by rw [he]; simp
    have eq : (S : Set A) = {a,-a,r,s} := by
      have u : S = {a,-a,r,s} := by
        calc
          S = insert a (insert (-a) R) := by unfold R; rw [insert_erase ha',insert_erase ha]
          _ = _ := by rw [he]
      rw [u]
      simp
    simp only [R, mem_erase] at hr ht
    exact solve_nonself pair torus h hn eq hr.2.1 hr.1 ht.2.1 ht.1 hrs
  · push Not at ex
    obtain ⟨r,s,a,b,hrs,hra,hrb,hsa,hsb,hab,he⟩ := card_eq_four.mp hc
    have mr : r ∈ S := by rw [he]; simp
    have ms : s ∈ S := by rw [he]; simp
    have ma : a ∈ S := by rw [he]; simp
    have mb : b ∈ S := by rw [he]; simp
    have nz (x) (hx : x ∈ S) : x ≠ 0 := fun e => h.nz (e ▸ hx)
    have d : Square r s := ⟨nz r mr,nz s ms,hrs,ex r mr,ex s ms⟩
    have e : Square a b := ⟨nz a ma,nz b mb,hab,ex a ma,ex b mb⟩
    exact all_self torus h d e (by rw [he]; simp) hra hrb hsa hsb

theorem four_complete (pair : PairSolved) (torus : TorusSolved)
    (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A)
    (h : 1 ≤ 2 ∧ (0 : A) ∉ S ∧ (∀ s ∈ S, -s ∈ S) ∧ S.card = 2 * 2 ∧
      AddSubgroup.closure (S : Set A) = ⊤) :
    HasHamiltonDecomp (SimpleGraph.addCayley (S : Set A)) 2 := by
  obtain ⟨_,h0,hn,hc,ht⟩ := h
  have hn' : 3 ≤ Fintype.card A := by have := card_le_univ S; omega
  exact (perm_iff _ 2 hn').mpr (solve pair torus S ⟨h0,hn,ht⟩ hc)

end HamFour

end


theorem Conjectures.AbelianCayleyHamilton.FourRegularComplete : (
by
  let HasHamiltonDecomp : ∀ {V : Type} [DecidableEq V], (SimpleGraph V → ℕ → Prop) :=
    fun {V} _ G k =>
      ∃ (u : Fin k → V) (c : ∀ i, G.Walk (u i) (u i)),
        (∀ i, (c i).IsHamiltonianCycle) ∧
        (∀ i j, (i ≠ j → ∀ e ∈ (c i).edges, e ∉ (c j).edges)) ∧
        (∀ e ∈ G.edgeSet, ∃ i, e ∈ (c i).edges)
  let IsValidCayleyGen : ∀ {A : Type} [AddCommGroup A], (Finset A → ℕ → Prop) :=
    fun {A} _ S k =>
      1 ≤ k ∧ (0 : A) ∉ S ∧ (∀ s ∈ S, -s ∈ S) ∧ S.card = 2 * k ∧
      AddSubgroup.closure (S : Set A) = ⊤
  exact ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A),
    IsValidCayleyGen S 2 → HasHamiltonDecomp (SimpleGraph.addCayley (S : Set A)) 2
) :=
  HamFour.four_complete (fun hs ha hb h1 h2 => HamTorus.solveFour hs ha hb h1 h2) HamDecomp.four_torus
