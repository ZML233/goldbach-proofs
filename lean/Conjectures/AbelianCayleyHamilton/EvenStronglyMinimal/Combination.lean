import Conjectures.AbelianCayleyHamilton.EvenStronglyMinimal.FourNetwork

namespace EvenLift
open Equiv Finset
open scoped Fin.CommRing

open HamDecomp

variable {A Q I : Type} [Fintype Q] {π : A → Q} {v : Perm A} {w : ℕ} [NeZero w]
  {p : I → Perm Q} {r : I → Perm A}

lemma Data.arcs (S : Data v π r p w) (G : SimpleGraph A) (size : 9 ≤ Fintype.card Q)
    (dis : ∀ i j, i≠j → ∀ x, p j x ≠ p i x ∧ p j x ≠ (p i)⁻¹ x)
    (cov : ∀ x y, G.Adj x y ↔ (y=v x ∨ x=v y) ∨ ∃ i, r i x=y ∨ r i y=x) :
    Arcs G (dirs v r) := by
  have ne (i x) := HamOdd.Place.lengths (S.tour i) size x
  have diff (i x) : v x ≠ r i x := by
    intro eq
    have u := congrArg π eq
    rw [S.fibres.same,S.pr] at u
    exact (ne _ _).1 u.symm
  refine ⟨?_,?_,?_⟩
  · rintro x (_|i) (_|j) e
    · rfl
    · exact (diff j x e).elim
    · exact (diff i x e.symm).elim
    apply congrArg some
    by_contra n
    have u := congrArg π (show r i x = r j x from e)
    rw [S.pr,S.pr] at u
    exact (dis _ _ n _).1 u.symm
  · rintro x (_|i) (_|j) e
    · have dvd := (S.fibres.period x 2).mp (by rw [sq,Perm.mul_apply]; exact e)
      have := Nat.le_of_dvd (by decide : 0<2) dvd
      have := S.width
      omega
    · have u := congrArg π (show v (r j x)=x from e)
      rw [S.fibres.same,S.pr] at u
      exact (ne _ _).1 u
    · have u := congrArg π (show r i (v x)=x from e)
      rw [S.pr,S.fibres.same] at u
      exact (ne _ _).1 u
    have u := congrArg π (show r i (r j x)=x from e)
    rw [S.pr,S.pr] at u
    by_cases e : i=j
    · subst j; exact (ne _ _).2.1 u
    exact (dis _ _ e _).2 ((p i).eq_symm_apply.mpr u)
  intro x y
  rw [cov]
  constructor
  · rintro (h|⟨i,h⟩)
    · exact ⟨none,h.imp Eq.symm Eq.symm⟩
    exact ⟨some i,h⟩
  rintro ⟨_|i,h⟩
  · exact .inl (h.imp Eq.symm Eq.symm)
  exact .inr ⟨i,h⟩

/- Put a direction with an even number of circuits first whenever
   one exists. This is the only choice needed before placement. -/
theorem combination : Merge := by
  classical
  intro A Q _ _ _ _ G a φ k p q hk hq ev hw sur ker coords hp pr comm hd angles cover
  obtain ⟨ℓ,η,hl,ha,hη⟩ := coords
  let w := addOrderOf a
  letI : NeZero w := ⟨by unfold w; omega⟩
  let v := Equiv.addRight a
  have height (x) : η (v x) = η x+1 := by change η (x+a) = _; rw [map_add,ha]
  have fib : Fibres v φ w := fibresOfGen a φ sur ker rfl
  have c (i) (x) : q i (v x) = v (q i x) := comm i x
  have exist (i) : Nonempty (Bands v (q i) w) :=
    Orbit.make fib (hp i) (pr i) (c i) (separateBy ℓ hl η height (hη i))
  let B (i) := Classical.choice (exist i)
  obtain ⟨m,choose⟩ : ∃ m, Even (B m).t ∨ ∀ i, Odd (B i).t := by
    by_cases h : ∃ i, Even (B i).t
    · obtain ⟨i,e⟩ := h
      exact ⟨i,.inl e⟩
    exact ⟨⟨0,by omega⟩,.inr (fun i => Nat.not_even_iff_odd.mp (fun e => h ⟨i,e⟩))⟩
  let J := Fin (k-1)
  have card : Fintype.card (Option J) = k := by simp [J]; omega
  let d := Fintype.equivFinOfCardEq card
  let e : Option J ≃ Fin k := d.trans (Equiv.swap (d none) m)
  have em : e none = m := Equiv.swap_apply_left _ _
  let P (i) := p (e i)
  let R (i) := q (e i)
  let S : Data v φ R P w :=
    ⟨fib,fun i => hp (e i),fun i => pr (e i),fun i => c (e i),fun i => B (e i),
      by unfold w; have := Nat.even_iff.mp ev; omega,ev⟩
  let H : Heights v R := ⟨ℓ,hl,η,height,fun i => hη (e i)⟩
  let j : J := ⟨0,by omega⟩
  have size : 3^(Fintype.card J+1) ≤ Fintype.card Q := by
    rw [← Fintype.card_option,card]; exact hq
  have arcs : Arcs G (dirs v R) := by
    apply S.arcs G (HamOdd.Place.size j size) (fun i j h => hd _ _ (e.injective.ne h))
    intro x y
    rw [cover]
    refine or_congr Iff.rfl ?_
    exact ⟨fun ⟨i,h⟩ => ⟨e.symm i,by unfold R; rw [e.apply_symm_apply]; exact h⟩,
      fun ⟨i,h⟩ => ⟨e i,h⟩⟩
  suffices PermDecomp G (Fintype.card (Option J) + 1) by rwa [card] at this
  rcases choose with even|odd
  · have first : Even (S.bands none).t := by change Even (B (e none)).t; rw [em]; exact even
    apply Family.hasEven S G arcs H j size first
    intro i y
    have ne : e none ≠ e (some i) := e.injective.ne (by simp)
    exact (angles _ _ ne y).imp (fun h => ⟨hd _ _ ne y,h⟩)
      (fun h => ⟨hd _ _ ne (P (some i) y),h⟩)
  exact Family.allOdd S G arcs j size (fun i => odd (e i))

end EvenLift
