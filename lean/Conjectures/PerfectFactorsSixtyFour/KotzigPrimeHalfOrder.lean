import Mathlib

/-
Kotzig prime half-order construction.
Reference for the classical family: https://arxiv.org/abs/1810.08734
Following the two-layer suggestion of the perfect-factors-sixty-four desk.
The connectivity argument below uses invariance under translations.
-/

namespace PrimeHalfLayer

variable {p : ℕ} [Fact p.Prime]

abbrev Vertex (p : ℕ) := ZMod p × Bool
abbrev Row (p : ℕ) := ZMod p ⊕ {d : ZMod p // d ≠ 0}

-- Reflect both layers, replacing the two fixed points by one vertical edge.
def reflectRow (a : ZMod p) (v : Vertex p) : Vertex p :=
  (a - v.1, if a - v.1 = v.1 then !v.2 else v.2)

def across (d : ZMod p) (v : Vertex p) : Vertex p :=
  (if v.2 then v.1 - d else v.1 + d, !v.2)

def mate (i : Row p) : Vertex p → Vertex p :=
  Sum.elim reflectRow (fun d : {x : ZMod p // x ≠ 0} => across d.val) i

theorem regular (i : Row p) :
    Function.Involutive (mate i) ∧ ∀ v, mate i v ≠ v := by
  cases i with
  | inl a =>
    change Function.Involutive (reflectRow a) ∧ ∀ v, reflectRow a v ≠ v
    constructor
    · rintro ⟨x,b⟩
      by_cases h : a - x = x
      · simp [reflectRow, h]
      · simp [reflectRow, sub_sub_cancel, h, Ne.symm h]
    · rintro ⟨x,b⟩ he
      have h : a - x = x := congrArg Prod.fst he
      cases b <;> simp [reflectRow, h] at he
  | inr d =>
    change Function.Involutive (across d.val) ∧ ∀ v, across d.val v ≠ v
    constructor
    · rintro ⟨x,b⟩
      cases b <;> simp [across]
    · rintro ⟨x,b⟩
      cases b <;> simp [across]

theorem cross_ne (a : ZMod p) (d : {d : ZMod p // d ≠ 0}) (x : ZMod p) (b : Bool) :
    reflectRow a (x,b) ≠ across d.val (x,b) := by
  intro e
  by_cases h : a - x = x
  · have eq := congrArg Prod.fst e
    cases b with
    | false =>
      change a - x = x + d.val at eq
      rw [h] at eq
      exact d.property (by linear_combination -eq)
    | true =>
      change a - x = x - d.val at eq
      rw [h] at eq
      exact d.property (by linear_combination eq)
  · have eq := congrArg Prod.snd e
    cases b <;> simp [reflectRow, across, h] at eq

theorem separate (v : Vertex p) : Function.Injective (fun i : Row p => mate i v) := by
  rcases v with ⟨x,b⟩
  intro i j h
  rcases i with a | d <;> rcases j with a' | d'
  · have he : a - x = a' - x := congrArg Prod.fst h
    exact congrArg Sum.inl (show a = a' by linear_combination he)
  · exact (cross_ne a d' x b h).elim
  · exact (cross_ne a' d x b h.symm).elim
  · apply congrArg Sum.inr
    apply Subtype.ext
    have e : (across d.val (x,b)).1 = (across d'.val (x,b)).1 := congrArg Prod.fst h
    cases b with
    | false =>
      change x + d.val = x + d'.val at e
      linear_combination e
    | true =>
      change x - d.val = x - d'.val at e
      linear_combination -e

theorem translate (f : ZMod p → Bool) (d : ZMod p) (hd : d ≠ 0)
    (h : ∀ x, f (x + d) = f x) (x : ZMod p) : f x = f 0 := by
  have step (k : ℕ) : f ((k : ZMod p) * d) = f 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, h, ih]
  have e := step (x / d).val
  rwa [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hd] at e

theorem refl_color {a : ZMod p} {c : Vertex p → Bool}
    (h : ∀ v, c (reflectRow a v) = c v) (x : ZMod p) (b : Bool) :
    c (a - x,b) = c (x,b) := by
  by_cases e : a - x = x
  · rw [e]
  · simpa [reflectRow, e] using h (x,b)

theorem step_color {d : ZMod p} {c : Vertex p → Bool}
    (h : ∀ v, c (across d v) = c v) (x : ZMod p) :
    c (x + d,true) = c (x,false) := by
  simpa [across] using h (x,false)

theorem from_lower {c : Vertex p → Bool} {d : ZMod p}
    (h : ∀ v, c (across d v) = c v)
    (hl : ∀ x : ZMod p, c (x,false) = c (0,false)) (v : Vertex p) :
    c v = c (0,false) := by
  rcases v with ⟨x,b⟩
  cases b with
  | false => exact hl x
  | true =>
    have e := step_color h (x - d)
    rw [sub_add_cancel] at e
    exact e.trans (hl _)

theorem two_across (d e : ZMod p) (hne : d ≠ e) (c : Vertex p → Bool)
    (hd : ∀ v, c (across d v) = c v) (he : ∀ v, c (across e v) = c v)
    (v : Vertex p) : c v = c (0,false) := by
  refine from_lower hd ?_ v
  refine translate (fun x => c (x,false)) (d - e) (sub_ne_zero.mpr hne) ?_
  intro x
  have g := step_color he (x + (d - e))
  rw [show x + (d - e) + e = x + d by ring] at g
  exact g.symm.trans (step_color hd x)

theorem mixed (h2 : (2 : ZMod p) ≠ 0) (a d : ZMod p) (hd : d ≠ 0)
    (c : Vertex p → Bool) (ha : ∀ v, c (reflectRow a v) = c v)
    (hg : ∀ v, c (across d v) = c v) (v : Vertex p) : c v = c (0,false) := by
  refine from_lower hg ?_ v
  refine translate (fun x => c (x,false)) (-(2 * d)) (neg_ne_zero.mpr (mul_ne_zero h2 hd)) ?_
  intro x
  have g := step_color hg (x + -(2*d))
  rw [show x + -(2*d) + d = a - (a - x + d) by ring] at g
  exact g.symm.trans ((refl_color ha (a - x + d) true).trans
    ((step_color hg (a - x)).trans (refl_color ha x false)))

theorem two_reflect (h2 : (2 : ZMod p) ≠ 0) (a b : ZMod p) (hne : a ≠ b)
    (c : Vertex p → Bool) (ha : ∀ v, c (reflectRow a v) = c v)
    (hb : ∀ v, c (reflectRow b v) = c v) (v : Vertex p) : c v = c (0,false) := by
  have same (t : Bool) (x : ZMod p) : c (x,t) = c (0,t) := by
    refine translate (fun u => c (u,t)) (a-b) (sub_ne_zero.mpr hne) ?_ x
    intro u
    change c (u + (a - b), t) = c (u,t)
    rw [show u + (a - b) = a - (b - u) by ring]
    exact (refl_color ha (b-u) t).trans (refl_color hb u t)
  have mid : a - a / 2 = a / 2 := by
    have h := div_mul_cancel₀ a h2
    linear_combination -h
  have jump : c (a / 2,true) = c (a / 2,false) := by
    simpa only [reflectRow, mid, if_true, Bool.not_false] using ha (a / 2,false)
  rcases v with ⟨x,t⟩
  cases t with
  | false => exact same false x
  | true => exact (same true x).trans ((same true (a / 2)).symm.trans
      (jump.trans (same false (a / 2))))

theorem connected (h2 : (2 : ZMod p) ≠ 0) (i j : Row p) (hne : i ≠ j)
    (c : Vertex p → Bool) (hi : ∀ v, c (mate i v) = c v)
    (hj : ∀ v, c (mate j v) = c v) (v : Vertex p) : c v = c (0,false) := by
  rcases i with a | d <;> rcases j with b | e
  · exact two_reflect h2 a b (fun h => hne (congrArg Sum.inl h)) c hi hj v
  · exact mixed h2 a e.val e.property c hi hj v
  · exact mixed h2 b d.val d.property c hj hi v
  · exact two_across d.val e.val (fun h => hne (congrArg Sum.inr (Subtype.ext h))) c hi hj v

theorem vertex_count (n : ℕ) [Fact n.Prime] :
    Fintype.card (Vertex n) = 2 * n := by
  rw [Fintype.card_prod, ZMod.card, Fintype.card_bool, Nat.mul_comm]

theorem row_count (n : ℕ) [Fact n.Prime] :
    Fintype.card (Row n) = 2 * n - 1 := by
  have hn := (Fact.out : n.Prime).two_le
  rw [Fintype.card_sum, Fintype.card_subtype_compl (fun x : ZMod n => x = 0),
    Fintype.card_subtype_eq, ZMod.card]
  omega

theorem owner (u v : Vertex p) (hne : u ≠ v) : ∃! i, mate i u = v := by
  let f : Row p → {w : Vertex p // w ≠ u} := fun i => ⟨mate i u, (regular i).2 u⟩
  have hf : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨?_, ?_⟩
    · intro i j h
      exact separate u (congrArg Subtype.val h)
    · rw [row_count, Fintype.card_subtype_compl (fun w : Vertex p => w = u),
        Fintype.card_subtype_eq, vertex_count]
  obtain ⟨i,hi⟩ := hf.2 ⟨v,hne.symm⟩
  have e : mate i u = v := congrArg Subtype.val hi
  exact ⟨i,e,fun j hj => separate u (hj.trans e.symm)⟩

-- The four vertices have the three complementary pairings.
def small (i : Fin 3) (x : Fin 4) : Fin 4 :=
  if i = 0 then ([1,0,3,2] : List (Fin 4)).getD x.val 0
  else if i = 1 then ([2,3,0,1] : List (Fin 4)).getD x.val 0
  else ([3,2,1,0] : List (Fin 4)).getD x.val 0

theorem small_factors : ∀ i x, small i (small i x) = x ∧ small i x ≠ x := by
  decide +kernel

theorem small_owner : ∀ u v : Fin 4, u ≠ v →
    ∃ i, small i u = v ∧ ∀ j, small j u = v → j = i := by
  decide +kernel

theorem small_cover : ∀ i j : Fin 3, i ≠ j → ∀ u : Fin 4,
    u = 0 ∨ u = small i 0 ∨ u = small j 0 ∨ u = small i (small j 0) := by
  decide +kernel

end PrimeHalfLayer

open PrimeHalfLayer

theorem Conjectures.PerfectFactorsSixtyFour.KotzigPrimeHalfOrder : (∀ n : ℕ, 1 ≤ n → Nat.Prime n →
  ∃ m : Fin (2 * n - 1) → Fin (2 * n) → Fin (2 * n),
    (∀ i, Function.Involutive (m i) ∧ ∀ v, m i v ≠ v) ∧
    (∀ u v : Fin (2 * n), u ≠ v → ∃! i, m i u = v) ∧
    (∀ i j : Fin (2 * n - 1), i ≠ j →
      ∀ c : Fin (2 * n) → Bool,
        (∀ v, c (m i v) = c v) →
        (∀ v, c (m j v) = c v) →
        ∀ u v, c u = c v)) := by
  intro n _ hn
  by_cases hn2 : n = 2
  · subst n
    refine ⟨small, ?_, ?_, ?_⟩
    · exact fun i => ⟨fun x => (small_factors i x).1, fun x => (small_factors i x).2⟩
    · intro u v huv
      obtain ⟨i,hi,hu⟩ := small_owner u v huv
      exact ⟨i, hi, hu⟩
    · intro i j hij c hi hj u v
      have same (x : Fin 4) : c x = c 0 := by
        rcases small_cover i j hij x with h | h | h | h
        · rw [h]
        · rw [h, hi]
        · rw [h, hj]
        · rw [h, hi, hj]
      exact (same u).trans (same v).symm
  letI : Fact n.Prime := ⟨hn⟩
  have h2 : (2 : ZMod n) ≠ 0 := by
    have hlt : 2 < n := lt_of_le_of_ne hn.two_le (Ne.symm hn2)
    have hz : ((2 : ℕ) : ZMod n) ≠ 0 := by
      intro h
      have e := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at e
      omega
    simpa using hz
  let e := (Fintype.equivFinOfCardEq (vertex_count n)).symm
  let r := (Fintype.equivFinOfCardEq (row_count n)).symm
  let m := fun i x => e.symm (mate (r i) (e x))
  have act (i x) : e (m i x) = mate (r i) (e x) := e.apply_symm_apply _
  refine ⟨m, ?_, ?_, ?_⟩
  · intro i
    constructor
    · intro x
      apply e.injective
      rw [act, act, (regular (r i)).1 (e x)]
    · intro x hx
      exact (regular (r i)).2 (e x) ((act i x).symm.trans (congrArg e hx))
  · intro u v huv
    obtain ⟨a,ha,hu⟩ := owner (e u) (e v) (fun h => huv (e.injective h))
    refine ⟨r.symm a, e.injective ?_, ?_⟩
    · rw [act, r.apply_symm_apply, ha]
    · intro j hj
      apply r.injective
      rw [r.apply_symm_apply]
      exact hu _ ((act j u).symm.trans (congrArg e hj))
  · intro i j hij c hi hj u v
    let b := fun w => c (e.symm w)
    have lift (k) (h : ∀ x, c (m k x) = c x) (w : Vertex n) : b (mate (r k) w) = b w := by
      simpa only [m, b, e.apply_symm_apply] using h (e.symm w)
    have both := connected h2 (r i) (r j) (fun h => hij (r.injective h)) b (lift i hi) (lift j hj)
    simpa only [b, e.symm_apply_apply] using (both (e u)).trans (both (e v)).symm
