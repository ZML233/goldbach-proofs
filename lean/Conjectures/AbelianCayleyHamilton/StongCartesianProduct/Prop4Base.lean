import Mathlib

namespace HamDecomp.StongProp4
open SimpleGraph

/-- Stong (1991), Definition 3 (p. 175): an orthogonal collection for a Hamilton decomposition
`π : Fin t → Equiv.Perm V` of `H`. -/
def HasOrthogonalCollection {V : Type} [Fintype V] [DecidableEq V] {t : ℕ}
    (π : Fin t → Equiv.Perm V) : Prop :=
  ∃ (last : Fin t) (ctr : Fin t → V) (e1 e2 : V),
    let P : Fin t → Finset V := fun i => {(π i)⁻¹ (ctr i), ctr i, π i (ctr i)}
    let E : Finset V :=
      if Odd (Fintype.card V) then {e1, π last e1}
      else {e1, π last e1, e2, π last e2}
    (Even (Fintype.card V) → Disjoint ({e1, π last e1} : Finset V) {e2, π last e2}) ∧
    (∀ i, i ≠ last → Disjoint (P i) E) ∧
    (∀ i j, i ≠ last → j ≠ last → i ≠ j → Disjoint (P i) (P j))

/-! ### A small tree-certificate checker for windows around three vertices

A slot `(s, w, i)` with `s < 3`, `w < 4`, `i < 4` has index `16 s + 4 w + i`.  It stands for the
vertex at offset `-2, -1, 1, 2` from the `s`-th vertex along the `w`-th cycle.
Atom `12 s + 3 w + k` says that the `k`-th window at `s` in cycle `w` is single.
Atom `36 + 48 p + q` says that slots `p` and `q` are the same vertex.
Literal `2 a` is the atom `a` and literal `2 a + 1` is its negation.
A state is a bit mask; bit `l` is set only if literal `l` is false. -/

def bt (A l : ℕ) : ℕ := Nat.land (Nat.shiftRight A l) 1

def un (A : ℕ) : List ℕ → ℕ → ℕ
  | [], 0 => Nat.lor A 3
  | [], k + 1 => Nat.lor A (Nat.shiftLeft 1 (Nat.xor k 1))
  | l :: ls, 0 =>
    match bt A l with
    | 0 => un A ls (l + 1)
    | _ + 1 => un A ls 0
  | l :: ls, k + 1 =>
    match bt A l with
    | 0 => A
    | _ + 1 => un A ls (k + 1)

/-- Positive literal for slot `p` equals slot `q`. -/
def eT (p q : ℕ) : ℕ := 72 + 96 * p + 2 * q
def eF (p q : ℕ) : ℕ := 73 + 96 * p + 2 * q
def vT (s w k : ℕ) : ℕ := 24 * s + 6 * w + 2 * k
def vF (s w k : ℕ) : ℕ := 24 * s + 6 * w + 2 * k + 1

/-- Offset plus two. -/
def off (i : ℕ) : ℕ := if i < 2 then i else i + 1

def sl (s w i : ℕ) : ℕ := 16 * s + 4 * w + i

def clT (v a b c : ℕ) : List ℕ :=
  match v with
  | 0 => [eF a b, eF b c, eT a c]
  | 1 => [eF a b, eT b c, eF a c]
  | _ => [eT a b, eF b c, eF a c]

def clX (s w k s' w' k' : ℕ) : List ℕ :=
  if s = s' ∨ w = w' then [72] else
  [vF s w k, vF s' w' k', eT (sl s w k) (sl s' w' k'), eT (sl s w k) (sl s' w' (k' + 1)),
    eT (sl s w (k + 1)) (sl s' w' k'), eT (sl s w (k + 1)) (sl s' w' (k' + 1))]

/-- Edges of different cycles are different. `y = 0, 1` is the edge on the left or right side. -/
def clE (s w y s' w' y' t : ℕ) : List ℕ :=
  if w = w' then [72] else
  if t = 0 then [eF (sl s w (1 + y)) (sl s' w' (1 + y')), eF (sl s w (3 * y)) (sl s' w' (3 * y'))]
  else [eF (sl s w (1 + y)) (sl s' w' (3 * y')), eF (sl s w (3 * y)) (sl s' w' (1 + y'))]

def clN (s w i s' w' i' : ℕ) : List ℕ :=
  if (s = s' ∧ w = w' ∧ i ≠ i') ∨ (w = w' ∧ i = i' ∧ s ≠ s') ∨
    (s = s' ∧ w ≠ w' ∧ (i = 1 ∨ i = 2) ∧ (i' = 1 ∨ i' = 2)) then [eF (sl s w i) (sl s' w' i')]
  else [72]

def clD (w s s' i j i' j' : ℕ) : List ℕ :=
  if off i + off j' = off i' + off j then [eF (sl s w i) (sl s' w j), eT (sl s w i') (sl s' w j')]
  else [eF (sl s w i) (sl s' w j), eF (sl s w i') (sl s' w j')]

def clD3 (w i j k l m n : ℕ) : List ℕ :=
  if off i + off k + off n = off j + off l + off m then [72]
  else [eF (sl 0 w i) (sl 1 w j), eF (sl 1 w k) (sl 2 w l), eF (sl 0 w m) (sl 2 w n)]

def clV (s s' w i j k t : ℕ) : List ℕ :=
  if t = 0 then
    if off i + 2 = off k + off j ∨ off i + 2 = off (k + 1) + off j then
      [eF (sl s w i) (sl s' w j), vF s w k] else [72]
  else
    if off j + 2 = off k + off i ∨ off j + 2 = off (k + 1) + off i then
      [eF (sl s w i) (sl s' w j), vF s' w k] else [72]

def clC (s w : ℕ) : List ℕ := [vF s w 0, vF s w 2, vT s w 1]

/-- The clause with number `c`; `H` is the list of extra clauses. -/
def cl (H : List (List ℕ)) (c : ℕ) : List ℕ :=
  if c < 331776 then clT (c / 110592) (c / 2304 % 48) (c / 48 % 48) (c % 48)
  else
    let c := c - 331776
    if c < 1296 then clX (c / 432) (c / 108 % 4) (c / 36 % 3) (c / 12 % 3) (c / 3 % 4) (c % 3)
    else
      let c := c - 1296
      if c < 64 then H.getD c [72]
      else
        let c := c - 64
        if c < 1152 then
          clE (c / 384) (c / 96 % 4) (c / 48 % 2) (c / 16 % 3) (c / 4 % 4) (c / 2 % 2) (c % 2)
        else
          let c := c - 1152
          if c < 2304 then clN (c / 768) (c / 192 % 4) (c / 48 % 4) (c / 16 % 3) (c / 4 % 4) (c % 4)
          else
            let c := c - 2304
            if c < 3456 then
              clV (c / 1152) (c / 384 % 3) (c / 96 % 4) (c / 24 % 4) (c / 6 % 4) (c / 2 % 3) (c % 2)
            else
              let c := c - 3456
              if c < 9216 then
                clD (c / 2304) (c / 768 % 3) (c / 256 % 3) (c / 64 % 4) (c / 16 % 4) (c / 4 % 4)
                  (c % 4)
              else
                let c := c - 9216
                if c < 16384 then
                  clD3 (c / 4096) (c / 1024 % 4) (c / 256 % 4) (c / 64 % 4) (c / 16 % 4)
                    (c / 4 % 4) (c % 4)
                else
                  let c := c - 16384
                  if c < 12 then clC (c / 4) (c % 4) else [72]

/-- Run the unit steps packed in `n`, 19 bits for each step, zero at the end. -/
def go (H : List (List ℕ)) : ℕ → ℕ → ℕ → ℕ
  | 0, _, A => A
  | f + 1, n, A =>
    match n % 524288 with
    | 0 => A
    | c + 1 => go H f (n / 524288) (un A (cl H c) 0)

inductive Tr
  | l (n : ℕ)
  | s (n x : ℕ) (a b : Tr)

/-- The mask of the even bits. -/
def ev : ℕ := (4 ^ 2340 - 1) / 3

/-- Is there an atom that is both true and false? -/
def cf (A : ℕ) : Bool := !(Nat.beq (Nat.land (Nat.land A (Nat.shiftRight A 1)) ev) 0)

def chk (H : List (List ℕ)) : Tr → ℕ → Bool
  | .l n, A => cf (go H 500 n A)
  | .s n x a b, A =>
    let A := go H 500 n A
    chk H a (Nat.lor A (Nat.shiftLeft 1 (Nat.xor x 1))) && chk H b (Nat.lor A (Nat.shiftLeft 1 x))

/-! ### Soundness of the checker -/

theorem pai {V : Type} (p : Equiv.Perm V) (x : V) : p (p⁻¹ x) = x := Equiv.apply_symm_apply p x

theorem pia {V : Type} (p : Equiv.Perm V) (x : V) : p⁻¹ (p x) = x := Equiv.symm_apply_apply p x

section Sound
variable {V : Type} (S : ℕ → V) (P : ℕ → Equiv.Perm V) (α : Finset V)

/-- The vertex of a slot. -/
def slv (p : ℕ) : V := (P (p / 4 % 4) ^ ((off (p % 4) : ℤ) - 2)) (S (p / 16))

/-- The `k`-th window at `S s` in cycle `w` meets `α` only in `S s`. -/
def vd (s w k : ℕ) : Prop := slv S P (sl s w k) ∉ α ∧ slv S P (sl s w (k + 1)) ∉ α

def atm (a : ℕ) : Prop :=
  if a < 36 then vd S P α (a / 12) (a / 3 % 4) (a % 3)
  else slv S P ((a - 36) / 48) = slv S P ((a - 36) % 48)

def lit (l : ℕ) : Prop := if l % 2 = 0 then atm S P α (l / 2) else ¬ atm S P α (l / 2)

structure Mdl : Prop where
  mem : ∀ s, s < 3 → S s ∈ α
  inj : ∀ s s', s < 3 → s' < 3 → s ≠ s' → S s ≠ S s'
  ord : ∀ w, w < 4 → ∀ d : ℤ, d ≠ 0 → |d| ≤ 12 → ∀ x, (P w ^ d) x ≠ x
  dis : ∀ w w', w < 4 → w' < 4 → w ≠ w' → ∀ x, P w x ≠ P w' x ∧ P w x ≠ (P w')⁻¹ x
  crs : ∀ s s' w w' k k', s < 3 → s' < 3 → w < 4 → w' < 4 → k < 3 → k' < 3 → s ≠ s' → w ≠ w' →
    vd S P α s w k → vd S P α s' w' k' →
    slv S P (sl s w k) = slv S P (sl s' w' k') ∨ slv S P (sl s w k) = slv S P (sl s' w' (k' + 1)) ∨
    slv S P (sl s w (k + 1)) = slv S P (sl s' w' k') ∨
    slv S P (sl s w (k + 1)) = slv S P (sl s' w' (k' + 1))

variable {S P α}

theorem slv_sl {s w i : ℕ} (hw : w < 4) (hi : i < 4) :
    slv S P (sl s w i) = (P w ^ ((off i : ℤ) - 2)) (S s) := by
  unfold slv sl
  have h1 : (16 * s + 4 * w + i) / 4 % 4 = w := by omega
  have h2 : (16 * s + 4 * w + i) % 4 = i := by omega
  have h3 : (16 * s + 4 * w + i) / 16 = s := by omega
  rw [h1, h2, h3]

theorem lit_eT {p q : ℕ} (hq : q < 48) : lit S P α (eT p q) ↔ slv S P p = slv S P q := by
  unfold lit eT atm
  have h1 : (72 + 96 * p + 2 * q) % 2 = 0 := by omega
  have h2 : ¬ (72 + 96 * p + 2 * q) / 2 < 36 := by omega
  have h3 : ((72 + 96 * p + 2 * q) / 2 - 36) / 48 = p := by omega
  have h4 : ((72 + 96 * p + 2 * q) / 2 - 36) % 48 = q := by omega
  simp only [h1, h2, h3, h4, ite_true, ite_false]

theorem lit_eF {p q : ℕ} (hq : q < 48) : lit S P α (eF p q) ↔ slv S P p ≠ slv S P q := by
  unfold lit eF atm
  have h1 : ¬ (73 + 96 * p + 2 * q) % 2 = 0 := by omega
  have h2 : ¬ (73 + 96 * p + 2 * q) / 2 < 36 := by omega
  have h3 : ((73 + 96 * p + 2 * q) / 2 - 36) / 48 = p := by omega
  have h4 : ((73 + 96 * p + 2 * q) / 2 - 36) % 48 = q := by omega
  simp only [h1, h2, h3, h4, ite_false, ne_eq]

theorem lit_vT {s w k : ℕ} (hs : s < 3) (hw : w < 4) (hk : k < 3) :
    lit S P α (vT s w k) ↔ vd S P α s w k := by
  unfold lit vT atm
  have h1 : (24 * s + 6 * w + 2 * k) % 2 = 0 := by omega
  have h2 : (24 * s + 6 * w + 2 * k) / 2 < 36 := by omega
  have h3 : (24 * s + 6 * w + 2 * k) / 2 / 12 = s := by omega
  have h4 : (24 * s + 6 * w + 2 * k) / 2 / 3 % 4 = w := by omega
  have h5 : (24 * s + 6 * w + 2 * k) / 2 % 3 = k := by omega
  simp only [h1, h2, h3, h4, h5, ite_true]

theorem lit_vF {s w k : ℕ} (hs : s < 3) (hw : w < 4) (hk : k < 3) :
    lit S P α (vF s w k) ↔ ¬ vd S P α s w k := by
  unfold lit vF atm
  have h1 : ¬ (24 * s + 6 * w + 2 * k + 1) % 2 = 0 := by omega
  have h2 : (24 * s + 6 * w + 2 * k + 1) / 2 < 36 := by omega
  have h3 : (24 * s + 6 * w + 2 * k + 1) / 2 / 12 = s := by omega
  have h4 : (24 * s + 6 * w + 2 * k + 1) / 2 / 3 % 4 = w := by omega
  have h5 : (24 * s + 6 * w + 2 * k + 1) / 2 % 3 = k := by omega
  simp only [h1, h2, h3, h4, h5, ite_true, ite_false]

variable (S P α) in
/-- Some literal of the clause is true. -/
def Tru (C : List ℕ) : Prop := ∃ l ∈ C, lit S P α l

theorem tru_72 : Tru S P α [72] :=
  ⟨72, by simp, (lit_eT (p := 0) (q := 0) (by norm_num)).2 rfl⟩

theorem tru_cons {l : ℕ} {C : List ℕ} : Tru S P α (l :: C) ↔ lit S P α l ∨ Tru S P α C := by
  simp [Tru]

theorem tru_nil : ¬ Tru S P α [] := by simp [Tru]

theorem sl_lt {s w i : ℕ} (hs : s < 3) (hw : w < 4) (hi : i < 4) : sl s w i < 48 := by
  unfold sl; omega

theorem tru_clT {v a b c : ℕ} (hb : b < 48) (hc : c < 48) : Tru S P α (clT v a b c) := by
  unfold clT
  split <;> simp only [tru_cons, tru_nil, lit_eT, lit_eF, hb, hc, or_false]
  · by_cases h1 : slv S P a = slv S P b
    · by_cases h2 : slv S P b = slv S P c
      · exact Or.inr (Or.inr (h1.trans h2))
      · exact Or.inr (Or.inl h2)
    · exact Or.inl h1
  · by_cases h1 : slv S P a = slv S P b
    · by_cases h2 : slv S P a = slv S P c
      · exact Or.inr (Or.inl (h1.symm.trans h2))
      · exact Or.inr (Or.inr h2)
    · exact Or.inl h1
  · by_cases h1 : slv S P a = slv S P c
    · by_cases h2 : slv S P b = slv S P c
      · exact Or.inl (h1.trans h2.symm)
      · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h1)

variable (M : Mdl S P α)
include M

theorem tru_clX {s w k s' w' k' : ℕ} (hs : s < 3) (hw : w < 4) (hk : k < 3) (hs' : s' < 3)
    (hw' : w' < 4) (hk' : k' < 3) : Tru S P α (clX s w k s' w' k') := by
  unfold clX
  split_ifs with h
  · exact tru_72
  · have h1 : k' < 4 := by omega
    have h2 : k' + 1 < 4 := by omega
    simp only [tru_cons, tru_nil, lit_vF, lit_eT, sl_lt, hs, hw, hk, hs', hw', hk', h1, h2,
      or_false]
    have := M.crs s s' w w' k k' hs hs' hw hw' hk hk' (fun e => h (Or.inl e))
      (fun e => h (Or.inr e))
    tauto

theorem dis' {w w' : ℕ} (hw : w < 4) (hw' : w' < 4) (h : w ≠ w') (x : V) :
    P w x ≠ P w' x ∧ P w x ≠ (P w')⁻¹ x ∧ (P w)⁻¹ x ≠ P w' x ∧ (P w)⁻¹ x ≠ (P w')⁻¹ x := by
  refine ⟨(M.dis w w' hw hw' h x).1, (M.dis w w' hw hw' h x).2,
    fun e => (M.dis w' w hw' hw h.symm x).2 e.symm, fun e => ?_⟩
  refine (M.dis w w' hw hw' h ((P w)⁻¹ x)).1 ?_
  rw [pai, e, pai]

theorem tru_clE {s w y s' w' y' t : ℕ} (hs' : s' < 3) (hw : w < 4)
    (hw' : w' < 4) (hy : y < 2) (hy' : y' < 2) : Tru S P α (clE s w y s' w' y' t) := by
  unfold clE
  have a2 (w : ℕ) (z : V) : (P w ^ (2 : ℤ)) z = P w (P w z) := by
    rw [zpow_two, Equiv.Perm.mul_apply]
  have am2 (w : ℕ) (z : V) : (P w ^ (-2 : ℤ)) z = (P w)⁻¹ ((P w)⁻¹ z) := by
    rw [zpow_neg, zpow_two, mul_inv_rev, Equiv.Perm.mul_apply]
  have am1 (w : ℕ) (z : V) : (P w ^ (-1 : ℤ)) z = (P w)⁻¹ z := by rw [zpow_neg_one]
  have a1 (w : ℕ) (z : V) : (P w ^ (1 : ℤ)) z = P w z := by rw [zpow_one]
  have b0 : ((off (1 + 0) : ℕ) : ℤ) - 2 = -1 := rfl
  have b1 : ((off (1 + 1) : ℕ) : ℤ) - 2 = 1 := rfl
  have b2 : ((off (3 * 0) : ℕ) : ℤ) - 2 = -2 := rfl
  have b3 : ((off (3 * 1) : ℕ) : ℤ) - 2 = 2 := rfl
  split_ifs with h h1
  · exact tru_72
  · have h3 : 1 + y < 4 := by omega
    have h4 : 1 + y' < 4 := by omega
    have h5 : 3 * y < 4 := by omega
    have h6 : 3 * y' < 4 := by omega
    simp only [tru_cons, tru_nil, lit_eF, sl_lt, hw, hs', hw', h3, h4, h5, h6, or_false, slv_sl]
    by_contra hc
    simp only [not_or, not_not, ne_eq] at hc
    obtain ⟨e1, e2⟩ := hc
    have hD := dis' M hw hw' h
    interval_cases y <;> interval_cases y' <;>
      simp only [b0, b1, b2, b3, a2, am2, am1, a1] at e1 e2 <;> rw [e1] at e2
    · exact (hD _).2.2.2 e2
    · exact (hD _).2.2.1 e2
    · exact (hD _).2.1 e2
    · exact (hD _).1 e2
  · have h3 : 1 + y < 4 := by omega
    have h4 : 1 + y' < 4 := by omega
    have h5 : 3 * y < 4 := by omega
    have h6 : 3 * y' < 4 := by omega
    simp only [tru_cons, tru_nil, lit_eF, sl_lt, hw, hs', hw', h3, h4, h5, h6, or_false, slv_sl]
    by_contra hc
    simp only [not_or, not_not, ne_eq] at hc
    obtain ⟨e1, e2⟩ := hc
    have hD := dis' M hw hw' h
    interval_cases y <;> interval_cases y' <;>
      simp only [b0, b1, b2, b3, a2, am2, am1, a1] at e1 e2 <;> rw [e1] at e2
    · refine (hD ((P w')⁻¹ ((P w')⁻¹ (S s')))).2.2.1 (e2.trans ?_)
      rw [pai]
    · refine (hD (P w' (P w' (S s')))).2.2.2 (e2.trans ?_)
      rw [pia]
    · refine (hD ((P w')⁻¹ ((P w')⁻¹ (S s')))).1 (e2.trans ?_)
      rw [pai]
    · refine (hD (P w' (P w' (S s')))).2.1 (e2.trans ?_)
      rw [pia]

theorem pw_ne {w : ℕ} (hw : w < 4) {a b : ℤ} (h : a ≠ b) (h' : |a - b| ≤ 12) (x : V) :
    (P w ^ a) x ≠ (P w ^ b) x := by
  intro e
  refine M.ord w hw (a - b) (sub_ne_zero.2 h) h' ((P w ^ b) x) ?_
  rw [← Equiv.Perm.mul_apply, ← zpow_add, sub_add_cancel, e]

omit M in
theorem off_inj {i j : ℕ} (h : off i = off j) : i = j := by
  unfold off at h; split_ifs at h <;> omega

omit M in
theorem off_le {i : ℕ} (h : i < 4) : off i ≤ 4 := by unfold off; split_ifs <;> omega

theorem tru_clN {s w i s' w' i' : ℕ} (hs : s < 3) (hw : w < 4) (hi : i < 4) (hs' : s' < 3)
    (hw' : w' < 4) (hi' : i' < 4) : Tru S P α (clN s w i s' w' i') := by
  unfold clN
  split_ifs with h
  · simp only [tru_cons, tru_nil, lit_eF, sl_lt, hw, hs', hw', hi, hi', or_false, slv_sl]
    rcases h with ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, h, h1, h2⟩
    · have h1 := off_le hi
      have h2 := off_le hi'
      have h3 : off i ≠ off i' := fun e => h (off_inj e)
      exact pw_ne M hw (by omega) (by rw [abs_le]; omega) _
    · exact fun e => M.inj s s' hs hs' h ((P w ^ _).injective e)
    · have hD := dis' M hw hw' h (S s)
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> norm_num [off]
      · exact hD.2.2.2
      · exact hD.2.2.1
      · exact hD.2.1
      · exact hD.1
  · exact tru_72

omit M in
theorem shift {w : ℕ} {a b : ℤ} {x y : V} (e : (P w ^ a) x = (P w ^ b) y) :
    y = (P w ^ (a - b)) x := by
  rw [sub_eq_neg_add, zpow_add, Equiv.Perm.mul_apply, e, zpow_neg, pia]

theorem tru_clD {w s s' i j i' j' : ℕ} (hw : w < 4) (hs' : s' < 3) (hi : i < 4)
    (hj : j < 4) (hi' : i' < 4) (hj' : j' < 4) : Tru S P α (clD w s s' i j i' j') := by
  unfold clD
  have o1 := off_le hi
  have o2 := off_le hj
  have o3 := off_le hi'
  have o4 := off_le hj'
  split_ifs with h
  · simp only [tru_cons, tru_nil, lit_eF, lit_eT, sl_lt, hw, hs', hi, hi', hj, hj', or_false,
      slv_sl]
    by_contra hc
    simp only [not_or, not_not, ne_eq] at hc
    refine hc.2 ?_
    rw [shift hc.1, ← Equiv.Perm.mul_apply, ← zpow_add]
    congr 2
    omega
  · simp only [tru_cons, tru_nil, lit_eF, sl_lt, hw, hs', hi, hi', hj, hj', or_false, slv_sl]
    by_contra hc
    simp only [not_or, not_not, ne_eq] at hc
    exact pw_ne M hw (by omega) (by rw [abs_le]; omega) _ ((shift hc.1).symm.trans (shift hc.2))

theorem tru_clD3 {w i j k l m n : ℕ} (hw : w < 4) (hi : i < 4) (hj : j < 4) (hk : k < 4)
    (hl : l < 4) (hm : m < 4) (hn : n < 4) : Tru S P α (clD3 w i j k l m n) := by
  unfold clD3
  have o1 := off_le hi
  have o2 := off_le hj
  have o3 := off_le hk
  have o4 := off_le hl
  have o5 := off_le hm
  have o6 := off_le hn
  split_ifs with h
  · exact tru_72
  · have t1 : 1 < 3 := by norm_num
    have t2 : 2 < 3 := by norm_num
    simp only [tru_cons, tru_nil, lit_eF, sl_lt, hw, t1, t2, hi, hj, hk, hl, hm, hn, or_false,
      slv_sl]
    by_contra hc
    simp only [not_or, not_not, ne_eq] at hc
    have e := shift hc.2.1
    rw [shift hc.1, ← Equiv.Perm.mul_apply, ← zpow_add] at e
    exact pw_ne M hw (by omega) (by rw [abs_le]; omega) _ (e.symm.trans (shift hc.2.2))

theorem tru_clV {s s' w i j k t : ℕ} (hs : s < 3) (hs' : s' < 3) (hw : w < 4) (hi : i < 4)
    (hj : j < 4) (hk : k < 3) : Tru S P α (clV s s' w i j k t) := by
  unfold clV
  have k1 : k < 4 := by omega
  have k2 : k + 1 < 4 := by omega
  split_ifs with h h1 h1
  · simp only [tru_cons, tru_nil, lit_eF, lit_vF, sl_lt, hw, hs, hs', hi, hj, hk, or_false,
      slv_sl, vd, k1, k2]
    by_contra hc
    simp only [not_or, not_not, ne_eq] at hc
    obtain ⟨e, e1, e2⟩ := hc
    have m := M.mem s' hs'
    rw [shift e] at m
    rcases h1 with h1 | h1
    · exact e1 (by convert m using 3; omega)
    · exact e2 (by convert m using 3; omega)
  · exact tru_72
  · simp only [tru_cons, tru_nil, lit_eF, lit_vF, sl_lt, hw, hs', hi, hj, hk, or_false,
      slv_sl, vd, k1, k2]
    by_contra hc
    simp only [not_or, not_not, ne_eq] at hc
    obtain ⟨e, e1, e2⟩ := hc
    have m := M.mem s hs
    rw [shift e.symm] at m
    rcases h1 with h1 | h1
    · exact e1 (by convert m using 3; omega)
    · exact e2 (by convert m using 3; omega)
  · exact tru_72

omit M in
theorem tru_clC {s w : ℕ} (hs : s < 3) (hw : w < 4) : Tru S P α (clC s w) := by
  unfold clC
  have t0 : 0 < 3 := by norm_num
  have t1 : 1 < 3 := by norm_num
  have t2 : 2 < 3 := by norm_num
  simp only [tru_cons, tru_nil, lit_vF, lit_vT, hw, hs, t0, t1, t2, or_false]
  unfold vd
  norm_num
  tauto

theorem tru_cl {H : List (List ℕ)} (hH : ∀ C ∈ H, Tru S P α C) (c : ℕ) :
    Tru S P α (cl H c) := by
  unfold cl
  dsimp only
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9
  · exact tru_clT (by omega) (by omega)
  · apply tru_clX M <;> omega
  · rw [List.getD_eq_getElem?_getD]
    rcases h : H[c - 331776 - 1296]? with _ | C
    · exact tru_72
    · exact hH C (List.mem_of_getElem? h)
  · apply tru_clE M <;> omega
  · apply tru_clN M <;> omega
  · apply tru_clV M <;> omega
  · apply tru_clD M <;> omega
  · apply tru_clD3 M <;> omega
  · apply tru_clC <;> omega
  · exact tru_72

omit M

theorem bt_ne {A l : ℕ} : bt A l ≠ 0 ↔ A.testBit l = true := by
  unfold bt Nat.testBit
  change A >>> l &&& 1 ≠ 0 ↔ _
  rw [Nat.and_comm]
  simp

variable (S P α) in
/-- The invariant of a state. -/
def Inv (A : ℕ) : Prop := ∀ l, A.testBit l = true → ¬ lit S P α l

theorem xor1 (k : ℕ) : Nat.xor k 1 / 2 = k / 2 ∧ Nat.xor k 1 % 2 = 1 - k % 2 := by
  change (k ^^^ 1) / 2 = k / 2 ∧ (k ^^^ 1) % 2 = 1 - k % 2
  constructor
  · rw [Nat.xor_div_two]; simp
  · have := Nat.xor_mod_two_eq (m := k) (n := 1)
    omega

theorem lit_xor (k : ℕ) : lit S P α (Nat.xor k 1) ↔ ¬ lit S P α k := by
  obtain ⟨h1, h2⟩ := xor1 k
  unfold lit
  rw [h1, h2]
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]

theorem inv_or {A x : ℕ} (hA : Inv S P α A) (hx : ¬ lit S P α x) :
    Inv S P α (Nat.lor A (Nat.shiftLeft 1 x)) := by
  intro l hl
  change (A ||| 1 <<< x).testBit l = true at hl
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft, Nat.testBit_two_pow] at hl
  rcases hl with hl | hl
  · exact hA l hl
  · rw [decide_eq_true_eq] at hl; exact hl ▸ hx

theorem inv_un {A : ℕ} (hA : Inv S P α A) (C : List ℕ) :
    (Tru S P α C → Inv S P α (un A C 0)) ∧
    ∀ k, lit S P α k ∨ Tru S P α C → Inv S P α (un A C (k + 1)) := by
  induction C with
  | nil =>
    refine ⟨fun h => (tru_nil h).elim, fun k h => ?_⟩
    have h1 : lit S P α k := h.resolve_right tru_nil
    unfold un
    exact inv_or hA (by rw [lit_xor]; exact not_not.2 h1)
  | cons l C ih =>
    have key : bt A l ≠ 0 → ¬ lit S P α l := fun h => hA l (bt_ne.1 h)
    refine ⟨fun h => ?_, fun k h => ?_⟩
    · unfold un
      rw [tru_cons] at h
      split
      · exact ih.2 l h
      · next h1 => exact ih.1 (h.resolve_left (key (by rw [h1]; exact Nat.succ_ne_zero _)))
    · unfold un
      rw [tru_cons] at h
      split
      · exact hA
      · next h1 =>
        have := key (by rw [h1]; exact Nat.succ_ne_zero _)
        exact ih.2 k (by tauto)

include M in
theorem inv_go {H : List (List ℕ)} (hH : ∀ C ∈ H, Tru S P α C) (f : ℕ) :
    ∀ n A, Inv S P α A → Inv S P α (go H f n A) := by
  induction f with
  | zero => intro n A hA; exact hA
  | succ f ih =>
    intro n A hA
    unfold go
    split
    · exact hA
    · exact ih _ _ ((inv_un hA _).1 (tru_cl M hH _))

theorem ev_odd (n i : ℕ) : ((4 ^ n - 1) / 3).testBit (2 * i + 1) = false := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    have h3 : 4 ^ n % 3 = 1 := by rw [Nat.pow_mod]; norm_num
    have h : (4 ^ (n + 1) - 1) / 3 = 4 * ((4 ^ n - 1) / 3) + 1 := by rw [pow_succ]; omega
    rw [h]
    rcases i with _ | i
    · rw [Nat.testBit_succ, Nat.testBit_zero]
      have : (4 * ((4 ^ n - 1) / 3) + 1) / 2 % 2 = 0 := by omega
      simp [this]
    · have e : 2 * (i + 1) + 1 = (2 * i + 1) + 1 + 1 := by ring
      rw [e, Nat.testBit_succ, Nat.testBit_succ]
      have : (4 * ((4 ^ n - 1) / 3) + 1) / 2 / 2 = (4 ^ n - 1) / 3 := by omega
      rw [this, ih]

theorem cf_sound {A : ℕ} (hA : Inv S P α A) (h : cf A = true) : False := by
  unfold cf at h
  rw [Bool.not_eq_true'] at h
  replace h := Nat.ne_of_beq_eq_false h
  change (A &&& (A >>> 1)) &&& ev ≠ 0 at h
  obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero h
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true,
    Bool.and_eq_true] at hi
  obtain ⟨⟨h1, h2⟩, h3⟩ := hi
  rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
  · have a1 := hA _ h1
    have a2 := hA _ h2
    unfold lit at a1 a2
    have b1 : 2 * j % 2 = 0 := by omega
    have b2 : ¬ (1 + 2 * j) % 2 = 0 := by omega
    have b3 : 2 * j / 2 = j := by omega
    have b4 : (1 + 2 * j) / 2 = j := by omega
    simp only [b1, b2, b3, b4, ite_true, ite_false, not_not] at a1 a2
    exact a1 a2
  · unfold ev at h3
    rw [ev_odd] at h3
    exact Bool.false_ne_true h3

include M in
theorem chk_sound {H : List (List ℕ)} (hH : ∀ C ∈ H, Tru S P α C) (T : Tr) :
    ∀ A, Inv S P α A → chk H T A = true → False := by
  induction T with
  | l n =>
    intro A hA h
    exact cf_sound (inv_go M hH _ _ _ hA) h
  | s n x a b iha ihb =>
    intro A hA h
    unfold chk at h
    dsimp only at h
    rw [Bool.and_eq_true] at h
    have h1 := inv_go M hH 500 n A hA
    by_cases hx : lit S P α x
    · exact iha _ (inv_or h1 (by rw [lit_xor]; exact not_not.2 hx)) h.1
    · exact ihb _ (inv_or h1 hx) h.2

include M in
theorem chk_false {H : List (List ℕ)} (hH : ∀ C ∈ H, Tru S P α C) (T : Tr)
    (h : chk H T 0 = true) : False :=
  chk_sound M hH T 0 (fun l hl => by simp at hl) h

end Sound

/-! ### From count matrices to certificates -/

open Classical in
/-- The number of windows at `S s` in cycle `w` that meet `α` only in `S s`. -/
noncomputable def ct {V : Type} (S : ℕ → V) (P : ℕ → Equiv.Perm V) (α : Finset V) (s w : ℕ) : ℕ :=
  ∑ k ∈ Finset.range 3, if vd S P α s w k then 1 else 0

def hC (s w : ℕ) : ℕ → List (List ℕ)
  | 0 => []
  | 1 => [[vT s w 0, vT s w 1, vT s w 2]]
  | 2 => [[vT s w 1], [vT s w 0, vT s w 2]]
  | _ => [[vT s w 0], [vT s w 1], [vT s w 2]]

/-- The clauses for the count matrix `L`; `r` gives a row that fixes the direction of each cycle. -/
def mkH (L r : List ℕ) (so : Bool) : List (List ℕ) :=
  (List.range 12).flatMap (fun i => hC (i / 4) (i % 4) (L.getD i 0)) ++
  (List.range 4).flatMap (fun w =>
    if r.getD w 3 < 3 then [[vF (r.getD w 3) w 2, vT (r.getD w 3) w 0]] else []) ++
  (if so then [[vF 0 2 1, vT 0 1 1], [vF 0 3 1, vT 0 2 1]] else [])

section Pat
variable {V : Type} {S : ℕ → V} {P : ℕ → Equiv.Perm V} {α : Finset V}

theorem vd_closed {s w : ℕ} (h0 : vd S P α s w 0) (h2 : vd S P α s w 2) : vd S P α s w 1 :=
  ⟨h0.2, h2.1⟩

theorem ct_eq (s w : ℕ) [Decidable (vd S P α s w 0)] [Decidable (vd S P α s w 1)]
    [Decidable (vd S P α s w 2)] :
    ct S P α s w = (if vd S P α s w 0 then 1 else 0) + (if vd S P α s w 1 then 1 else 0) +
      (if vd S P α s w 2 then 1 else 0) := by
  unfold ct
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  congr!

theorem ct_le (s w : ℕ) : ct S P α s w ≤ 3 := by
  classical
  rw [ct_eq]; split_ifs <;> omega

theorem tru_hC {s w t : ℕ} (hs : s < 3) (hw : w < 4) (h : t ≤ ct S P α s w) :
    ∀ C ∈ hC s w t, Tru S P α C := by
  classical
  have t0 : 0 < 3 := by norm_num
  have t1 : 1 < 3 := by norm_num
  have t2 : 2 < 3 := by norm_num
  have hc := vd_closed (S := S) (P := P) (α := α) (s := s) (w := w)
  rw [ct_eq] at h
  unfold hC
  intro C hC
  split at hC
  · simp at hC
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    subst hC
    simp only [tru_cons, tru_nil, lit_vT, hs, hw, t0, t1, t2, or_false]
    by_contra hn
    simp only [not_or] at hn
    simp only [hn, ite_false] at h
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl <;>
      simp only [tru_cons, tru_nil, lit_vT, hs, hw, t0, t1, t2, or_false]
    · by_contra hn
      have : ¬ (vd S P α s w 0 ∧ vd S P α s w 2) := fun e => hn (hc e.1 e.2)
      simp only [hn, ite_false] at h
      split_ifs at h <;> first | omega | tauto
    · by_contra hn
      simp only [not_or] at hn
      simp only [hn, ite_false] at h
      split_ifs at h <;> omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    have h3 : 3 ≤ t := by
      rcases t with _ | _ | _ | t <;> simp_all
    rcases hC with rfl | rfl | rfl <;>
      simp only [tru_cons, tru_nil, lit_vT, hs, hw, t0, t1, t2, or_false] <;>
      · by_contra hn
        simp only [hn, ite_false] at h
        split_ifs at h <;> omega

theorem tru_mkH {L r : List ℕ} {so : Bool}
    (h1 : ∀ s w, s < 3 → w < 4 → L.getD (4 * s + w) 0 ≤ ct S P α s w)
    (h2 : ∀ w, w < 4 → r.getD w 3 < 3 → vd S P α (r.getD w 3) w 2 → vd S P α (r.getD w 3) w 0)
    (h3 : so = true → (vd S P α 0 2 1 → vd S P α 0 1 1) ∧ (vd S P α 0 3 1 → vd S P α 0 2 1)) :
    ∀ C ∈ mkH L r so, Tru S P α C := by
  intro C hC
  unfold mkH at hC
  rw [List.mem_append, List.mem_append, List.mem_flatMap, List.mem_flatMap] at hC
  have t0 : 0 < 3 := by norm_num
  have t1 : 1 < 3 := by norm_num
  have t2 : 2 < 3 := by norm_num
  have f1 : 1 < 4 := by norm_num
  have f2 : 2 < 4 := by norm_num
  have f3 : 3 < 4 := by norm_num
  rcases hC with (⟨i, hi, hC⟩ | ⟨w, hw, hC⟩) | hC
  · rw [List.mem_range] at hi
    refine tru_hC (t := L.getD i 0) (by omega) (by omega) ?_ C hC
    have := h1 (i / 4) (i % 4) (by omega) (by omega)
    rwa [Nat.div_add_mod] at this
  · rw [List.mem_range] at hw
    split_ifs at hC with hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      subst hC
      simp only [tru_cons, tru_nil, lit_vT, lit_vF, hr, hw, t0, t2, or_false]
      have := h2 w hw hr
      tauto
    · simp at hC
  · split_ifs at hC with hs
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      have := h3 hs
      rcases hC with rfl | rfl <;>
        simp only [tru_cons, tru_nil, lit_vT, lit_vF, t0, t1, f1, f2, f3, or_false] <;> tauto
    · simp at hC

/-- Reverse the cycles `w` with `f w`. -/
def flp (P : ℕ → Equiv.Perm V) (f : ℕ → Bool) (w : ℕ) : Equiv.Perm V :=
  if f w then (P w)⁻¹ else P w

theorem slv_flp {f : ℕ → Bool} {s w i : ℕ} (hw : w < 4) (hi : i < 4) :
    slv S (flp P f) (sl s w i) = slv S P (sl s w (if f w then 3 - i else i)) := by
  rw [slv_sl hw hi, slv_sl hw (by split_ifs <;> omega)]
  unfold flp
  split_ifs
  · rw [inv_zpow', neg_sub]
    congr 2
    interval_cases i <;> rfl
  · rfl

theorem vd_flp {f : ℕ → Bool} {s w k : ℕ} (hw : w < 4) (hk : k < 3) :
    vd S (flp P f) α s w k ↔ vd S P α s w (if f w then 2 - k else k) := by
  unfold vd
  rw [slv_flp hw (by omega), slv_flp hw (by omega)]
  split_ifs
  · have h1 : 3 - (k + 1) = 2 - k := by omega
    have h2 : 3 - k = 2 - k + 1 := by omega
    rw [h1, h2, and_comm]
  · rfl

theorem ct_flp {f : ℕ → Bool} {s w : ℕ} (hw : w < 4) :
    ct S (flp P f) α s w = ct S P α s w := by
  classical
  rw [ct_eq, ct_eq]
  simp only [vd_flp hw (show 0 < 3 by norm_num), vd_flp hw (show 1 < 3 by norm_num),
    vd_flp hw (show 2 < 3 by norm_num)]
  rcases f w <;> simp only [Bool.false_eq_true, ite_true, ite_false, Nat.sub_zero, Nat.sub_self,
    Nat.reduceSub]
  ring

theorem mdl_flp (M : Mdl S P α) (f : ℕ → Bool) : Mdl S (flp P f) α where
  mem := M.mem
  inj := M.inj
  ord := by
    intro w hw d hd hd' x
    unfold flp
    split_ifs
    · rw [inv_zpow']
      exact M.ord w hw (-d) (neg_ne_zero.2 hd) (by rwa [abs_neg]) x
    · exact M.ord w hw d hd hd' x
  dis := by
    intro w w' hw hw' h x
    have := dis' M hw hw' h x
    unfold flp
    split_ifs <;> first | exact ⟨this.1, this.2.1⟩ | exact ⟨this.2.2.1, this.2.2.2⟩ | (simp only [inv_inv]; tauto)
  crs := by
    intro s s' w w' k k' hs hs' hw hw' hk hk' h h' h1 h2
    rw [vd_flp hw hk] at h1
    rw [vd_flp hw' hk'] at h2
    have := M.crs s s' w w' _ _ hs hs' hw hw' (by split_ifs <;> omega) (by split_ifs <;> omega)
      h h' h1 h2
    rw [slv_flp hw (by omega), slv_flp hw' (by omega), slv_flp hw' (by omega),
      slv_flp hw (by omega)]
    have a1 : ∀ j, j < 3 → 3 - (j + 1) = 2 - j := by omega
    have a2 : ∀ j, j < 3 → 2 - j + 1 = 3 - j := by omega
    have b1 := a1 k hk
    have b2 := a1 k' hk'
    have b3 := a2 k hk
    have b4 := a2 k' hk'
    split_ifs at this ⊢ <;> first
      | exact this
      | (simp only [b1, b2, b3, b4] at this ⊢; tauto)

/-- Permute the rows and the columns. -/
theorem mdl_perm (M : Mdl S P α) {ρ κ : ℕ → ℕ} (h1 : ∀ s, s < 3 → ρ s < 3)
    (h2 : ∀ w, w < 4 → κ w < 4) (h3 : ∀ s s', s < 3 → s' < 3 → s ≠ s' → ρ s ≠ ρ s')
    (h4 : ∀ w w', w < 4 → w' < 4 → w ≠ w' → κ w ≠ κ w') :
    Mdl (fun s => S (ρ s)) (fun w => P (κ w)) α where
  mem := fun s hs => M.mem _ (h1 s hs)
  inj := fun s s' hs hs' h => M.inj _ _ (h1 s hs) (h1 s' hs') (h3 s s' hs hs' h)
  ord := fun w hw => M.ord _ (h2 w hw)
  dis := fun w w' hw hw' h => M.dis _ _ (h2 w hw) (h2 w' hw') (h4 w w' hw hw' h)
  crs := by
    intro s s' w w' k k' hs hs' hw hw' hk hk' h h' a b
    have e : ∀ s w i, w < 4 → i < 4 → slv (fun s => S (ρ s)) (fun w => P (κ w)) (sl s w i) =
        slv S P (sl (ρ s) (κ w) i) := by
      intro s w i hw hi
      rw [slv_sl hw hi, slv_sl (h2 w hw) hi]
    unfold vd at a b
    rw [e s w k hw (by omega), e s w (k + 1) hw (by omega)] at a
    rw [e s' w' k' hw' (by omega), e s' w' (k' + 1) hw' (by omega)] at b
    rw [e s w k hw (by omega), e s w (k + 1) hw (by omega), e s' w' k' hw' (by omega),
      e s' w' (k' + 1) hw' (by omega)]
    exact M.crs _ _ _ _ k k' (h1 s hs) (h1 s' hs') (h2 w hw) (h2 w' hw') hk hk'
      (h3 s s' hs hs' h) (h4 w w' hw hw' h') a b

theorem vd_perm {ρ κ : ℕ → ℕ} {s w k : ℕ} (hw : w < 4) (hw' : κ w < 4) (hk : k < 3) :
    vd (fun s => S (ρ s)) (fun w => P (κ w)) α s w k ↔ vd S P α (ρ s) (κ w) k := by
  unfold vd
  rw [slv_sl hw (by omega), slv_sl hw (by omega), slv_sl hw' (by omega), slv_sl hw' (by omega)]

theorem ct_perm {ρ κ : ℕ → ℕ} {s w : ℕ} (hw : w < 4) (hw' : κ w < 4) :
    ct (fun s => S (ρ s)) (fun w => P (κ w)) α s w = ct S P α (ρ s) (κ w) := by
  classical
  rw [ct_eq, ct_eq]
  simp only [vd_perm hw hw' (show 0 < 3 by norm_num), vd_perm hw hw' (show 1 < 3 by norm_num),
    vd_perm hw hw' (show 2 < 3 by norm_num)]

/-- A count matrix with a certificate is impossible. -/
theorem no_pat (M : Mdl S P α) {L r : List ℕ} {H : List (List ℕ)} {T : Tr}
    (h : chk H T 0 = true) (hH : mkH L r false = H)
    (h1 : ∀ s w, s < 3 → w < 4 → L.getD (4 * s + w) 0 ≤ ct S P α s w) : False := by
  classical
  let f : ℕ → Bool := fun w => decide (vd S P α (r.getD w 3) w 2 ∧ ¬ vd S P α (r.getD w 3) w 0)
  refine chk_false (mdl_flp M f) (H := H) ?_ T h
  rw [← hH]
  refine tru_mkH (fun s w hs hw => ?_) (fun w hw hr h2 => ?_) (fun e => by simp at e)
  · rw [ct_flp hw]; exact h1 s w hs hw
  · rw [vd_flp hw (by norm_num)] at h2 ⊢
    by_cases hf : vd S P α (r.getD w 3) w 2 ∧ ¬ vd S P α (r.getD w 3) w 0
    · have e : f w = true := decide_eq_true hf
      simp only [e, ite_true, Nat.sub_zero, Nat.sub_self] at h2 ⊢
      exact hf.1
    · have e : f w = false := decide_eq_false hf
      simp only [e, Bool.false_eq_true, ite_false] at h2 ⊢
      tauto

theorem no_pat_so (M : Mdl S P α) {L r : List ℕ} {H : List (List ℕ)} {T : Tr}
    (h : chk H T 0 = true) (hH : mkH L r true = H)
    (h1 : ∀ s w, s < 3 → w < 4 → L.getD (4 * s + w) 0 ≤ ct S P α s w)
    (h3 : (vd S P α 0 2 1 → vd S P α 0 1 1) ∧ (vd S P α 0 3 1 → vd S P α 0 2 1)) : False := by
  classical
  let f : ℕ → Bool := fun w => decide (vd S P α (r.getD w 3) w 2 ∧ ¬ vd S P α (r.getD w 3) w 0)
  refine chk_false (mdl_flp M f) (H := H) ?_ T h
  rw [← hH]
  refine tru_mkH (fun s w hs hw => ?_) (fun w hw hr h2 => ?_) (fun _ => ?_)
  · rw [ct_flp hw]; exact h1 s w hs hw
  · rw [vd_flp hw (by norm_num)] at h2 ⊢
    by_cases hf : vd S P α (r.getD w 3) w 2 ∧ ¬ vd S P α (r.getD w 3) w 0
    · have e : f w = true := decide_eq_true hf
      simp only [e, ite_true, Nat.sub_zero, Nat.sub_self] at h2 ⊢
      exact hf.1
    · have e : f w = false := decide_eq_false hf
      simp only [e, Bool.false_eq_true, ite_false] at h2 ⊢
      tauto
  · have e : ∀ w, w < 4 → (vd S (flp P f) α 0 w 1 ↔ vd S P α 0 w 1) := by
      intro w hw
      rw [vd_flp hw (by norm_num)]
      split_ifs <;> rfl
    rw [e 1 (by norm_num), e 2 (by norm_num), e 3 (by norm_num)]
    exact h3

end Pat

/-! ### The decision tree for the count matrices -/

/-- `p n r k`: pattern number `n` with packed row map `r` and column map `k` is below the matrix.
`c n`: the bounds give a contradiction with the sorting, or the sum is small.
`b i v x y`: entry `i` is at least `v` in `x` and less than `v` in `y`. -/
inductive TT
  | p (n r k : ℕ)
  | c (n : ℕ)
  | b (i v : ℕ) (x y : TT)

def pm (r i : ℕ) : ℕ := r / 4 ^ i % 4

def rs (l : List ℕ) (r : ℕ) : ℕ :=
  l.getD (4 * r) 0 + l.getD (4 * r + 1) 0 + l.getD (4 * r + 2) 0 + l.getD (4 * r + 3) 0

def cd (l : List ℕ) (w : ℕ) : ℕ := 16 * l.getD w 0 + 4 * l.getD (4 + w) 0 + l.getD (8 + w) 0

def okp (r n : ℕ) : Bool :=
  (List.range n).all fun i => Nat.blt (pm r i) n && (List.range i).all fun j =>
    !(Nat.beq (pm r i) (pm r j))

def tchk (Q : List (List ℕ)) : TT → List ℕ → List ℕ → Bool
  | .p n r k, lo, _ => okp r 3 && okp k 4 && Nat.blt n Q.length &&
      (List.range 3).all fun s => (List.range 4).all fun w =>
        Nat.ble ((Q.getD n []).getD (4 * s + w) 0) (lo.getD (4 * pm r s + pm k w) 0)
  | .c 0, _, hi => Nat.ble (rs hi 0 + rs hi 1 + rs hi 2) 12
  | .c 1, lo, hi => Nat.blt (rs hi 0) (rs lo 1)
  | .c 2, lo, hi => Nat.blt (rs hi 1) (rs lo 2)
  | .c 3, lo, hi => Nat.blt (cd hi 0) (cd lo 1)
  | .c 4, lo, hi => Nat.blt (cd hi 1) (cd lo 2)
  | .c _, lo, hi => Nat.blt (cd hi 2) (cd lo 3)
  | .b i v x y, lo, hi => tchk Q x (lo.set i v) hi && tchk Q y lo (hi.set i (v - 1)) && Nat.ble 1 v

theorem okp_spec {r n : ℕ} (h : okp r n = true) :
    (∀ i, i < n → pm r i < n) ∧ ∀ i j, i < n → j < n → i ≠ j → pm r i ≠ pm r j := by
  unfold okp at h
  rw [List.all_eq_true] at h
  have h1 : ∀ i, i < n → pm r i < n ∧ ∀ j, j < i → pm r i ≠ pm r j := by
    intro i hi
    have := h i (List.mem_range.2 hi)
    rw [Bool.and_eq_true, List.all_eq_true] at this
    refine ⟨by simpa using this.1, fun j hj => ?_⟩
    have := this.2 j (List.mem_range.2 hj)
    rw [Bool.not_eq_true'] at this
    exact Nat.ne_of_beq_eq_false this
  refine ⟨fun i hi => (h1 i hi).1, fun i j hi hj hij => ?_⟩
  rcases Nat.lt_or_gt_of_ne hij with h2 | h2
  · exact ((h1 j hj).2 i h2).symm
  · exact (h1 i hi).2 j h2

theorem getD_set' (l : List ℕ) (i j v : ℕ) :
    (l.set i v).getD j 0 = if i = j ∧ j < l.length then v else l.getD j 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i = j
  · subst h
    by_cases h1 : i < l.length
    · simp [h1]
    · simp [h1]
  · simp [h]

theorem tchk_sound {Q : List (List ℕ)} {t : ℕ → ℕ}
    (h1 : t 4 + t 5 + t 6 + t 7 ≤ t 0 + t 1 + t 2 + t 3)
    (h2 : t 8 + t 9 + t 10 + t 11 ≤ t 4 + t 5 + t 6 + t 7)
    (h3 : 16 * t 1 + 4 * t 5 + t 9 ≤ 16 * t 0 + 4 * t 4 + t 8)
    (h4 : 16 * t 2 + 4 * t 6 + t 10 ≤ 16 * t 1 + 4 * t 5 + t 9)
    (h5 : 16 * t 3 + 4 * t 7 + t 11 ≤ 16 * t 2 + 4 * t 6 + t 10) (T : TT) :
    ∀ lo hi : List ℕ, (∀ i, lo.getD i 0 ≤ t i) → (∀ i, i < 12 → t i ≤ hi.getD i 0) →
      tchk Q T lo hi = true →
      t 0 + t 1 + t 2 + t 3 + t 4 + t 5 + t 6 + t 7 + t 8 + t 9 + t 10 + t 11 ≤ 12 ∨
      ∃ L ∈ Q, ∃ ρ κ : ℕ → ℕ, (∀ i, i < 3 → ρ i < 3) ∧
        (∀ i j, i < 3 → j < 3 → i ≠ j → ρ i ≠ ρ j) ∧ (∀ i, i < 4 → κ i < 4) ∧
        (∀ i j, i < 4 → j < 4 → i ≠ j → κ i ≠ κ j) ∧
        ∀ s w, s < 3 → w < 4 → L.getD (4 * s + w) 0 ≤ t (4 * ρ s + κ w) := by
  induction T with
  | p n r k =>
    intro lo hi hlo hhi h
    unfold tchk at h
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩ := h
    obtain ⟨a1, a2⟩ := okp_spec ha
    obtain ⟨b1, b2⟩ := okp_spec hb
    have hn : n < Q.length := by simpa using hc
    refine Or.inr ⟨Q.getD n [], ?_, pm r, pm k, a1, a2, b1, b2, fun s w hs hw => ?_⟩
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]
      exact List.getElem_mem hn
    · have := hd s (List.mem_range.2 hs)
      rw [List.all_eq_true] at this
      exact (Nat.le_of_ble_eq_true (this w (List.mem_range.2 hw))).trans (hlo _)
  | c n =>
    intro lo hi hlo hhi h
    have l0 := hlo 0
    have l1 := hlo 1
    have l2 := hlo 2
    have l3 := hlo 3
    have l4 := hlo 4
    have l5 := hlo 5
    have l6 := hlo 6
    have l7 := hlo 7
    have l8 := hlo 8
    have l9 := hlo 9
    have l10 := hlo 10
    have l11 := hlo 11
    have g0 := hhi 0 (by norm_num)
    have g1 := hhi 1 (by norm_num)
    have g2 := hhi 2 (by norm_num)
    have g3 := hhi 3 (by norm_num)
    have g4 := hhi 4 (by norm_num)
    have g5 := hhi 5 (by norm_num)
    have g6 := hhi 6 (by norm_num)
    have g7 := hhi 7 (by norm_num)
    have g8 := hhi 8 (by norm_num)
    have g9 := hhi 9 (by norm_num)
    have g10 := hhi 10 (by norm_num)
    have g11 := hhi 11 (by norm_num)
    refine Or.inl ?_
    rcases n with _ | _ | _ | _ | _ | n <;> unfold tchk at h <;> simp only [Nat.ble_eq, Nat.blt_eq, rs, cd, Nat.mul_zero, Nat.zero_add,
      Nat.mul_one, Nat.reduceMul, Nat.reduceAdd, Nat.add_zero] at h <;> omega
  | b i v x y ihx ihy =>
    intro lo hi hlo hhi h
    unfold tchk at h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨ha, hb⟩, hc⟩ := h
    have hv := Nat.le_of_ble_eq_true hc
    by_cases hi' : v ≤ t i
    · refine ihx _ _ (fun j => ?_) hhi ha
      rw [getD_set']
      split_ifs with e
      · rw [← e.1]; exact hi'
      · exact hlo j
    · refine ihy _ _ hlo (fun j hj => ?_) hb
      rw [getD_set']
      split_ifs with e
      · rw [← e.1]; omega
      · exact hhi j hj

/-- Sort the first `n` indices. -/
theorem sortN (n : ℕ) (a : ℕ → ℕ) : ∃ ρ : ℕ → ℕ, (∀ i, i < n → ρ i < n) ∧
    (∀ i j, i < n → j < n → i ≠ j → ρ i ≠ ρ j) ∧ ∀ i j, i ≤ j → j < n → a (ρ j) ≤ a (ρ i) := by
  let f : Fin n → ℤ := fun i => - (a i : ℤ)
  refine ⟨fun i => if h : i < n then (Tuple.sort f ⟨i, h⟩ : ℕ) else i, fun i hi => ?_,
    fun i j hi hj hij => ?_, fun i j hij hj => ?_⟩
  · simp only [hi, dite_true]; exact (Tuple.sort f ⟨i, hi⟩).2
  · simp only [hi, hj, dite_true]
    intro e
    have := (Tuple.sort f).injective (Fin.ext e)
    exact hij (by simpa using this)
  · have hi : i < n := lt_of_le_of_lt hij hj
    simp only [hi, hj, dite_true]
    have := Tuple.monotone_sort f (show (⟨i, hi⟩ : Fin n) ≤ ⟨j, hj⟩ from hij)
    simp only [f, Function.comp_apply, neg_le_neg_iff, Nat.cast_le] at this
    exact this

section Tot
variable {V : Type} {S : ℕ → V} {P : ℕ → Equiv.Perm V} {α : Finset V}

/-- If every matrix of the list is impossible, then the total count is at most 12. -/
theorem total_le {Q : List (List ℕ)} {T : TT} (hT : tchk Q T
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true)
    (hQ : ∀ L ∈ Q, ∀ (S : ℕ → V) (P : ℕ → Equiv.Perm V), Mdl S P α →
      (∀ s w, s < 3 → w < 4 → L.getD (4 * s + w) 0 ≤ ct S P α s w) → False)
    (M : Mdl S P α) : ∑ s ∈ Finset.range 3, ∑ w ∈ Finset.range 4, ct S P α s w ≤ 12 := by
  obtain ⟨ρ, r1, r2, r3⟩ := sortN 3 fun s => ∑ w ∈ Finset.range 4, ct S P α s w
  obtain ⟨κ, k1, k2, k3⟩ := sortN 4 fun w =>
    16 * ct S P α (ρ 0) w + 4 * ct S P α (ρ 1) w + ct S P α (ρ 2) w
  have hκ : ∀ f : ℕ → ℕ, ∑ w ∈ Finset.range 4, f (κ w) = ∑ w ∈ Finset.range 4, f w := by
    intro f
    refine Finset.sum_nbij κ (fun i hi => ?_) (fun i hi j hj e => ?_) ?_ (fun _ _ => rfl)
    · exact Finset.mem_range.2 (k1 i (Finset.mem_range.1 hi))
    · by_contra hne
      exact k2 i j (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) hne e
    · refine Finset.surjOn_of_injOn_of_card_le κ (fun i hi => ?_) (fun i hi j hj e => ?_) le_rfl
      · exact Finset.mem_coe.2 (Finset.mem_range.2 (k1 i (Finset.mem_range.1 hi)))
      · by_contra hne
        exact k2 i j (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) hne e
  have hρ : ∀ f : ℕ → ℕ, ∑ w ∈ Finset.range 3, f (ρ w) = ∑ w ∈ Finset.range 3, f w := by
    intro f
    refine Finset.sum_nbij ρ (fun i hi => ?_) (fun i hi j hj e => ?_) ?_ (fun _ _ => rfl)
    · exact Finset.mem_range.2 (r1 i (Finset.mem_range.1 hi))
    · by_contra hne
      exact r2 i j (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) hne e
    · refine Finset.surjOn_of_injOn_of_card_le ρ (fun i hi => ?_) (fun i hi j hj e => ?_) le_rfl
      · exact Finset.mem_coe.2 (Finset.mem_range.2 (r1 i (Finset.mem_range.1 hi)))
      · by_contra hne
        exact r2 i j (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) hne e
  let t : ℕ → ℕ := fun i => ct S P α (ρ (i / 4)) (κ (i % 4))
  have q1 := r3 0 1 (by norm_num) (by norm_num)
  have q2 := r3 1 2 (by norm_num) (by norm_num)
  have q3 := k3 0 1 (by norm_num) (by norm_num)
  have q4 := k3 1 2 (by norm_num) (by norm_num)
  have q5 := k3 2 3 (by norm_num) (by norm_num)
  rw [← hκ, ← hκ (fun w => ct S P α (ρ 0) w)] at q1
  rw [← hκ, ← hκ (fun w => ct S P α (ρ 1) w)] at q2
  have q6 := hρ fun s => ∑ w ∈ Finset.range 4, ct S P α s w
  simp only [← hκ (fun w => ct S P α _ w)] at q6
  simp only [← hκ (fun w => ct S P α _ w)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add] at q1 q2 q6 ⊢
  have key := tchk_sound (Q := Q) (t := t) (by simp only [t]; exact q1) (by simp only [t]; exact q2)
    (by simp only [t]; exact q3) (by simp only [t]; exact q4) (by simp only [t]; exact q5) T _ _
    (fun i => ?_) (fun i hi => ?_) hT
  · rcases key with key | ⟨L, hL, ρ', κ', a1, a2, b1, b2, hle⟩
    · simp only [t, Nat.reduceDiv, Nat.reduceMod] at key
      omega
    · exfalso
      refine hQ L hL (fun s => S (ρ (ρ' s))) (fun w => P (κ (κ' w)))
        (mdl_perm M (ρ := fun s => ρ (ρ' s)) (κ := fun w => κ (κ' w))
        (fun s hs => r1 _ (a1 s hs)) (fun w hw => k1 _ (b1 w hw))
        (fun s s' hs hs' h => r2 _ _ (a1 s hs) (a1 s' hs') (a2 s s' hs hs' h))
        (fun s s' hs hs' h => k2 _ _ (b1 s hs) (b1 s' hs') (b2 s s' hs hs' h)))
        (fun s w hs hw => ?_)
      rw [ct_perm (ρ := fun s => ρ (ρ' s)) (κ := fun w => κ (κ' w)) hw (k1 _ (b1 w hw))]
      refine (hle s w hs hw).trans (le_of_eq ?_)
      have := b1 w hw
      simp only [t]
      congr 2 <;> omega
  · have : ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD i 0 = 0 := by
      rw [List.getD_eq_getElem?_getD]
      rcases h : ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ)[i]? with _ | v
      · rfl
      · have := List.mem_of_getElem? h
        simpa using this
    rw [this]; exact Nat.zero_le _
  · refine (ct_le _ _).trans ?_
    interval_cases i <;> exact le_rfl

end Tot

/-! ### Certificates for the count matrices -/


end HamDecomp.StongProp4
