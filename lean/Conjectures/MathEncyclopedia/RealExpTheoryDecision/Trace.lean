import Mathlib
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.Sequent

/- SPDX-License-Identifier: Apache-2.0
Adapted from Evan Sinclair Smith's formalization with OpenAI Codex.
https://github.com/evnsnclr/tarski-exponential/tree/1c54b50c1ae46677805bd24dca0f8018a317d6cc
Changes for v4.36.0 and Goldbach include regrouping modules, imports,
visibility, API updates, and explicit proofs and instances.
See Reduction for attribution and the Apache 2.0 license link.
-/

-- Trace.lean
section
namespace OMA.TarskiH3
open FirstOrder FirstOrder.Language Encodable

def tListEnc : OTerm → List ℕ
  | .fvar _ => []
  | .bvar i => [2 * (2 * i + 1)]
  | .zero => [13]
  | .one => [17]
  | .neg t => 9 :: tListEnc t
  | .exp t => 3 :: tListEnc t
  | .add t₁ t₂ => 1 :: (tListEnc t₁ ++ tListEnc t₂)
  | .mul t₁ t₂ => 5 :: (tListEnc t₁ ++ tListEnc t₂)

def fListEnc (k : ℕ) : OForm → List ℕ
  | .bot => [4 * k + 11]
  | .eq t₁ t₂ =>
    [2 * Nat.pair k (encode (tListEnc t₁)), 2 * Nat.pair k (encode (tListEnc t₂))]
  | .le t₁ t₂ =>
    [13, 4 * k + 3, 2 * Nat.pair k (encode (tListEnc t₁)), 2 * Nat.pair k (encode (tListEnc t₂))]
  | .imp φ ψ => 3 :: (fListEnc k φ ++ fListEnc k ψ)
  | .all _ φ => 7 :: fListEnc (k + 1) φ

lemma encode_list_map {β : Type*} [Encodable β] (l : List β) :
    encode l = encode (l.map encode) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [Encodable.encode_list_cons, ih]

lemma term_listEncode_eq {k : ℕ} (t : L.Term (Empty ⊕ Fin k)) :
    t.listEncode.map encode = tListEnc (fromTerm t) := by
  induction t with
  | var v =>
    rcases v with e | i
    · exact Empty.elim e
    · simp only [Term.listEncode, fromTerm, tListEnc, List.map_cons, List.map_nil,
        encode_inl, encode_inr]
      rfl
  | func f ts ih =>
    rcases f with f | (f | f)
    · cases f
      · simp only [Term.listEncode, fromTerm, tListEnc, List.map_cons, List.finRange_succ,
          List.finRange_zero, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.map_append, Fin.succ_zero_eq_one]
        exact congrArg₂ List.cons rfl (congrArg₂ List.append (ih 0) (ih 1))
      · simp only [Term.listEncode, fromTerm, tListEnc, List.map_cons, List.finRange_succ,
          List.finRange_zero, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.map_append, Fin.succ_zero_eq_one]
        exact congrArg₂ List.cons rfl (congrArg₂ List.append (ih 0) (ih 1))
      · simp only [Term.listEncode, fromTerm, tListEnc, List.map_cons, List.finRange_succ,
          List.finRange_zero, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact congrArg₂ List.cons rfl (ih 0)
      · simp only [Term.listEncode, fromTerm, tListEnc, List.map_cons, List.finRange_zero,
          List.flatMap_nil, List.map_nil]
        rfl
      · simp only [Term.listEncode, fromTerm, tListEnc, List.map_cons, List.finRange_zero,
          List.flatMap_nil, List.map_nil]
        rfl
    · cases f
      simp only [Term.listEncode, fromTerm, tListEnc, List.map_cons, List.finRange_succ,
        List.finRange_zero, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact congrArg₂ List.cons rfl (ih 0)
    · exact Empty.elim f

lemma term_encode_eq {k : ℕ} (t : L.Term (Empty ⊕ Fin k)) :
    encode t = encode (tListEnc (fromTerm t)) := by
  change encode t.listEncode = _
  rw [encode_list_map, term_listEncode_eq]

lemma bf_listEncode_eq {k : ℕ} (φ : L.BoundedFormula Empty k) :
    φ.listEncode.map encode = fListEnc k (fromBF φ) := by
  induction φ with
  | @falsum k =>
    simp only [BoundedFormula.listEncode, fromBF, fListEnc, List.map_cons, List.map_nil]
    congr 1
    simp only [encode_inr, encode_nat]
    omega
  | @equal k t₁ t₂ =>
    simp only [BoundedFormula.listEncode, fromBF, fListEnc, List.map_cons, List.map_nil]
    simp only [encode_inl, encode_sigma_val, encode_nat, term_encode_eq]
  | @rel k l r ts =>
    rcases r with r | (r | r)
    · exact Empty.elim r
    · exact Empty.elim r
    · cases r
      simp only [BoundedFormula.listEncode, fromBF, fListEnc, List.cons_append, List.nil_append,
        List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil, Fin.succ_zero_eq_one]
      refine congrArg₂ List.cons rfl (congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ rfl)))
      · simp only [encode_inr, encode_nat]; omega
      · simp only [encode_inl, encode_sigma_val, encode_nat, term_encode_eq]
      · simp only [encode_inl, encode_sigma_val, encode_nat, term_encode_eq]
  | imp φ ψ ih₁ ih₂ =>
    simp only [BoundedFormula.listEncode, fromBF, fListEnc, List.cons_append, List.map_cons,
      List.map_append, ih₁, ih₂]
    rfl
  | all φ ih =>
    simp only [BoundedFormula.listEncode, fromBF, fListEnc, List.map_cons, ih]
    rfl

lemma sentence_encode_eq (φ : L.Sentence) :
    encode φ = encode (fListEnc 0 (fromBF φ)) := by
  change encode φ.listEncode = _
  rw [encode_list_map, bf_listEncode_eq]

lemma toSent_encode_eq (φ : OForm) (h : φ.isBounded 0 = true) :
    encode (toBF φ h : L.Sentence) = encode (fListEnc 0 φ) := by
  rw [sentence_encode_eq, fromBF_toBF φ h]

def isValidTStep (l : List Bool) (n : ℕ) : Bool :=
  if n == 0 then false
  else
    let p := (n - 1).unpair
    match p.1 with
    | 0 => true
    | 1 => true
    | 2 => p.2 == 0
    | 3 => p.2 == 0
    | 4 => l.getD p.2 false
    | 5 => l.getD p.2 false
    | 6 => l.getD p.2.unpair.1 false && l.getD p.2.unpair.2 false
    | 7 => l.getD p.2.unpair.1 false && l.getD p.2.unpair.2 false
    | _ => false

def isValidTCode (n : ℕ) : Bool := (decT n).isSome

lemma isValidTCode_rec (n : ℕ) :
    isValidTStep ((List.range n).map isValidTCode) n = isValidTCode n := by
  have hget : ∀ m < n, ((List.range n).map isValidTCode).getD m false = isValidTCode m := fun m hm => by
    simp [List.getD, List.getElem?_map, List.getElem?_range hm]
  unfold isValidTStep; conv_rhs => unfold isValidTCode
  by_cases hn : n = 0
  · subst hn; rw [decT]; simp
  · simp only [beq_iff_eq, hn, ↓reduceIte]
    rw [decT, dite_eq_right hn]
    dsimp only
    set p := (n - 1).unpair with hp
    have hp2 : p.2 < n := lt_of_le_of_lt (Nat.unpair_right_le (n - 1)) (by omega)
    have ha : p.2.unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le p.2) hp2
    have hb : p.2.unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le p.2) hp2
    rcases h1 : p.1 with _ | _ | _ | _ | _ | _ | _ | _ | k
    · rfl
    · rfl
    · cases p.2 <;> rfl
    · cases p.2 <;> rfl
    · rw [hget p.2 hp2]; simp [isValidTCode]
    · rw [hget p.2 hp2]; simp [isValidTCode]
    · rw [hget _ ha, hget _ hb]; unfold isValidTCode
      have aux : ∀ x y : Option OTerm,
          (x.isSome && y.isSome) = (match x, y with | some t₁, some t₂ => some (OTerm.add t₁ t₂) | _, _ => none).isSome := by
        rintro (_ | _) (_ | _) <;> rfl
      exact aux _ _
    · rw [hget _ ha, hget _ hb]; unfold isValidTCode
      have aux : ∀ x y : Option OTerm,
          (x.isSome && y.isSome) = (match x, y with | some t₁, some t₂ => some (OTerm.mul t₁ t₂) | _, _ => none).isSome := by
        rintro (_ | _) (_ | _) <;> rfl
      exact aux _ _
    · rfl

def noBVarTStep (l : List Bool) (n : ℕ) : Bool :=
  if n == 0 then false
  else
    let p := (n - 1).unpair
    match p.1 with
    | 0 => true
    | 1 => false
    | 2 => p.2 == 0
    | 3 => p.2 == 0
    | 4 => l.getD p.2 false
    | 5 => l.getD p.2 false
    | 6 => l.getD p.2.unpair.1 false && l.getD p.2.unpair.2 false
    | 7 => l.getD p.2.unpair.1 false && l.getD p.2.unpair.2 false
    | _ => false

def noBVarTCode (n : ℕ) : Bool :=
  match decT n with
  | some t => t.noBVar
  | none => false

lemma noBVarTCode_rec (n : ℕ) :
    noBVarTStep ((List.range n).map noBVarTCode) n = noBVarTCode n := by
  have hget : ∀ m < n, ((List.range n).map noBVarTCode).getD m false = noBVarTCode m := fun m hm => by
    simp [List.getD, List.getElem?_map, List.getElem?_range hm]
  unfold noBVarTStep; conv_rhs => unfold noBVarTCode
  by_cases hn : n = 0
  · subst hn; rw [decT]; simp
  · simp only [beq_iff_eq, hn, ↓reduceIte]
    rw [decT, dite_eq_right hn]
    dsimp only
    set p := (n - 1).unpair with hp
    have hp2 : p.2 < n := lt_of_le_of_lt (Nat.unpair_right_le (n - 1)) (by omega)
    have ha : p.2.unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le p.2) hp2
    have hb : p.2.unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le p.2) hp2
    rcases h1 : p.1 with _ | _ | _ | _ | _ | _ | _ | _ | k
    · rfl
    · rfl
    · cases p.2 <;> rfl
    · cases p.2 <;> rfl
    · rw [hget p.2 hp2]; unfold noBVarTCode
      have aux : ∀ x : Option OTerm,
          (match x with | some t => t.noBVar | none => false) =
          (match x.map OTerm.neg with | some t => t.noBVar | none => false) := by rintro (_ | _) <;> rfl
      exact aux _
    · rw [hget p.2 hp2]; unfold noBVarTCode
      have aux : ∀ x : Option OTerm,
          (match x with | some t => t.noBVar | none => false) =
          (match x.map OTerm.exp with | some t => t.noBVar | none => false) := by rintro (_ | _) <;> rfl
      exact aux _
    · rw [hget _ ha, hget _ hb]; unfold noBVarTCode
      have aux : ∀ x y : Option OTerm,
          ((match x with | some t => t.noBVar | none => false) &&
           (match y with | some t => t.noBVar | none => false)) =
          (match (match x, y with | some t₁, some t₂ => some (OTerm.add t₁ t₂) | _, _ => none) with
           | some t => t.noBVar | none => false) := by rintro (_ | _) (_ | _) <;> simp [OTerm.noBVar]
      exact aux _ _
    · rw [hget _ ha, hget _ hb]; unfold noBVarTCode
      have aux : ∀ x y : Option OTerm,
          ((match x with | some t => t.noBVar | none => false) &&
           (match y with | some t => t.noBVar | none => false)) =
          (match (match x, y with | some t₁, some t₂ => some (OTerm.mul t₁ t₂) | _, _ => none) with
           | some t => t.noBVar | none => false) := by rintro (_ | _) (_ | _) <;> simp [OTerm.noBVar]
      exact aux _ _
    · rfl

def isBoundedTStep (k : ℕ) (l : List Bool) (n : ℕ) : Bool :=
  if n == 0 then false
  else
    let p := (n - 1).unpair
    match p.1 with
    | 0 => false
    | 1 => decide (p.2 < k)
    | 2 => p.2 == 0
    | 3 => p.2 == 0
    | 4 => l.getD p.2 false
    | 5 => l.getD p.2 false
    | 6 => l.getD p.2.unpair.1 false && l.getD p.2.unpair.2 false
    | 7 => l.getD p.2.unpair.1 false && l.getD p.2.unpair.2 false
    | _ => false

def isBoundedTCode (k n : ℕ) : Bool :=
  match decT n with
  | some t => t.isBounded k
  | none => false

lemma isBoundedTCode_rec (k n : ℕ) :
    isBoundedTStep k ((List.range n).map (isBoundedTCode k)) n = isBoundedTCode k n := by
  have hget : ∀ m < n, ((List.range n).map (isBoundedTCode k)).getD m false = isBoundedTCode k m := fun m hm => by
    simp [List.getD, List.getElem?_map, List.getElem?_range hm]
  unfold isBoundedTStep; conv_rhs => unfold isBoundedTCode
  by_cases hn : n = 0
  · subst hn; rw [decT]; simp
  · simp only [beq_iff_eq, hn, ↓reduceIte]
    rw [decT, dite_eq_right hn]
    dsimp only
    set p := (n - 1).unpair with hp
    have hp2 : p.2 < n := lt_of_le_of_lt (Nat.unpair_right_le (n - 1)) (by omega)
    have ha : p.2.unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le p.2) hp2
    have hb : p.2.unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le p.2) hp2
    rcases h1 : p.1 with _ | _ | _ | _ | _ | _ | _ | _ | r
    · rfl
    · rfl
    · cases p.2 <;> rfl
    · cases p.2 <;> rfl
    · rw [hget p.2 hp2]; unfold isBoundedTCode
      have aux : ∀ x : Option OTerm,
          (match x with | some t => t.isBounded k | none => false) =
          (match x.map OTerm.neg with | some t => t.isBounded k | none => false) := by rintro (_ | _) <;> rfl
      exact aux _
    · rw [hget p.2 hp2]; unfold isBoundedTCode
      have aux : ∀ x : Option OTerm,
          (match x with | some t => t.isBounded k | none => false) =
          (match x.map OTerm.exp with | some t => t.isBounded k | none => false) := by rintro (_ | _) <;> rfl
      exact aux _
    · rw [hget _ ha, hget _ hb]; unfold isBoundedTCode
      have aux : ∀ x y : Option OTerm,
          ((match x with | some t => t.isBounded k | none => false) &&
           (match y with | some t => t.isBounded k | none => false)) =
          (match (match x, y with | some t₁, some t₂ => some (OTerm.add t₁ t₂) | _, _ => none) with
           | some t => t.isBounded k | none => false) := by rintro (_ | _) (_ | _) <;> simp [OTerm.isBounded]
      exact aux _ _
    · rw [hget _ ha, hget _ hb]; unfold isBoundedTCode
      have aux : ∀ x y : Option OTerm,
          ((match x with | some t => t.isBounded k | none => false) &&
           (match y with | some t => t.isBounded k | none => false)) =
          (match (match x, y with | some t₁, some t₂ => some (OTerm.mul t₁ t₂) | _, _ => none) with
           | some t => t.isBounded k | none => false) := by rintro (_ | _) (_ | _) <;> simp [OTerm.isBounded]
      exact aux _ _
    · rfl

def hasFVarTStep (v : ℕ) (l : List Bool) (n : ℕ) : Bool :=
  if n == 0 then false
  else
    let p := (n - 1).unpair
    match p.1 with
    | 0 => p.2 == v
    | 1 => false
    | 2 => false
    | 3 => false
    | 4 => l.getD p.2 false
    | 5 => l.getD p.2 false
    | 6 => if isValidTCode p.2.unpair.1 && isValidTCode p.2.unpair.2 then
             l.getD p.2.unpair.1 false || l.getD p.2.unpair.2 false else false
    | 7 => if isValidTCode p.2.unpair.1 && isValidTCode p.2.unpair.2 then
             l.getD p.2.unpair.1 false || l.getD p.2.unpair.2 false else false
    | _ => false

def hasFVarTCode (v n : ℕ) : Bool :=
  match decT n with
  | some t => t.hasFVar v
  | none => false

lemma hasFVarTCode_rec (v n : ℕ) :
    hasFVarTStep v ((List.range n).map (hasFVarTCode v)) n = hasFVarTCode v n := by
  have hget : ∀ m < n, ((List.range n).map (hasFVarTCode v)).getD m false = hasFVarTCode v m := fun m hm => by
    simp [List.getD, List.getElem?_map, List.getElem?_range hm]
  unfold hasFVarTStep; conv_rhs => unfold hasFVarTCode
  by_cases hn : n = 0
  · subst hn; rw [decT]; simp
  · simp only [beq_iff_eq, hn, ↓reduceIte]
    rw [decT, dite_eq_right hn]
    dsimp only
    set p := (n - 1).unpair with hp
    have hp2 : p.2 < n := lt_of_le_of_lt (Nat.unpair_right_le (n - 1)) (by omega)
    have ha : p.2.unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le p.2) hp2
    have hb : p.2.unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le p.2) hp2
    rcases h1 : p.1 with _ | _ | _ | _ | _ | _ | _ | _ | r
    · by_cases h : p.2 = v <;> simp [OTerm.hasFVar, h]
    · rfl
    · cases p.2 <;> rfl
    · cases p.2 <;> rfl
    · rw [hget p.2 hp2]; unfold hasFVarTCode
      have aux : ∀ x : Option OTerm,
          (match x with | some t => t.hasFVar v | none => false) =
          (match x.map OTerm.neg with | some t => t.hasFVar v | none => false) := by rintro (_ | _) <;> rfl
      exact aux _
    · rw [hget p.2 hp2]; unfold hasFVarTCode
      have aux : ∀ x : Option OTerm,
          (match x with | some t => t.hasFVar v | none => false) =
          (match x.map OTerm.exp with | some t => t.hasFVar v | none => false) := by rintro (_ | _) <;> rfl
      exact aux _
    · rw [hget _ ha, hget _ hb]; unfold hasFVarTCode isValidTCode
      have aux : ∀ x y : Option OTerm,
          (if x.isSome && y.isSome then
            (match x with | some t => t.hasFVar v | none => false) ||
            (match y with | some t => t.hasFVar v | none => false) else false) =
          (match (match x, y with | some t₁, some t₂ => some (OTerm.add t₁ t₂) | _, _ => none) with
           | some t => t.hasFVar v | none => false) := by rintro (_ | _) (_ | _) <;> rfl
      exact aux _ _
    · rw [hget _ ha, hget _ hb]; unfold hasFVarTCode isValidTCode
      have aux : ∀ x y : Option OTerm,
          (if x.isSome && y.isSome then
            (match x with | some t => t.hasFVar v | none => false) ||
            (match y with | some t => t.hasFVar v | none => false) else false) =
          (match (match x, y with | some t₁, some t₂ => some (OTerm.mul t₁ t₂) | _, _ => none) with
           | some t => t.hasFVar v | none => false) := by rintro (_ | _) (_ | _) <;> rfl
      exact aux _ _
    · rfl

def substBTStep (ku : ℕ × ℕ) (l : List ℕ) (n : ℕ) : ℕ :=
  if n == 0 then 0
  else
    let p := (n - 1).unpair
    match p.1 with
    | 0 => n
    | 1 => if p.2 == ku.1 then ku.2 else n
    | 2 => if p.2 == 0 then n else 0
    | 3 => if p.2 == 0 then n else 0
    | 4 => let a := l.getD p.2 0; if a == 0 then 0 else Nat.pair 4 a + 1
    | 5 => let a := l.getD p.2 0; if a == 0 then 0 else Nat.pair 5 a + 1
    | 6 =>
      let a := l.getD p.2.unpair.1 0
      let b := l.getD p.2.unpair.2 0
      if a == 0 || b == 0 then 0 else Nat.pair 6 (Nat.pair a b) + 1
    | 7 =>
      let a := l.getD p.2.unpair.1 0
      let b := l.getD p.2.unpair.2 0
      if a == 0 || b == 0 then 0 else Nat.pair 7 (Nat.pair a b) + 1
    | _ => 0

def substBTCode (ku : ℕ × ℕ) (n : ℕ) : ℕ :=
  match decT n, decT ku.2 with
  | some t, some u => encT (t.substB ku.1 u)
  | _, _ => 0

lemma substBTCode_rec (ku : ℕ × ℕ) (hku : isValidTCode ku.2 = true) (n : ℕ) :
    substBTStep ku ((List.range n).map (substBTCode ku)) n = substBTCode ku n := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hku
  have hget : ∀ m < n, ((List.range n).map (substBTCode ku)).getD m 0 = substBTCode ku m := fun m hm => by
    simp [List.getD, List.getElem?_map, List.getElem?_range hm]
  unfold substBTStep; conv_rhs => unfold substBTCode
  by_cases hn : n = 0
  · subst hn; rw [decT]; simp
  · rw [ite_eq_right (by simp [hn])]
    set p := (n - 1).unpair with hp
    rw [decT, dite_eq_right hn]
    simp only [← hp]
    have hp2 : p.2 < n := lt_of_le_of_lt (Nat.unpair_right_le (n - 1)) (by omega)
    have ha : p.2.unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le p.2) hp2
    have hb : p.2.unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le p.2) hp2
    have hpair : Nat.pair p.1 p.2 + 1 = n := by rw [hp, Nat.pair_unpair]; omega
    rcases h1 : p.1 with _ | _ | _ | _ | _ | _ | _ | _ | r
    · rw [hu]; simp only [OTerm.substB, encT]; simpa [h1] using hpair.symm
    · rw [hu]; simp only [OTerm.substB]
      by_cases hk : p.2 = ku.1
      · simp [hk, encT_decT hu]
      · simp only [beq_iff_eq, hk, ↓reduceIte, encT]; simpa [h1] using hpair.symm
    · by_cases h0 : p.2 = 0
      · simp only [beq_iff_eq, h0, ↓reduceIte, hu, OTerm.substB, encT]; simpa [h1, h0] using hpair.symm
      · simp [h0]
    · by_cases h0 : p.2 = 0
      · simp only [beq_iff_eq, h0, ↓reduceIte, hu, OTerm.substB, encT]; simpa [h1, h0] using hpair.symm
      · simp [h0]
    · rw [hget p.2 hp2]; unfold substBTCode; rw [hu]
      cases decT p.2 <;> simp [(encT_pos _).ne', OTerm.substB, encT]
    · rw [hget p.2 hp2]; unfold substBTCode; rw [hu]
      cases decT p.2 <;> simp [(encT_pos _).ne', OTerm.substB, encT]
    · rw [hget _ ha, hget _ hb]; unfold substBTCode; rw [hu]
      cases decT p.2.unpair.1 <;> cases decT p.2.unpair.2 <;> simp [(encT_pos _).ne', OTerm.substB, encT]
    · rw [hget _ ha, hget _ hb]; unfold substBTCode; rw [hu]
      cases decT p.2.unpair.1 <;> cases decT p.2.unpair.2 <;> simp [(encT_pos _).ne', OTerm.substB, encT]
    · rfl

def substBTCode' (ku : ℕ × ℕ) (n : ℕ) : ℕ :=
  if isValidTCode ku.2 then substBTCode ku n else 0

def tListEncStep (l : List (List ℕ)) (n : ℕ) : List ℕ :=
  if n == 0 then []
  else
    let p := (n - 1).unpair
    match p.1 with
    | 0 => []
    | 1 => [2 * (2 * p.2 + 1)]
    | 2 => if p.2 == 0 then [13] else []
    | 3 => if p.2 == 0 then [17] else []
    | 4 => if isValidTCode p.2 then 9 :: l.getD p.2 [] else []
    | 5 => if isValidTCode p.2 then 3 :: l.getD p.2 [] else []
    | 6 => if isValidTCode p.2.unpair.1 && isValidTCode p.2.unpair.2 then
             1 :: (l.getD p.2.unpair.1 [] ++ l.getD p.2.unpair.2 []) else []
    | 7 => if isValidTCode p.2.unpair.1 && isValidTCode p.2.unpair.2 then
             5 :: (l.getD p.2.unpair.1 [] ++ l.getD p.2.unpair.2 []) else []
    | _ => []

def tListEncCode (n : ℕ) : List ℕ :=
  match decT n with
  | some t => tListEnc t
  | none => []

lemma tListEncCode_encT (t : OTerm) : tListEncCode (encT t) = tListEnc t := by
  simp [tListEncCode, decT_encT]

lemma tListEncCode_rec (n : ℕ) :
    tListEncStep ((List.range n).map tListEncCode) n = tListEncCode n := by
  have hget : ∀ m < n, ((List.range n).map tListEncCode).getD m [] = tListEncCode m := fun m hm => by
    simp [List.getD, List.getElem?_map, List.getElem?_range hm]
  unfold tListEncStep; conv_rhs => unfold tListEncCode
  by_cases hn : n = 0
  · subst hn; rw [decT]; simp
  · simp only [beq_iff_eq, hn, ↓reduceIte]
    rw [decT, dite_eq_right hn]
    dsimp only
    set p := (n - 1).unpair with hp
    have hp2 : p.2 < n := lt_of_le_of_lt (Nat.unpair_right_le (n - 1)) (by omega)
    have ha : p.2.unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le p.2) hp2
    have hb : p.2.unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le p.2) hp2
    rcases h1 : p.1 with _ | _ | _ | _ | _ | _ | _ | _ | k
    · rfl
    · rfl
    · cases p.2 <;> rfl
    · cases p.2 <;> rfl
    · rw [hget p.2 hp2]; unfold tListEncCode isValidTCode
      have aux : ∀ x : Option OTerm,
          (if x.isSome then 9 :: match x with | some t => tListEnc t | none => [] else []) =
          (match x.map OTerm.neg with | some t => tListEnc t | none => []) := by rintro (_ | _) <;> rfl
      exact aux _
    · rw [hget p.2 hp2]; unfold tListEncCode isValidTCode
      have aux : ∀ x : Option OTerm,
          (if x.isSome then 3 :: match x with | some t => tListEnc t | none => [] else []) =
          (match x.map OTerm.exp with | some t => tListEnc t | none => []) := by rintro (_ | _) <;> rfl
      exact aux _
    · rw [hget _ ha, hget _ hb]; unfold tListEncCode isValidTCode
      have aux : ∀ x y : Option OTerm,
          (if x.isSome && y.isSome then
            1 :: ((match x with | some t => tListEnc t | none => []) ++
                  (match y with | some t => tListEnc t | none => [])) else []) =
          (match (match x, y with | some t₁, some t₂ => some (OTerm.add t₁ t₂) | _, _ => none) with
           | some t => tListEnc t | none => []) := by rintro (_ | _) (_ | _) <;> rfl
      exact aux _ _
    · rw [hget _ ha, hget _ hb]; unfold tListEncCode isValidTCode
      have aux : ∀ x y : Option OTerm,
          (if x.isSome && y.isSome then
            5 :: ((match x with | some t => tListEnc t | none => []) ++
                  (match y with | some t => tListEnc t | none => [])) else []) =
          (match (match x, y with | some t₁, some t₂ => some (OTerm.mul t₁ t₂) | _, _ => none) with
           | some t => tListEnc t | none => []) := by rintro (_ | _) (_ | _) <;> rfl
      exact aux _ _
    · rfl

def isValidFStep (l : List Bool) (n : ℕ) : Bool :=
  if n == 0 then false
  else
    let p := (n - 1).unpair
    match p.1 with
    | 0 => p.2 == 0
    | 1 => isValidTCode p.2.unpair.1 && isValidTCode p.2.unpair.2
    | 2 => isValidTCode p.2.unpair.1 && isValidTCode p.2.unpair.2
    | 3 => l.getD p.2.unpair.1 false && l.getD p.2.unpair.2 false
    | 4 => l.getD p.2.unpair.2 false
    | _ => false

def isValidFCode (n : ℕ) : Bool := (decF n).isSome

lemma isValidFCode_rec (n : ℕ) :
    isValidFStep ((List.range n).map isValidFCode) n = isValidFCode n := by
  have hget : ∀ m < n, ((List.range n).map isValidFCode).getD m false = isValidFCode m := fun m hm => by
    simp [List.getD, List.getElem?_map, List.getElem?_range hm]
  unfold isValidFStep; conv_rhs => unfold isValidFCode
  by_cases hn : n = 0
  · subst hn; rw [decF]; simp
  · simp only [beq_iff_eq, hn, ↓reduceIte]
    rw [decF, dite_eq_right hn]
    dsimp only
    set p := (n - 1).unpair with hp
    have hp2 : p.2 < n := lt_of_le_of_lt (Nat.unpair_right_le (n - 1)) (by omega)
    have ha : p.2.unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le p.2) hp2
    have hb : p.2.unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le p.2) hp2
    rcases h1 : p.1 with _ | _ | _ | _ | _ | r
    · cases p.2 <;> rfl
    · unfold isValidTCode
      have aux : ∀ x y : Option OTerm,
          (x.isSome && y.isSome) = (match x, y with | some t₁, some t₂ => some (OForm.eq t₁ t₂) | _, _ => none).isSome := by
        rintro (_ | _) (_ | _) <;> rfl
      exact aux _ _
    · unfold isValidTCode
      have aux : ∀ x y : Option OTerm,
          (x.isSome && y.isSome) = (match x, y with | some t₁, some t₂ => some (OForm.le t₁ t₂) | _, _ => none).isSome := by
        rintro (_ | _) (_ | _) <;> rfl
      exact aux _ _
    · rw [hget _ ha, hget _ hb]; unfold isValidFCode
      have aux : ∀ x y : Option OForm,
          (x.isSome && y.isSome) = (match x, y with | some φ, some ψ => some (OForm.imp φ ψ) | _, _ => none).isSome := by
        rintro (_ | _) (_ | _) <;> rfl
      exact aux _ _
    · rw [hget _ hb]; simp [isValidFCode]
    · rfl

def hasFVarFStep (v : ℕ) (l : List Bool) (n : ℕ) : Bool :=
  if n == 0 then false
  else
    let p := (n - 1).unpair
    match p.1 with
    | 0 => false
    | 1 => if isValidTCode p.2.unpair.1 && isValidTCode p.2.unpair.2 then
             hasFVarTCode v p.2.unpair.1 || hasFVarTCode v p.2.unpair.2 else false
    | 2 => if isValidTCode p.2.unpair.1 && isValidTCode p.2.unpair.2 then
             hasFVarTCode v p.2.unpair.1 || hasFVarTCode v p.2.unpair.2 else false
    | 3 => if isValidFCode p.2.unpair.1 && isValidFCode p.2.unpair.2 then
             l.getD p.2.unpair.1 false || l.getD p.2.unpair.2 false else false
    | 4 => l.getD p.2.unpair.2 false
    | _ => false

def hasFVarFCode (v n : ℕ) : Bool :=
  match decF n with
  | some φ => φ.hasFVar v
  | none => false

lemma hasFVarFCode_rec (v n : ℕ) :
    hasFVarFStep v ((List.range n).map (hasFVarFCode v)) n = hasFVarFCode v n := by
  have hget : ∀ m < n, ((List.range n).map (hasFVarFCode v)).getD m false = hasFVarFCode v m := fun m hm => by
    simp [List.getD, List.getElem?_map, List.getElem?_range hm]
  unfold hasFVarFStep; conv_rhs => unfold hasFVarFCode
  by_cases hn : n = 0
  · subst hn; rw [decF]; simp
  · simp only [beq_iff_eq, hn, ↓reduceIte]
    rw [decF, dite_eq_right hn]
    dsimp only
    set p := (n - 1).unpair with hp
    have hp2 : p.2 < n := lt_of_le_of_lt (Nat.unpair_right_le (n - 1)) (by omega)
    have ha : p.2.unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le p.2) hp2
    have hb : p.2.unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le p.2) hp2
    rcases h1 : p.1 with _ | _ | _ | _ | _ | r
    · cases p.2 <;> rfl
    · unfold hasFVarTCode isValidTCode
      have aux : ∀ x y : Option OTerm,
          (if x.isSome && y.isSome then
            (match x with | some t => t.hasFVar v | none => false) ||
            (match y with | some t => t.hasFVar v | none => false) else false) =
          (match (match x, y with | some t₁, some t₂ => some (OForm.eq t₁ t₂) | _, _ => none) with
           | some φ => φ.hasFVar v | none => false) := by rintro (_ | _) (_ | _) <;> rfl
      exact aux _ _
    · unfold hasFVarTCode isValidTCode
      have aux : ∀ x y : Option OTerm,
          (if x.isSome && y.isSome then
            (match x with | some t => t.hasFVar v | none => false) ||
            (match y with | some t => t.hasFVar v | none => false) else false) =
          (match (match x, y with | some t₁, some t₂ => some (OForm.le t₁ t₂) | _, _ => none) with
           | some φ => φ.hasFVar v | none => false) := by rintro (_ | _) (_ | _) <;> rfl
      exact aux _ _
    · rw [hget _ ha, hget _ hb]; unfold hasFVarFCode isValidFCode
      have aux : ∀ x y : Option OForm,
          (if x.isSome && y.isSome then
            (match x with | some φ => φ.hasFVar v | none => false) ||
            (match y with | some φ => φ.hasFVar v | none => false) else false) =
          (match (match x, y with | some φ, some ψ => some (OForm.imp φ ψ) | _, _ => none) with
           | some χ => χ.hasFVar v | none => false) := by rintro (_ | _) (_ | _) <;> rfl
      exact aux _ _
    · rw [hget _ hb]; unfold hasFVarFCode
      have aux : ∀ x : Option OForm,
          (match x with | some φ => φ.hasFVar v | none => false) =
          (match x.map (OForm.all p.2.unpair.1) with | some φ => φ.hasFVar v | none => false) := by
        rintro (_ | _) <;> rfl
      exact aux _
    · rfl

def substBFStep (ku : ℕ × ℕ) (l : List ℕ) (n : ℕ) : ℕ :=
  if n == 0 then 0
  else
    let p := (n - 1).unpair
    match p.1 with
    | 0 => if p.2 == 0 && isValidTCode ku.2 then n else 0
    | 1 =>
      let a := substBTCode' ku p.2.unpair.1
      let b := substBTCode' ku p.2.unpair.2
      if a == 0 || b == 0 then 0 else Nat.pair 1 (Nat.pair a b) + 1
    | 2 =>
      let a := substBTCode' ku p.2.unpair.1
      let b := substBTCode' ku p.2.unpair.2
      if a == 0 || b == 0 then 0 else Nat.pair 2 (Nat.pair a b) + 1
    | 3 =>
      let a := l.getD p.2.unpair.1 0
      let b := l.getD p.2.unpair.2 0
      if a == 0 || b == 0 then 0 else Nat.pair 3 (Nat.pair a b) + 1
    | 4 =>
      let m := p.2.unpair.1
      let body := p.2.unpair.2
      if m == ku.1 then
        if isValidFCode body && isValidTCode ku.2 then n else 0
      else
        let b := l.getD body 0
        if b == 0 then 0 else Nat.pair 4 (Nat.pair m b) + 1
    | _ => 0

def substBFCode (ku : ℕ × ℕ) (n : ℕ) : ℕ :=
  match decF n, decT ku.2 with
  | some φ, some u => encF (φ.substB ku.1 u)
  | _, _ => 0

lemma substBFCode_rec (ku : ℕ × ℕ) (n : ℕ) :
    substBFStep ku ((List.range n).map (substBFCode ku)) n = substBFCode ku n := by
  have hget : ∀ m < n, ((List.range n).map (substBFCode ku)).getD m 0 = substBFCode ku m := fun m hm => by
    simp [List.getD, List.getElem?_map, List.getElem?_range hm]
  by_cases hku : isValidTCode ku.2 = true
  · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hku
    unfold substBFStep; conv_rhs => unfold substBFCode
    by_cases hn : n = 0
    · subst hn; rw [decF]; simp
    · rw [ite_eq_right (by simp [hn])]
      set p := (n - 1).unpair with hp
      rw [decF, dite_eq_right hn]
      simp only [← hp]
      have hp2 : p.2 < n := lt_of_le_of_lt (Nat.unpair_right_le (n - 1)) (by omega)
      have ha : p.2.unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le p.2) hp2
      have hb : p.2.unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le p.2) hp2
      have hpair : Nat.pair p.1 p.2 + 1 = n := by rw [hp, Nat.pair_unpair]; omega
      rcases h1 : p.1 with _ | _ | _ | _ | _ | r
      · by_cases h0 : p.2 = 0
        · simp only [h0, hku, ↓reduceIte, hu, OForm.substB, encF]
          simpa [h1, h0] using hpair.symm
        · simp [h0]
      · simp only [substBTCode', hku, ↓reduceIte]; unfold substBTCode; rw [hu]
        cases decT p.2.unpair.1 <;> cases decT p.2.unpair.2 <;> simp [(encT_pos _).ne', OForm.substB, encF]
      · simp only [substBTCode', hku, ↓reduceIte]; unfold substBTCode; rw [hu]
        cases decT p.2.unpair.1 <;> cases decT p.2.unpair.2 <;> simp [(encT_pos _).ne', OForm.substB, encF]
      · rw [hget _ ha, hget _ hb]; unfold substBFCode; rw [hu]
        cases decF p.2.unpair.1 <;> cases decF p.2.unpair.2 <;> simp [(encF_pos _).ne', OForm.substB, encF]
      · rw [hget _ hb]; unfold substBFCode isValidFCode; rw [hu, hku]
        by_cases hmk : p.2.unpair.1 = ku.1
        · simp only [beq_iff_eq, hmk, ↓reduceIte, Bool.and_true]
          cases hB : decF p.2.unpair.2 with
          | none => rfl
          | some φ =>
            simp only [Option.isSome_some, ↓reduceIte, Option.map_some, OForm.substB, encF]
            rw [encF_decF hB, ← hmk, Nat.pair_unpair]
            simpa [h1] using hpair.symm
        · simp only [beq_iff_eq, hmk, ↓reduceIte]
          cases decF p.2.unpair.2 <;> simp [hmk, (encF_pos _).ne', OForm.substB, encF]
      · rfl
  · have hu : decT ku.2 = none := by
      cases h : decT ku.2 with
      | none => rfl
      | some u => exact False.elim (hku (by simp [isValidTCode, h]))
    have hsub0 : ∀ m, substBFCode ku m = 0 := fun m => by simp [substBFCode, hu]
    have hget0 : ∀ m, ((List.range n).map (substBFCode ku)).getD m 0 = 0 := fun m => by
      by_cases hm : m < n
      · simp [List.getD, List.getElem?_map, List.getElem?_range hm, hsub0]
      · have hge : ((List.range n).map (substBFCode ku)).length ≤ m := by simp; omega
        simp [List.getD, List.getElem?_eq_none hge]
    rw [hsub0 n]
    unfold substBFStep
    by_cases hn : n = 0
    · simp [hn]
    · simp only [beq_iff_eq, hn, ↓reduceIte]
      set p := (n - 1).unpair
      rcases p.1 with _ | _ | _ | _ | _ | r
      · simp [hku]
      · simp [substBTCode', hku]
      · simp [substBTCode', hku]
      · rw [hget0, hget0]; rfl
      · by_cases hmk : p.2.unpair.1 = ku.1
        · simp [hmk, hku]
        · simp only [hmk, ↓reduceIte]; rw [hget0]; rfl
      · rfl

def encStep (st : (Bool × List (ℕ × ℕ)) × List ℕ) : (Bool × List (ℕ × ℕ)) × List ℕ :=
  let ok := st.1.1
  let stack := st.1.2
  let revOut := st.2
  if !ok then st
  else
    match stack with
    | [] => st
    | (tag, val) :: rest =>
      if tag == 0 then ((true, rest), val :: revOut)
      else if tag == 1 then
        let k := val.unpair.1
        let c := val.unpair.2
        if c == 0 then ((false, []), revOut)
        else
          let p := (c - 1).unpair
          match p.1 with
          | 0 =>
            if p.2 == 0 then ((true, (0, 4 * k + 11) :: rest), revOut)
            else ((false, []), revOut)
          | 1 =>
            let a := p.2.unpair.1
            let b := p.2.unpair.2
            if isBoundedTCode k a && isBoundedTCode k b then
              ((true, (0, 2 * Nat.pair k (encode (tListEncCode a))) ::
                      (0, 2 * Nat.pair k (encode (tListEncCode b))) :: rest), revOut)
            else ((false, []), revOut)
          | 2 =>
            let a := p.2.unpair.1
            let b := p.2.unpair.2
            if isBoundedTCode k a && isBoundedTCode k b then
              ((true, (0, 13) :: (0, 4 * k + 3) ::
                      (0, 2 * Nat.pair k (encode (tListEncCode a))) ::
                      (0, 2 * Nat.pair k (encode (tListEncCode b))) :: rest), revOut)
            else ((false, []), revOut)
          | 3 =>
            let a := p.2.unpair.1
            let b := p.2.unpair.2
            ((true, (0, 3) :: (1, Nat.pair k a) :: (1, Nat.pair k b) :: rest), revOut)
          | 4 =>
            let m := p.2.unpair.1
            let body := p.2.unpair.2
            if m == k then ((true, (0, 7) :: (1, Nat.pair (k + 1) body) :: rest), revOut)
            else ((false, []), revOut)
          | _ => ((false, []), revOut)
      else ((false, []), revOut)

def encodeIfBounded (c : ℕ) : Option ℕ :=
  let res := encStep^[5 * c + 5] ((true, [(1, Nat.pair 0 c)]), [])
  if res.1.1 && res.1.2.isEmpty then some (encode res.2.reverse) else none

def stepsNeeded : OForm → ℕ
  | .bot => 2
  | .eq _ _ => 3
  | .le _ _ => 5
  | .imp φ ψ => 2 + stepsNeeded φ + stepsNeeded ψ
  | .all _ φ => 2 + stepsNeeded φ

lemma stepsNeeded_le (φ : OForm) : stepsNeeded φ ≤ 5 * φ.size := by
  induction φ with
  | bot => simp [stepsNeeded, OForm.size]
  | eq _ _ => simp [stepsNeeded, OForm.size]
  | le _ _ => simp [stepsNeeded, OForm.size]
  | imp φ ψ ih₁ ih₂ => simp [stepsNeeded, OForm.size]; omega
  | all _ φ ih => simp [stepsNeeded, OForm.size]; omega

lemma encStep_nil (revOut : List ℕ) (n : ℕ) :
    encStep^[n] ((true, []), revOut) = ((true, []), revOut) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    rfl

lemma encStep_forward (φ : OForm) (k : ℕ) (h : φ.isBounded k = true)
    (rest : List (ℕ × ℕ)) (revOut : List ℕ) :
    encStep^[stepsNeeded φ] ((true, (1, Nat.pair k (encF φ)) :: rest), revOut) =
      ((true, rest), (fListEnc k φ).reverse ++ revOut) := by
  induction φ generalizing k rest revOut with
  | bot =>
    simp [stepsNeeded, Function.iterate_succ_apply, encStep, encF, fListEnc]
  | eq t₁ t₂ =>
    simp only [OForm.isBounded, Bool.and_eq_true] at h
    have h1 : isBoundedTCode k (encT t₁) = true := by simp [isBoundedTCode, decT_encT, h.1]
    have h2 : isBoundedTCode k (encT t₂) = true := by simp [isBoundedTCode, decT_encT, h.2]
    simp [stepsNeeded, Function.iterate_succ_apply, encStep, encF, h1, h2,
      tListEncCode_encT, fListEnc]
  | le t₁ t₂ =>
    simp only [OForm.isBounded, Bool.and_eq_true] at h
    have h1 : isBoundedTCode k (encT t₁) = true := by simp [isBoundedTCode, decT_encT, h.1]
    have h2 : isBoundedTCode k (encT t₂) = true := by simp [isBoundedTCode, decT_encT, h.2]
    simp [stepsNeeded, Function.iterate_succ_apply, encStep, encF, h1, h2,
      tListEncCode_encT, fListEnc]
  | imp φ ψ ih₁ ih₂ =>
    simp only [OForm.isBounded, Bool.and_eq_true] at h
    have hstep : stepsNeeded (.imp φ ψ) = stepsNeeded ψ + (stepsNeeded φ + 2) := by
      simp [stepsNeeded]; omega
    rw [hstep, Function.iterate_add_apply, Function.iterate_add_apply]
    have h2 : encStep^[2] ((true, (1, Nat.pair k (encF (.imp φ ψ))) :: rest), revOut) =
        ((true, (1, Nat.pair k (encF φ)) :: (1, Nat.pair k (encF ψ)) :: rest), 3 :: revOut) := by
      simp [Function.iterate_succ_apply, encStep, encF]
    rw [h2, ih₁ k h.1 _ _, ih₂ k h.2 _ _]
    simp [fListEnc, List.reverse_append, List.append_assoc]
  | all m φ ih =>
    simp only [OForm.isBounded, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨rfl, hφ⟩
    have hstep : stepsNeeded (.all m φ) = stepsNeeded φ + 2 := by
      simp [stepsNeeded]; omega
    rw [hstep, Function.iterate_add_apply]
    have h2 : encStep^[2] ((true, (1, Nat.pair m (encF (.all m φ))) :: rest), revOut) =
        ((true, (1, Nat.pair (m + 1) (encF φ)) :: rest), 7 :: revOut) := by
      simp [Function.iterate_succ_apply, encStep, encF]
    rw [h2, ih (m + 1) hφ _ _]
    simp [fListEnc, List.append_assoc]

lemma encodeIfBounded_encF (φ : OForm) (h : φ.isBounded 0 = true) :
    encodeIfBounded (encF φ) = some (encode (fListEnc 0 φ)) := by
  unfold encodeIfBounded
  have hle : stepsNeeded φ ≤ 5 * encF φ + 5 := by
    have := stepsNeeded_le φ
    have := encF_ge_size φ
    omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  rw [hd, Nat.add_comm, Function.iterate_add_apply, encStep_forward φ 0 h [] [],
    List.append_nil, encStep_nil]
  simp

def stackDenotes : List (ℕ × ℕ) → Option (List ℕ)
  | [] => some []
  | (tag, val) :: rest =>
    if tag = 0 then (stackDenotes rest).map (val :: ·)
    else if tag = 1 then
      match decF val.unpair.2, stackDenotes rest with
      | some φ, some r => if φ.isBounded val.unpair.1 then some (fListEnc val.unpair.1 φ ++ r) else none
      | _, _ => none
    else none

lemma encStep_back {stack stack' : List (ℕ × ℕ)} {revOut revOut' outFinal : List ℕ}
    (hstep : encStep ((true, stack), revOut) = ((true, stack'), revOut'))
    (r' : List ℕ) (hd' : stackDenotes stack' = some r')
    (hout : outFinal = r'.reverse ++ revOut') :
    ∃ r : List ℕ, stackDenotes stack = some r ∧ outFinal = r.reverse ++ revOut := by
  cases stack with
  | nil =>
    simp [encStep] at hstep
    rcases hstep with ⟨rfl, rfl⟩
    exact ⟨r', hd', hout⟩
  | cons item rest =>
    rcases item with ⟨tag, val⟩
    unfold encStep at hstep
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
    by_cases ht0 : tag = 0
    · subst ht0
      simp only [beq_self_eq_true, ↓reduceIte, Prod.mk.injEq, true_and] at hstep
      rcases hstep with ⟨rfl, rfl⟩
      refine ⟨val :: r', ?_, ?_⟩
      · simp [stackDenotes, hd']
      · simp [hout, List.append_assoc]
    · by_cases ht1 : tag = 1
      · subst ht1
        simp only [show (1 == 0) = false by rfl, Bool.false_eq_true, ↓reduceIte,
          beq_self_eq_true] at hstep
        set k := val.unpair.1 with hk_def
        set c := val.unpair.2 with hc_def
        by_cases hc : c = 0
        · simp [hc] at hstep
        · simp only [beq_iff_eq, hc, ↓reduceIte] at hstep
          set p := (c - 1).unpair with hp
          have hdec : decF c =
              match p.1 with
              | 0 => if p.2 = 0 then some .bot else none
              | 1 => match decT p.2.unpair.1, decT p.2.unpair.2 with
                     | some t₁, some t₂ => some (.eq t₁ t₂) | _, _ => none
              | 2 => match decT p.2.unpair.1, decT p.2.unpair.2 with
                     | some t₁, some t₂ => some (.le t₁ t₂) | _, _ => none
              | 3 => match decF p.2.unpair.1, decF p.2.unpair.2 with
                     | some φ, some ψ => some (.imp φ ψ) | _, _ => none
              | 4 => (decF p.2.unpair.2).map (.all p.2.unpair.1)
              | _ => none := by
                rw [decF, dite_eq_right hc]
                rfl
          rcases h1 : p.1 with _ | _ | _ | _ | _ | z
          · simp only [h1] at hstep hdec
            by_cases hp0 : p.2 = 0
            · simp only [hp0, ↓reduceIte, Prod.mk.injEq, true_and] at hstep hdec
              rcases hstep with ⟨rfl, rfl⟩
              simp only [stackDenotes, ↓reduceIte, Option.map_eq_some_iff] at hd'
              obtain ⟨r0, hr0, rfl⟩ := hd'
              refine ⟨(4 * k + 11) :: r0, ?_, hout⟩
              simp [stackDenotes, show (1 : ℕ) ≠ 0 by decide, ← hk_def, ← hc_def, hdec, OForm.isBounded, fListEnc, hr0]
            · simp [hp0] at hstep
          · simp only [h1] at hstep hdec
            set a := p.2.unpair.1
            set b := p.2.unpair.2
            by_cases hab : isBoundedTCode k a = true ∧ isBoundedTCode k b = true
            · simp only [hab.1, hab.2, Bool.and_self, ↓reduceIte, Prod.mk.injEq, true_and] at hstep
              rcases hstep with ⟨rfl, rfl⟩
              have ha := hab.1; have hb := hab.2
              unfold isBoundedTCode at ha hb
              cases hta : decT a with
              | none => simp [hta] at ha
              | some t₁ =>
                cases htb : decT b with
                | none => simp [htb] at hb
                | some t₂ =>
                  simp only [hta] at ha; simp only [htb] at hb
                  simp only [hta, htb] at hdec
                  simp only [stackDenotes, ↓reduceIte, Option.map_eq_some_iff] at hd'
                  obtain ⟨r1, hr1, rfl⟩ := hd'
                  obtain ⟨r0, hr0, rfl⟩ := hr1
                  have htae : encT t₁ = a := encT_decT hta
                  have htbe : encT t₂ = b := encT_decT htb
                  refine ⟨fListEnc k (.eq t₁ t₂) ++ r0, ?_, ?_⟩
                  · simp [stackDenotes, show (1 : ℕ) ≠ 0 by decide, ← hk_def, ← hc_def, hdec, OForm.isBounded, ha, hb, hr0]
                  · simp [hout, fListEnc, ← htae, ← htbe, tListEncCode_encT]
            · have hfalse : (isBoundedTCode k a && isBoundedTCode k b) = false := by
                cases hA : isBoundedTCode k a <;> cases hB : isBoundedTCode k b <;> simp_all
              simp [hfalse] at hstep
          · simp only [h1] at hstep hdec
            set a := p.2.unpair.1
            set b := p.2.unpair.2
            by_cases hab : isBoundedTCode k a = true ∧ isBoundedTCode k b = true
            · simp only [hab.1, hab.2, Bool.and_self, ↓reduceIte, Prod.mk.injEq, true_and] at hstep
              rcases hstep with ⟨rfl, rfl⟩
              have ha := hab.1; have hb := hab.2
              unfold isBoundedTCode at ha hb
              cases hta : decT a with
              | none => simp [hta] at ha
              | some t₁ =>
                cases htb : decT b with
                | none => simp [htb] at hb
                | some t₂ =>
                  simp only [hta] at ha; simp only [htb] at hb
                  simp only [hta, htb] at hdec
                  simp only [stackDenotes, ↓reduceIte, Option.map_eq_some_iff] at hd'
                  obtain ⟨r3, hr3, rfl⟩ := hd'
                  obtain ⟨r2, hr2, rfl⟩ := hr3
                  obtain ⟨r1, hr1, rfl⟩ := hr2
                  obtain ⟨r0, hr0, rfl⟩ := hr1
                  have htae : encT t₁ = a := encT_decT hta
                  have htbe : encT t₂ = b := encT_decT htb
                  refine ⟨fListEnc k (.le t₁ t₂) ++ r0, ?_, ?_⟩
                  · simp [stackDenotes, show (1 : ℕ) ≠ 0 by decide, ← hk_def, ← hc_def, hdec, OForm.isBounded, ha, hb, hr0]
                  · simp [hout, fListEnc, ← htae, ← htbe, tListEncCode_encT]
            · have hfalse : (isBoundedTCode k a && isBoundedTCode k b) = false := by
                cases hA : isBoundedTCode k a <;> cases hB : isBoundedTCode k b <;> simp_all
              simp [hfalse] at hstep
          · simp only [h1, Prod.mk.injEq, true_and] at hstep hdec
            rcases hstep with ⟨rfl, rfl⟩
            set a := p.2.unpair.1
            set b := p.2.unpair.2
            simp only [stackDenotes, ↓reduceIte, Option.map_eq_some_iff] at hd'
            obtain ⟨r1, hr1, rfl⟩ := hd'
            simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, Nat.unpair_pair] at hr1
            cases hfa : decF a with
            | none => simp [hfa] at hr1
            | some φ =>
              simp only [hfa] at hr1
              cases hfb : decF b with
              | none => simp [hfb] at hr1
              | some ψ =>
                simp only [hfb] at hr1
                cases hr0 : stackDenotes rest with
                | none => simp [hr0] at hr1
                | some r0 =>
                  simp only [hr0] at hr1
                  by_cases hψ : ψ.isBounded k = true
                  · simp only [hψ, ↓reduceIte] at hr1
                    by_cases hφ : φ.isBounded k = true
                    · simp only [hφ, ↓reduceIte, Option.some.injEq] at hr1
                      subst hr1
                      refine ⟨fListEnc k (.imp φ ψ) ++ r0, ?_, ?_⟩
                      · simp [stackDenotes, show (1 : ℕ) ≠ 0 by decide, ← hk_def, ← hc_def, hdec, hfa, hfb, OForm.isBounded, hφ, hψ, hr0]
                      · simp [hout, fListEnc, List.append_assoc]
                    · simp [hφ] at hr1
                  · simp [hψ] at hr1
          · simp only [h1] at hstep hdec
            set m := p.2.unpair.1
            set body := p.2.unpair.2
            by_cases hmk : m = k
            · simp only [hmk, ↓reduceIte, Prod.mk.injEq, true_and] at hstep
              rcases hstep with ⟨rfl, rfl⟩
              simp only [stackDenotes, ↓reduceIte, Option.map_eq_some_iff] at hd'
              obtain ⟨r1, hr1, rfl⟩ := hd'
              simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, Nat.unpair_pair] at hr1
              cases hfb : decF body with
              | none => simp [hfb] at hr1
              | some φ =>
                simp only [hfb] at hr1
                cases hr0 : stackDenotes rest with
                | none => simp [hr0] at hr1
                | some r0 =>
                  simp only [hr0] at hr1
                  by_cases hφ : φ.isBounded (k + 1) = true
                  · simp only [hφ, ↓reduceIte, Option.some.injEq] at hr1
                    subst hr1
                    refine ⟨fListEnc k (.all m φ) ++ r0, ?_, ?_⟩
                    · simp [stackDenotes, show (1 : ℕ) ≠ 0 by decide, ← hk_def, ← hc_def, hdec, hfb, OForm.isBounded, hmk, hφ, hr0]
                    · simp [hout, fListEnc]
                  · simp [hφ] at hr1
            · simp [hmk] at hstep
          · simp [h1] at hstep
      · simp [ht0, ht1] at hstep

lemma encStep_iter_back : ∀ (N : ℕ) (stack : List (ℕ × ℕ)) (revOut outFinal : List ℕ),
    encStep^[N] ((true, stack), revOut) = ((true, []), outFinal) →
    ∃ r : List ℕ, stackDenotes stack = some r ∧ outFinal = r.reverse ++ revOut
  | 0, stack, revOut, outFinal, h => by
    simp only [Function.iterate_zero, id_eq, Prod.mk.injEq, true_and] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨[], rfl, rfl⟩
  | N + 1, stack, revOut, outFinal, h => by
    rw [Function.iterate_succ_apply] at h
    cases h1 : encStep ((true, stack), revOut) with
    | mk p revOut' =>
      rcases p with ⟨ok', stack'⟩
      rw [h1] at h
      cases ok' with
      | false =>
        have hfalse : ∀ m, encStep^[m] ((false, stack'), revOut') = ((false, stack'), revOut') := by
          intro m
          induction m with
          | zero => rfl
          | succ m ih => rw [Function.iterate_succ_apply', ih]; rfl
        rw [hfalse] at h
        simp at h
      | true =>
        obtain ⟨r', hd', hout⟩ := encStep_iter_back N stack' revOut' outFinal h
        exact encStep_back h1 r' hd' hout

lemma encodeIfBounded_eq_some_iff (c n : ℕ) :
    encodeIfBounded c = some n ↔
      ∃ φ : OForm, encF φ = c ∧ φ.isBounded 0 = true ∧ encode (fListEnc 0 φ) = n := by
  constructor
  · intro h
    unfold encodeIfBounded at h
    set res := encStep^[5 * c + 5] ((true, [(1, Nat.pair 0 c)]), []) with hres
    cases hok : res.1.1 with
    | false => simp [hok] at h
    | true =>
      cases hst : res.1.2 with
      | cons _ _ => simp [hok, hst] at h
      | nil =>
        simp only [hok, hst, List.isEmpty_nil, Bool.and_self, ↓reduceIte, Option.some.injEq] at h
        have hres' : encStep^[5 * c + 5] ((true, [(1, Nat.pair 0 c)]), []) = ((true, []), res.2) := by
          rw [← hres]; exact Prod.ext (Prod.ext hok hst) rfl
        obtain ⟨r, hr, hout⟩ := encStep_iter_back _ _ _ _ hres'
        simp only [stackDenotes, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, Nat.unpair_pair] at hr
        cases hdec : decF c with
        | none => simp [hdec] at hr
        | some φ =>
          simp only [hdec] at hr
          by_cases hbd : φ.isBounded 0 = true
          · simp only [hbd, ↓reduceIte, Option.some.injEq, List.append_nil] at hr
            subst hr
            refine ⟨φ, encF_decF hdec, hbd, ?_⟩
            rw [← h, hout, List.append_nil, List.reverse_reverse]
          · simp [hbd] at hr
  · rintro ⟨φ, rfl, hbd, rfl⟩
    exact encodeIfBounded_encF φ hbd

def mkBotCode : ℕ := Nat.pair 0 0 + 1
def mkEqCode (a b : ℕ) : ℕ := Nat.pair 1 (Nat.pair a b) + 1
def mkLeCode (a b : ℕ) : ℕ := Nat.pair 2 (Nat.pair a b) + 1
def mkImpCode (a b : ℕ) : ℕ := Nat.pair 3 (Nat.pair a b) + 1
def mkNegCode (a : ℕ) : ℕ := Nat.pair 4 a + 1
def mkExpCode (a : ℕ) : ℕ := Nat.pair 5 a + 1
def mkAddCode (a b : ℕ) : ℕ := Nat.pair 6 (Nat.pair a b) + 1
def mkMulCode (a b : ℕ) : ℕ := Nat.pair 7 (Nat.pair a b) + 1

def listContains {α : Type*} [BEq α] (l : List α) (x : α) : Bool :=
  l.any (fun y => y == x)

lemma listContains_iff {α : Type*} [BEq α] [LawfulBEq α] (l : List α) (x : α) :
    listContains l x = true ↔ x ∈ l := by
  unfold listContains
  simp only [List.any_eq_true, beq_iff_eq]
  exact ⟨fun ⟨y, hy, h⟩ => h ▸ hy, fun h => ⟨x, h, rfl⟩⟩

def validStep (prev : List (List ℕ × List ℕ)) (step : (List ℕ × List ℕ) × ℕ) : Bool :=
  let Γ := step.1.1
  let Δ := step.1.2
  let t := step.2
  let pt := (t - 1).unpair
  (Γ.all isValidFCode) && (Δ.all isValidFCode) && (isValidTCode t) &&
  (

    Γ.any (fun c => listContains Δ c) ||

    listContains Γ mkBotCode ||

    Γ.any (fun c =>
      let p := (c - 1).unpair
      (p.1 == 3) &&
      listContains prev (Γ, p.2.unpair.1 :: Δ) &&
      listContains prev (p.2.unpair.2 :: Γ, Δ)) ||

    Δ.any (fun c =>
      let p := (c - 1).unpair
      (p.1 == 3) &&
      listContains prev (p.2.unpair.1 :: Γ, p.2.unpair.2 :: Δ)) ||

    (noBVarTCode t &&
      Γ.any (fun c =>
        let p := (c - 1).unpair
        (p.1 == 4) &&
        listContains prev (substBFCode (p.2.unpair.1, t) p.2.unpair.2 :: Γ, Δ))) ||

    ((pt.1 == 0) &&
      !(Γ.any (fun c => hasFVarFCode pt.2 c)) &&
      !(Δ.any (fun c => hasFVarFCode pt.2 c)) &&
      Δ.any (fun c =>
        let p := (c - 1).unpair
        (p.1 == 4) &&
        listContains prev (Γ, substBFCode (p.2.unpair.1, t) p.2.unpair.2 :: Δ))) ||

    (noBVarTCode t && listContains prev (mkEqCode t t :: Γ, Δ)) ||

    Γ.any (fun c =>
      let p := (c - 1).unpair
      (p.1 == 1) && listContains prev (mkEqCode p.2.unpair.2 p.2.unpair.1 :: Γ, Δ)) ||

    Γ.any (fun c₁ =>
      let p₁ := (c₁ - 1).unpair
      (p₁.1 == 1) &&
      Γ.any (fun c₂ =>
        let p₂ := (c₂ - 1).unpair
        (p₂.1 == 1) && (p₁.2.unpair.2 == p₂.2.unpair.1) &&
        listContains prev (mkEqCode p₁.2.unpair.1 p₂.2.unpair.2 :: Γ, Δ))) ||

    Γ.any (fun c =>
      let p := (c - 1).unpair
      (p.1 == 1) &&
      listContains prev (mkEqCode (mkNegCode p.2.unpair.1) (mkNegCode p.2.unpair.2) :: Γ, Δ)) ||

    Γ.any (fun c =>
      let p := (c - 1).unpair
      (p.1 == 1) &&
      listContains prev (mkEqCode (mkExpCode p.2.unpair.1) (mkExpCode p.2.unpair.2) :: Γ, Δ)) ||

    Γ.any (fun c₁ =>
      let p₁ := (c₁ - 1).unpair
      (p₁.1 == 1) &&
      Γ.any (fun c₂ =>
        let p₂ := (c₂ - 1).unpair
        (p₂.1 == 1) &&
        listContains prev
          (mkEqCode (mkAddCode p₁.2.unpair.1 p₂.2.unpair.1)
                    (mkAddCode p₁.2.unpair.2 p₂.2.unpair.2) :: Γ, Δ))) ||

    Γ.any (fun c₁ =>
      let p₁ := (c₁ - 1).unpair
      (p₁.1 == 1) &&
      Γ.any (fun c₂ =>
        let p₂ := (c₂ - 1).unpair
        (p₂.1 == 1) &&
        listContains prev
          (mkEqCode (mkMulCode p₁.2.unpair.1 p₂.2.unpair.1)
                    (mkMulCode p₁.2.unpair.2 p₂.2.unpair.2) :: Γ, Δ))) ||

    Γ.any (fun c₁ =>
      let p₁ := (c₁ - 1).unpair
      (p₁.1 == 1) &&
      Γ.any (fun c₂ =>
        let p₂ := (c₂ - 1).unpair
        (p₂.1 == 1) &&
        listContains Γ (mkLeCode p₁.2.unpair.1 p₂.2.unpair.1) &&
        listContains prev (mkLeCode p₁.2.unpair.2 p₂.2.unpair.2 :: Γ, Δ)))
  )

def validTraceAux (prev : List (List ℕ × List ℕ)) :
    List ((List ℕ × List ℕ) × ℕ) → Bool
  | [] => true
  | st :: rest => validStep prev st && validTraceAux (st.1 :: prev) rest

def validTrace (tr : List ((List ℕ × List ℕ) × ℕ)) : Bool :=
  validTraceAux [] tr

lemma validStep_mono {prev prev' : List (List ℕ × List ℕ)}
    (hsub : ∀ x ∈ prev, x ∈ prev') (st : (List ℕ × List ℕ) × ℕ)
    (hv : validStep prev st = true) : validStep prev' st = true := by
  have hlc : ∀ x, listContains prev x = true → listContains prev' x = true := by
    intro x hx
    rw [listContains_iff] at hx ⊢
    exact hsub x hx
  unfold validStep at hv ⊢
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, listContains_iff] at hv ⊢
  refine ⟨hv.1, ?_⟩
  rcases hv.2 with
    (((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · left; left; left; left; left; left; left; left; left; left; left; left; left; exact h
  · left; left; left; left; left; left; left; left; left; left; left; left; right; exact h
  · left; left; left; left; left; left; left; left; left; left; left; right
    rcases h with ⟨c, hc, ⟨hp, h1⟩, h2⟩
    exact ⟨c, hc, ⟨hp, hsub _ h1⟩, hsub _ h2⟩
  · left; left; left; left; left; left; left; left; left; left; right
    rcases h with ⟨c, hc, hp, h1⟩
    exact ⟨c, hc, hp, hsub _ h1⟩
  · left; left; left; left; left; left; left; left; left; right
    rcases h with ⟨ht, c, hc, hp, h1⟩
    exact ⟨ht, c, hc, hp, hsub _ h1⟩
  · left; left; left; left; left; left; left; left; right
    rcases h with ⟨h1, c, hc, hp, h2⟩
    exact ⟨h1, c, hc, hp, hsub _ h2⟩
  · left; left; left; left; left; left; left; right
    exact ⟨h.1, hsub _ h.2⟩
  · left; left; left; left; left; left; right
    rcases h with ⟨c, hc, hp, h1⟩
    exact ⟨c, hc, hp, hsub _ h1⟩
  · left; left; left; left; left; right
    rcases h with ⟨c₁, hc₁, hp₁, c₂, hc₂, ⟨hp₂, heq⟩, h1⟩
    exact ⟨c₁, hc₁, hp₁, c₂, hc₂, ⟨hp₂, heq⟩, hsub _ h1⟩
  · left; left; left; left; right
    rcases h with ⟨c, hc, hp, h1⟩
    exact ⟨c, hc, hp, hsub _ h1⟩
  · left; left; left; right
    rcases h with ⟨c, hc, hp, h1⟩
    exact ⟨c, hc, hp, hsub _ h1⟩
  · left; left; right
    rcases h with ⟨c₁, hc₁, hp₁, c₂, hc₂, hp₂, h1⟩
    exact ⟨c₁, hc₁, hp₁, c₂, hc₂, hp₂, hsub _ h1⟩
  · left; right
    rcases h with ⟨c₁, hc₁, hp₁, c₂, hc₂, hp₂, h1⟩
    exact ⟨c₁, hc₁, hp₁, c₂, hc₂, hp₂, hsub _ h1⟩
  · right
    rcases h with ⟨c₁, hc₁, hp₁, c₂, hc₂, ⟨hp₂, hle⟩, h1⟩
    exact ⟨c₁, hc₁, hp₁, c₂, hc₂, ⟨hp₂, hle⟩, hsub _ h1⟩

lemma validTraceAux_mono {prev prev' : List (List ℕ × List ℕ)}
    (hsub : ∀ x ∈ prev, x ∈ prev') (tr : List ((List ℕ × List ℕ) × ℕ))
    (hv : validTraceAux prev tr = true) : validTraceAux prev' tr = true := by
  induction tr generalizing prev prev' with
  | nil => rfl
  | cons st rest ih =>
    simp only [validTraceAux, Bool.and_eq_true] at hv ⊢
    refine ⟨validStep_mono hsub st hv.1, ih (fun x hx => ?_) hv.2⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (hsub x hx')

lemma validTraceAux_append (prev : List (List ℕ × List ℕ))
    (tr₁ tr₂ : List ((List ℕ × List ℕ) × ℕ))
    (h1 : validTraceAux prev tr₁ = true) (h2 : validTraceAux prev tr₂ = true) :
    validTraceAux prev (tr₁ ++ tr₂) = true := by
  induction tr₁ generalizing prev with
  | nil => exact h2
  | cons st rest ih =>
    simp only [List.cons_append, validTraceAux, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, ih _ h1.2 (validTraceAux_mono (fun x hx => List.mem_cons_of_mem _ hx) tr₂ h2)⟩

lemma validTraceAux_concat_step (tr : List ((List ℕ × List ℕ) × ℕ))
    (st : (List ℕ × List ℕ) × ℕ)
    (htr : validTrace tr = true)
    (hst : validStep (tr.map Prod.fst) st = true) :
    validTrace (tr ++ [st]) = true := by
  suffices ∀ prev, validTraceAux prev tr = true →
      validStep (tr.map Prod.fst ++ prev) st = true →
      validTraceAux prev (tr ++ [st]) = true by
    exact this [] htr (by simpa using hst)
  clear htr hst
  induction tr with
  | nil =>
    intro prev _ h
    simpa [validTraceAux] using h
  | cons a rest ih =>
    intro prev h1 h2
    simp only [List.cons_append, validTraceAux, Bool.and_eq_true] at h1 ⊢
    refine ⟨h1.1, ih (a.1 :: prev) h1.2 ?_⟩
    exact validStep_mono (fun x hx => by
      simp only [List.map_cons, List.mem_append, List.mem_cons] at hx ⊢
      tauto) st h2

lemma seqProv_to_trace {Γ Δ : List OForm} (h : SeqProv Γ Δ) :
    ∃ tr : List ((List ℕ × List ℕ) × ℕ),
      validTrace tr = true ∧ (Γ.map encF, Δ.map encF) ∈ tr.map Prod.fst := by
  have hallF : ∀ l : List OForm, (l.map encF).all isValidFCode = true := by
    intro l
    simp [isValidFCode, decF_encF]
  have hvalT : ∀ t : OTerm, isValidTCode (encT t) = true := fun t => by
    simp [isValidTCode, decT_encT]
  induction h with
  | @ax Γ Δ φ h1 h2 =>
    refine ⟨[((Γ.map encF, Δ.map encF), encT .zero)], ?_, by simp⟩
    simp only [validTrace, validTraceAux, Bool.and_true]
    unfold validStep
    simp only [hallF, hvalT, Bool.and_self, Bool.true_and, Bool.or_eq_true, List.any_eq_true,
      listContains_iff]
    left; left; left; left; left; left; left; left; left; left; left; left; left
    exact ⟨encF φ, List.mem_map_of_mem h1, List.mem_map_of_mem h2⟩
  | @botL Γ Δ h1 =>
    refine ⟨[((Γ.map encF, Δ.map encF), encT .zero)], ?_, by simp⟩
    simp only [validTrace, validTraceAux, Bool.and_true]
    unfold validStep
    simp only [hallF, hvalT, Bool.and_self, Bool.true_and, Bool.or_eq_true, listContains_iff]
    left; left; left; left; left; left; left; left; left; left; left; left; right
    exact List.mem_map_of_mem h1
  | @impL Γ Δ φ ψ h1 _ _ ih1 ih2 =>
    obtain ⟨tr1, hv1, hm1⟩ := ih1
    obtain ⟨tr2, hv2, hm2⟩ := ih2
    let st := ((Γ.map encF, Δ.map encF), encT .zero)
    refine ⟨(tr1 ++ tr2) ++ [st], ?_, by simp [st]⟩
    apply validTraceAux_concat_step _ _ (validTraceAux_append [] tr1 tr2 hv1 hv2)
    unfold validStep
    simp only [st, hallF, hvalT, Bool.and_self, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true,
      List.any_eq_true, listContains_iff, List.map_append, List.mem_append]
    left; left; left; left; left; left; left; left; left; left; left; right
    refine ⟨encF (.imp φ ψ), List.mem_map_of_mem h1, ?_⟩
    simp only [encF, Nat.add_sub_cancel, Nat.unpair_pair, beq_self_eq_true, true_and]
    exact ⟨Or.inl (by simpa using hm1), Or.inr (by simpa using hm2)⟩
  | @impR Γ Δ φ ψ h1 _ ih =>
    obtain ⟨tr, hv, hm⟩ := ih
    let st := ((Γ.map encF, Δ.map encF), encT .zero)
    refine ⟨tr ++ [st], validTraceAux_concat_step tr st hv ?_, by simp [st]⟩
    unfold validStep
    simp only [st, hallF, hvalT, Bool.and_self, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true,
      List.any_eq_true, listContains_iff]
    left; left; left; left; left; left; left; left; left; left; right
    refine ⟨encF (.imp φ ψ), List.mem_map_of_mem h1, ?_⟩
    simp only [encF, Nat.add_sub_cancel, Nat.unpair_pair, beq_self_eq_true, true_and]
    simpa using hm
  | @allL Γ Δ k φ t h1 ht _ ih =>
    obtain ⟨tr, hv, hm⟩ := ih
    let st := ((Γ.map encF, Δ.map encF), encT t)
    refine ⟨tr ++ [st], validTraceAux_concat_step tr st hv ?_, by simp [st]⟩
    unfold validStep
    simp only [st, hallF, hvalT, Bool.and_self, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true,
      List.any_eq_true, listContains_iff]
    left; left; left; left; left; left; left; left; left; right
    refine ⟨by simp [noBVarTCode, decT_encT, ht], encF (.all k φ), List.mem_map_of_mem h1, ?_⟩
    simp only [encF, Nat.add_sub_cancel, Nat.unpair_pair, beq_self_eq_true]
    simpa [substBFCode, decF_encF, decT_encT] using hm
  | @allR Γ Δ k φ v h1 hfvΓ hfvΔ _ ih =>
    obtain ⟨tr, hv, hm⟩ := ih
    let st := ((Γ.map encF, Δ.map encF), encT (.fvar v))
    refine ⟨tr ++ [st], validTraceAux_concat_step tr st hv ?_, by simp [st]⟩
    unfold validStep
    simp only [st, hallF, hvalT, Bool.and_self, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true,
      List.any_eq_true, listContains_iff]
    left; left; left; left; left; left; left; left; right
    have hΓf : (Γ.map encF).any (fun c => hasFVarFCode v c) = false := by
      rw [Bool.eq_false_iff]; intro h; simp only [List.any_eq_true, List.mem_map] at h
      obtain ⟨_, ⟨ψ, hψ, rfl⟩, h2⟩ := h
      simp [hasFVarFCode, decF_encF, hfvΓ ψ hψ] at h2
    have hΔf : (Δ.map encF).any (fun c => hasFVarFCode v c) = false := by
      rw [Bool.eq_false_iff]; intro h; simp only [List.any_eq_true, List.mem_map] at h
      obtain ⟨_, ⟨ψ, hψ, rfl⟩, h2⟩ := h
      simp [hasFVarFCode, decF_encF, hfvΔ ψ hψ] at h2
    refine ⟨⟨⟨by simp [encT], by simp [encT, hΓf]⟩, by simp [encT, hΔf]⟩,
      encF (.all k φ), List.mem_map_of_mem h1, ?_⟩
    simp only [encF, Nat.add_sub_cancel, Nat.unpair_pair, beq_self_eq_true]
    simpa [substBFCode, decF_encF, decT_encT] using hm
  | @eqRefl Γ Δ t ht _ ih =>
    obtain ⟨tr, hv, hm⟩ := ih
    let st := ((Γ.map encF, Δ.map encF), encT t)
    refine ⟨tr ++ [st], validTraceAux_concat_step tr st hv ?_, by simp [st]⟩
    unfold validStep
    simp only [st, hallF, hvalT, Bool.and_self, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true,
      listContains_iff]
    left; left; left; left; left; left; left; right
    exact ⟨by simp [noBVarTCode, decT_encT, ht], by simpa [mkEqCode, encF] using hm⟩
  | @eqSymm Γ Δ t₁ t₂ h1 _ ih =>
    obtain ⟨tr, hv, hm⟩ := ih
    let st := ((Γ.map encF, Δ.map encF), encT .zero)
    refine ⟨tr ++ [st], validTraceAux_concat_step tr st hv ?_, by simp [st]⟩
    unfold validStep
    simp only [st, hallF, hvalT, Bool.and_self, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true,
      List.any_eq_true, listContains_iff]
    left; left; left; left; left; left; right
    refine ⟨encF (.eq t₁ t₂), List.mem_map_of_mem h1, ?_⟩
    simp only [encF, Nat.add_sub_cancel, Nat.unpair_pair, beq_self_eq_true, true_and]
    simpa [mkEqCode, encF] using hm
  | @eqTrans Γ Δ t₁ t₂ t₃ h1 h2 _ ih =>
    obtain ⟨tr, hv, hm⟩ := ih
    let st := ((Γ.map encF, Δ.map encF), encT .zero)
    refine ⟨tr ++ [st], validTraceAux_concat_step tr st hv ?_, by simp [st]⟩
    unfold validStep
    simp only [st, hallF, hvalT, Bool.and_self, Bool.true_and, Bool.or_eq_true, List.any_eq_true,
      Bool.and_eq_true, listContains_iff]
    left; left; left; left; left; right
    refine ⟨encF (.eq t₁ t₂), List.mem_map_of_mem h1, by simp [encF],
      encF (.eq t₂ t₃), List.mem_map_of_mem h2, ?_⟩
    simp only [encF, Nat.add_sub_cancel, Nat.unpair_pair, beq_self_eq_true,
      true_and]
    simpa [mkEqCode, encF] using hm
  | @congNeg Γ Δ t₁ t₂ h1 _ ih =>
    obtain ⟨tr, hv, hm⟩ := ih
    let st := ((Γ.map encF, Δ.map encF), encT .zero)
    refine ⟨tr ++ [st], validTraceAux_concat_step tr st hv ?_, by simp [st]⟩
    unfold validStep
    simp only [st, hallF, hvalT, Bool.and_self, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true,
      List.any_eq_true, listContains_iff]
    left; left; left; left; right
    refine ⟨encF (.eq t₁ t₂), List.mem_map_of_mem h1, ?_⟩
    simp only [encF, Nat.add_sub_cancel, Nat.unpair_pair, beq_self_eq_true, true_and]
    simpa [mkEqCode, mkNegCode, encF, encT] using hm
  | @congExp Γ Δ t₁ t₂ h1 _ ih =>
    obtain ⟨tr, hv, hm⟩ := ih
    let st := ((Γ.map encF, Δ.map encF), encT .zero)
    refine ⟨tr ++ [st], validTraceAux_concat_step tr st hv ?_, by simp [st]⟩
    unfold validStep
    simp only [st, hallF, hvalT, Bool.and_self, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true,
      List.any_eq_true, listContains_iff]
    left; left; left; right
    refine ⟨encF (.eq t₁ t₂), List.mem_map_of_mem h1, ?_⟩
    simp only [encF, Nat.add_sub_cancel, Nat.unpair_pair, beq_self_eq_true, true_and]
    simpa [mkEqCode, mkExpCode, encF, encT] using hm
  | @congAdd Γ Δ t₁ s₁ t₂ s₂ h1 h2 _ ih =>
    obtain ⟨tr, hv, hm⟩ := ih
    let st := ((Γ.map encF, Δ.map encF), encT .zero)
    refine ⟨tr ++ [st], validTraceAux_concat_step tr st hv ?_, by simp [st]⟩
    unfold validStep
    simp only [st, hallF, hvalT, Bool.and_self, Bool.true_and, Bool.or_eq_true, List.any_eq_true,
      Bool.and_eq_true, listContains_iff]
    left; left; right
    refine ⟨encF (.eq t₁ s₁), List.mem_map_of_mem h1, by simp [encF],
      encF (.eq t₂ s₂), List.mem_map_of_mem h2, by simp [encF], ?_⟩
    simp only [encF, Nat.add_sub_cancel, Nat.unpair_pair]
    simpa [mkEqCode, mkAddCode, encF, encT] using hm
  | @congMul Γ Δ t₁ s₁ t₂ s₂ h1 h2 _ ih =>
    obtain ⟨tr, hv, hm⟩ := ih
    let st := ((Γ.map encF, Δ.map encF), encT .zero)
    refine ⟨tr ++ [st], validTraceAux_concat_step tr st hv ?_, by simp [st]⟩
    unfold validStep
    simp only [st, hallF, hvalT, Bool.and_self, Bool.true_and, Bool.or_eq_true, List.any_eq_true,
      Bool.and_eq_true, listContains_iff]
    left; right
    refine ⟨encF (.eq t₁ s₁), List.mem_map_of_mem h1, by simp [encF],
      encF (.eq t₂ s₂), List.mem_map_of_mem h2, by simp [encF], ?_⟩
    simp only [encF, Nat.add_sub_cancel, Nat.unpair_pair]
    simpa [mkEqCode, mkMulCode, encF, encT] using hm
  | @congLe Γ Δ t₁ s₁ t₂ s₂ h1 h2 h3 _ ih =>
    obtain ⟨tr, hv, hm⟩ := ih
    let st := ((Γ.map encF, Δ.map encF), encT .zero)
    refine ⟨tr ++ [st], validTraceAux_concat_step tr st hv ?_, by simp [st]⟩
    unfold validStep
    simp only [st, hallF, hvalT, Bool.and_self, Bool.true_and, Bool.or_eq_true, List.any_eq_true,
      Bool.and_eq_true, listContains_iff]
    right
    refine ⟨encF (.eq t₁ s₁), List.mem_map_of_mem h1, by simp [encF],
      encF (.eq t₂ s₂), List.mem_map_of_mem h2,
      ⟨by simp [encF], by
        simp only [encF, Nat.add_sub_cancel, Nat.unpair_pair]
        exact List.mem_map_of_mem h3⟩, ?_⟩
    simp only [encF, Nat.add_sub_cancel, Nat.unpair_pair]
    simpa [mkLeCode, encF] using hm

lemma list_of_all_validF {cs : List ℕ} (h : cs.all isValidFCode = true) :
    ∃ l : List OForm, l.map encF = cs := by
  induction cs with
  | nil => exact ⟨[], rfl⟩
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨φ, hφ⟩ := Option.isSome_iff_exists.mp h.1
    obtain ⟨l, hl⟩ := ih h.2
    exact ⟨φ :: l, by simp [encF_decF hφ, hl]⟩

lemma validStep_sound {prev : List (List ℕ × List ℕ)}
    (hprev : ∀ p ∈ prev, ∀ Γ Δ : List OForm, p = (Γ.map encF, Δ.map encF) → SeqProv Γ Δ)
    {st : (List ℕ × List ℕ) × ℕ} (hv : validStep prev st = true) :
    ∀ Γ Δ : List OForm, st.1 = (Γ.map encF, Δ.map encF) → SeqProv Γ Δ := by
  intro Γ Δ heq
  rcases st with ⟨⟨Γc, Δc⟩, tc⟩
  simp only at heq
  rcases heq with ⟨rfl, rfl⟩
  unfold validStep at hv
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, listContains_iff] at hv
  obtain ⟨⟨⟨-, -⟩, htc⟩, hdisj⟩ := hv
  obtain ⟨t, htdec⟩ := Option.isSome_iff_exists.mp htc
  have htenc : encT t = tc := encT_decT htdec
  subst htenc
  have hmemF : ∀ {l : List OForm} {c : ℕ}, c ∈ l.map encF → ∃ φ ∈ l, encF φ = c := by
    intro l c hc
    obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hc
    exact ⟨φ, hφ, rfl⟩
  rcases hdisj with
    (((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · obtain ⟨c, hc1, hc2⟩ := h
    obtain ⟨φ, hφ1, rfl⟩ := hmemF hc1
    obtain ⟨ψ, hψ2, heq⟩ := hmemF hc2
    cases encF_injective heq
    exact SeqProv.ax hφ1 hψ2
  · obtain ⟨φ, hφ, heq⟩ := hmemF h
    have : φ = .bot := encF_injective heq
    subst this
    exact SeqProv.botL hφ
  · obtain ⟨c, hc, ⟨htag, h1⟩, h2⟩ := h
    obtain ⟨χ, hχ, rfl⟩ := hmemF hc
    cases χ with
    | imp φ ψ =>
      simp only [encF, Nat.add_sub_cancel, Nat.unpair_pair] at h1 h2
      exact SeqProv.impL hχ
        (hprev _ h1 Γ (φ :: Δ) (by simp))
        (hprev _ h2 (ψ :: Γ) Δ (by simp))
    | bot | eq _ _ | le _ _ | all _ _ => simp [encF] at htag
  · obtain ⟨c, hc, htag, h1⟩ := h
    obtain ⟨χ, hχ, rfl⟩ := hmemF hc
    cases χ with
    | imp φ ψ =>
      simp only [encF, Nat.add_sub_cancel, Nat.unpair_pair] at h1
      exact SeqProv.impR hχ (hprev _ h1 (φ :: Γ) (ψ :: Δ) (by simp))
    | bot | eq _ _ | le _ _ | all _ _ => simp [encF] at htag
  · obtain ⟨htnb, c, hc, htag, h1⟩ := h
    have ht' : t.noBVar = true := by simpa [noBVarTCode, decT_encT] using htnb
    obtain ⟨χ, hχ, rfl⟩ := hmemF hc
    cases χ with
    | all k φ =>
      simp only [encF, Nat.add_sub_cancel, Nat.unpair_pair, substBFCode, decF_encF, decT_encT] at h1
      exact SeqProv.allL hχ ht' (hprev _ h1 (φ.substB k t :: Γ) Δ (by simp))
    | bot | eq _ _ | le _ _ | imp _ _ => simp [encF] at htag
  · obtain ⟨⟨⟨ht0, hfv1⟩, hfv2⟩, c, hc, htag, h1⟩ := h
    cases t with
    | fvar v =>
      simp only [encT, Nat.add_sub_cancel, Nat.unpair_pair] at hfv1 hfv2
      have hΓfv : ∀ ψ ∈ Γ, ψ.hasFVar v = false := by
        intro ψ hψ
        by_contra hne
        have htrue : ψ.hasFVar v = true := by cases h' : ψ.hasFVar v <;> simp_all
        have hany : (Γ.map encF).any (fun c => hasFVarFCode v c) = true := by
          rw [List.any_eq_true]
          exact ⟨encF ψ, List.mem_map_of_mem hψ, by simp [hasFVarFCode, decF_encF, htrue]⟩
        simp [hany] at hfv1
      have hΔfv : ∀ ψ ∈ Δ, ψ.hasFVar v = false := by
        intro ψ hψ
        by_contra hne
        have htrue : ψ.hasFVar v = true := by cases h' : ψ.hasFVar v <;> simp_all
        have hany : (Δ.map encF).any (fun c => hasFVarFCode v c) = true := by
          rw [List.any_eq_true]
          exact ⟨encF ψ, List.mem_map_of_mem hψ, by simp [hasFVarFCode, decF_encF, htrue]⟩
        simp [hany] at hfv2
      obtain ⟨χ, hχ, rfl⟩ := hmemF hc
      cases χ with
      | all k φ =>
        simp only [encF, Nat.add_sub_cancel, Nat.unpair_pair, substBFCode, decF_encF,
          decT_encT] at h1
        exact SeqProv.allR hχ hΓfv hΔfv (hprev _ h1 Γ (φ.substB k (.fvar v) :: Δ) (by simp))
      | bot | eq _ _ | le _ _ | imp _ _ => simp [encF] at htag
    | bvar _ | zero | one | neg _ | exp _ | add _ _ | mul _ _ => simp [encT] at ht0
  · obtain ⟨htnb, h1⟩ := h
    have ht' : t.noBVar = true := by simpa [noBVarTCode, decT_encT] using htnb
    exact SeqProv.eqRefl ht' (hprev _ h1 (.eq t t :: Γ) Δ (by simp [mkEqCode, encF]))
  · obtain ⟨c, hc, htag, h1⟩ := h
    obtain ⟨χ, hχ, rfl⟩ := hmemF hc
    cases χ with
    | eq t₁ t₂ =>
      simp only [encF, Nat.add_sub_cancel, Nat.unpair_pair] at h1
      exact SeqProv.eqSymm hχ (hprev _ h1 (.eq t₂ t₁ :: Γ) Δ (by simp [mkEqCode, encF]))
    | bot | le _ _ | imp _ _ | all _ _ => simp [encF] at htag
  · obtain ⟨c₁, hc₁, htag₁, c₂, hc₂, ⟨htag₂, hmid⟩, h1⟩ := h
    obtain ⟨χ₁, hχ₁, rfl⟩ := hmemF hc₁
    obtain ⟨χ₂, hχ₂, rfl⟩ := hmemF hc₂
    cases χ₁ with
    | eq t₁ t₂ =>
      cases χ₂ with
      | eq t₂' t₃ =>
        simp only [encF, Nat.add_sub_cancel, Nat.unpair_pair, beq_iff_eq] at hmid h1
        have heqt : t₂ = t₂' := encT_injective hmid
        subst heqt
        exact SeqProv.eqTrans hχ₁ hχ₂ (hprev _ h1 (.eq t₁ t₃ :: Γ) Δ (by simp [mkEqCode, encF]))
      | bot | le _ _ | imp _ _ | all _ _ => simp [encF] at htag₂
    | bot | le _ _ | imp _ _ | all _ _ => simp [encF] at htag₁
  · obtain ⟨c, hc, htag, h1⟩ := h
    obtain ⟨χ, hχ, rfl⟩ := hmemF hc
    cases χ with
    | eq t₁ t₂ =>
      simp only [encF, Nat.add_sub_cancel, Nat.unpair_pair] at h1
      exact SeqProv.congNeg hχ
        (hprev _ h1 (.eq (.neg t₁) (.neg t₂) :: Γ) Δ (by simp [mkEqCode, mkNegCode, encF, encT]))
    | bot | le _ _ | imp _ _ | all _ _ => simp [encF] at htag
  · obtain ⟨c, hc, htag, h1⟩ := h
    obtain ⟨χ, hχ, rfl⟩ := hmemF hc
    cases χ with
    | eq t₁ t₂ =>
      simp only [encF, Nat.add_sub_cancel, Nat.unpair_pair] at h1
      exact SeqProv.congExp hχ
        (hprev _ h1 (.eq (.exp t₁) (.exp t₂) :: Γ) Δ (by simp [mkEqCode, mkExpCode, encF, encT]))
    | bot | le _ _ | imp _ _ | all _ _ => simp [encF] at htag
  · obtain ⟨c₁, hc₁, htag₁, c₂, hc₂, htag₂, h1⟩ := h
    obtain ⟨χ₁, hχ₁, rfl⟩ := hmemF hc₁
    obtain ⟨χ₂, hχ₂, rfl⟩ := hmemF hc₂
    cases χ₁ with
    | eq t₁ s₁ =>
      cases χ₂ with
      | eq t₂ s₂ =>
        simp only [encF, Nat.add_sub_cancel, Nat.unpair_pair] at h1
        exact SeqProv.congAdd hχ₁ hχ₂
          (hprev _ h1 (.eq (.add t₁ t₂) (.add s₁ s₂) :: Γ) Δ
            (by simp [mkEqCode, mkAddCode, encF, encT]))
      | bot | le _ _ | imp _ _ | all _ _ => simp [encF] at htag₂
    | bot | le _ _ | imp _ _ | all _ _ => simp [encF] at htag₁
  · obtain ⟨c₁, hc₁, htag₁, c₂, hc₂, htag₂, h1⟩ := h
    obtain ⟨χ₁, hχ₁, rfl⟩ := hmemF hc₁
    obtain ⟨χ₂, hχ₂, rfl⟩ := hmemF hc₂
    cases χ₁ with
    | eq t₁ s₁ =>
      cases χ₂ with
      | eq t₂ s₂ =>
        simp only [encF, Nat.add_sub_cancel, Nat.unpair_pair] at h1
        exact SeqProv.congMul hχ₁ hχ₂
          (hprev _ h1 (.eq (.mul t₁ t₂) (.mul s₁ s₂) :: Γ) Δ
            (by simp [mkEqCode, mkMulCode, encF, encT]))
      | bot | le _ _ | imp _ _ | all _ _ => simp [encF] at htag₂
    | bot | le _ _ | imp _ _ | all _ _ => simp [encF] at htag₁
  · obtain ⟨c₁, hc₁, htag₁, c₂, hc₂, ⟨htag₂, hle⟩, h1⟩ := h
    obtain ⟨χ₁, hχ₁, rfl⟩ := hmemF hc₁
    obtain ⟨χ₂, hχ₂, rfl⟩ := hmemF hc₂
    cases χ₁ with
    | eq t₁ s₁ =>
      cases χ₂ with
      | eq t₂ s₂ =>
        simp only [encF, Nat.add_sub_cancel, Nat.unpair_pair] at hle h1
        obtain ⟨χ₃, hχ₃, heq3⟩ := hmemF hle
        have hχ3eq : χ₃ = .le t₁ t₂ := encF_injective heq3
        subst hχ3eq
        exact SeqProv.congLe hχ₁ hχ₂ hχ₃
          (hprev _ h1 (.le s₁ s₂ :: Γ) Δ (by simp [mkLeCode, encF]))
      | bot | le _ _ | imp _ _ | all _ _ => simp [encF] at htag₂
    | bot | le _ _ | imp _ _ | all _ _ => simp [encF] at htag₁

lemma validTrace_sound {tr : List ((List ℕ × List ℕ) × ℕ)} (htr : validTrace tr = true) :
    ∀ p ∈ tr.map Prod.fst, ∀ Γ Δ : List OForm, p = (Γ.map encF, Δ.map encF) → SeqProv Γ Δ := by
  suffices ∀ prev,
      (∀ p ∈ prev, ∀ Γ Δ : List OForm, p = (Γ.map encF, Δ.map encF) → SeqProv Γ Δ) →
      validTraceAux prev tr = true →
      ∀ p ∈ tr.map Prod.fst, ∀ Γ Δ : List OForm, p = (Γ.map encF, Δ.map encF) → SeqProv Γ Δ by
    exact this [] (fun _ h => by simp at h) htr
  clear htr
  induction tr with
  | nil => intro _ _ _ _ h; simp at h
  | cons st rest ih =>
    intro prev hprev hv p hp Γ Δ heq
    simp only [validTraceAux, Bool.and_eq_true] at hv
    simp only [List.map_cons, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact validStep_sound hprev hv.1 Γ Δ heq
    · refine ih (st.1 :: prev) (fun q hq => ?_) hv.2 p hp' Γ Δ heq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact validStep_sound hprev hv.1
      · exact hprev q hq'

end OMA.TarskiH3
end
