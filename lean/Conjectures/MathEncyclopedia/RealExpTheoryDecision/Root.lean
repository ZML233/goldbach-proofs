import Mathlib
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.Parser
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.Search

/- SPDX-License-Identifier: Apache-2.0
Adapted from Evan Sinclair Smith's formalization with OpenAI Codex.
https://github.com/evnsnclr/tarski-exponential/tree/1c54b50c1ae46677805bd24dca0f8018a317d6cc
Changes for v4.36.0 and Goldbach include regrouping modules, imports,
visibility, API updates, and explicit proofs and instances.
See Reduction for attribution and the Apache 2.0 license link.
-/

-- Scheme.lean
section
open FirstOrder FirstOrder.Language OMA.TarskiH3

namespace TarskiDC

def ex (k : ℕ) (a : OForm) : OForm := .imp (.all k (.imp a .bot)) .bot
def both (a b : OForm) : OForm := .imp (.imp a (.imp b .bot)) .bot

def trim (d : ℕ) (p : OForm) : OForm :=
  (p.substB d .zero).substB (d+1) .zero

def upper (d : ℕ) (a : OForm) (i : ℕ) : OForm :=
  .all (d+2) (.imp a (.le (.bvar (d+2)) (.bvar i)))

def body (d : ℕ) (p : OForm) : OForm :=
  let a := trim d p
  let u := upper d a
  .imp (ex d (ex (d+1) (ex (d+2) a)))
    (.imp (ex d (ex (d+1) (u d)))
      (ex d (.all (d+1) (both (u d) (.imp (u (d+1)) (.le (.bvar d) (.bvar (d+1))))))))

theorem term_zero (k n : ℕ) (hk : k < n) (t : OTerm) :
    (t.substB k .zero).isBounded n = t.isBounded n := by
  induction t with
  | bvar j =>
    by_cases h : j = k
    · simp [h, OTerm.substB, OTerm.isBounded, hk]
    · simp [h, OTerm.substB, OTerm.isBounded]
  | fvar _ | zero | one => rfl
  | neg t ih | exp t ih => exact ih
  | add a b ih jh | mul a b ih jh => simp [OTerm.substB, OTerm.isBounded, ih, jh]

theorem form_zero (k n : ℕ) (hk : k < n) (p : OForm) :
    (p.substB k .zero).isBounded n = p.isBounded n := by
  induction p generalizing n with
  | bot => rfl
  | eq _ _ | le _ _ => simp [OForm.substB, OForm.isBounded, term_zero k n hk]
  | imp a b ih jh => simp [OForm.substB, OForm.isBounded, ih n hk, jh n hk]
  | all i a ih =>
    simp only [OForm.substB]
    split
    · rfl
    · simp [OForm.isBounded, ih (n+1) (by omega)]

theorem body_bound (d : ℕ) (p : OForm) :
    (body d p).isBounded d = p.isBounded (d+3) := by
  have htrim : (trim d p).isBounded (d+3) = p.isBounded (d+3) :=
    (form_zero (d+1) (d+3) (by omega) _).trans (form_zero d (d+3) (by omega) _)
  simp [body, ex, both, upper, OForm.isBounded, OTerm.isBounded, htrim]
  intro h; exact ⟨⟨h, by omega⟩, h⟩

def ax (d : ℕ) (p : OForm) (hp : p.isBounded (d+3) = true) : L.Sentence :=
  (toBF (body d p) ((body_bound d p).trans hp)).alls

def scheme : L.Theory := {φ | ∃ d p hp, ax d p hp = φ}

section Semantics

variable {M : Type*} [L.Structure M]

theorem realize_ex (ρ σ : ℕ → M) (k : ℕ) (p : OForm) :
    (ex k p).Realize M ρ σ ↔ ∃ x : M, p.Realize M ρ (Function.update σ k x) := by
  classical
  simp [ex, OForm.Realize]

theorem realize_both (ρ σ : ℕ → M) (a b : OForm) :
    (both a b).Realize M ρ σ ↔ a.Realize M ρ σ ∧ b.Realize M ρ σ := by
  classical
  simp only [both, OForm.Realize]
  tauto

def leR (a b : M) : Prop := Structure.RelMap (L := L) rLe ![a,b]
def zeroR (M : Type*) [L.Structure M] : M := Structure.funMap (L := L) fZero Fin.elim0

def SupProperty (P : M → Prop) : Prop :=
  (∃ x, P x) → (∃ y, ∀ x, P x → leR x y) →
  ∃ y, ∀ z, (∀ x, P x → leR x y) ∧ ((∀ x, P x → leR x z) → leR y z)

open Function in
def fiber (d : ℕ) (p : OForm) (ρ σ : ℕ → M) (x : M) : Prop :=
  p.Realize M ρ (update (update (update σ d (zeroR M)) (d+1) (zeroR M)) (d+2) x)

open Function in
theorem realize_trim (ρ σ : ℕ → M) (d : ℕ) (p : OForm) (y z x : M) :
    (trim d p).Realize M ρ (update (update (update σ d y) (d+1) z) (d+2) x) ↔
    fiber d p ρ σ x := by
  unfold trim fiber
  rw [OForm.realize_substB _ _ (show OTerm.zero.noBVar = true by rfl),
      OForm.realize_substB _ _ (show OTerm.zero.noBVar = true by rfl)]
  have h1 : d+1 ≠ d+2 := by omega
  have h2 : d ≠ d+2 := by omega
  have h3 : d ≠ d+1 := by omega
  simp only [OTerm.eval, zeroR]
  rw [update_comm h1.symm, update_idem, update_comm h2.symm, update_comm h3.symm, update_idem]

open Function in
theorem realize_body (ρ σ : ℕ → M) (d : ℕ) (p : OForm) :
    (body d p).Realize M ρ σ ↔ SupProperty (fiber d p ρ σ) := by
  have hM : Nonempty M := ⟨zeroR M⟩
  have h1 : d ≠ d+2 := by omega
  have h2 : d+1 ≠ d+2 := by omega
  have h3 : d ≠ d+1 := by omega
  simp only [body, upper, realize_ex, realize_both, OForm.Realize, OTerm.eval,
    realize_trim, update_self, update_of_ne h1, update_of_ne h2, update_of_ne h3,
    exists_const_iff, hM, true_and, SupProperty, leR]

def DC (M : Type*) [L.Structure M] : Prop :=
  ∀ (n : ℕ) (φ : L.BoundedFormula Empty (n+1)) (v : Fin n → M),
    SupProperty (fun x => φ.Realize Empty.elim (Fin.snoc v x))

end Semantics
end TarskiDC
end

-- Base.lean
section
open FirstOrder FirstOrder.Language OMA.TarskiH3

namespace TarskiDC

def incl : Language.ring →ᴸ L := LHom.sumInl

def ltF (x y : OTerm) : OForm := .imp (.le y x) .bot

def core : OForm :=
  let x := OTerm.bvar 0
  let y := OTerm.bvar 1
  let z := OTerm.bvar 2
  .all 0 (.all 1 (.all 2 (
    both (OForm.le x x) <|
    both (OForm.imp (.le x y) (.imp (.le y x) (.eq x y))) <|
    both (OForm.imp (.le x y) (.imp (.le y z) (.le x z))) <|
    both (OForm.imp (ltF y x) (.le y x)) <|
    both (OForm.imp (.le x y) (.le (.add z x) (.add z y))) <|
    both (OForm.le .zero .one) <|
    both (OForm.imp (.le .zero x) (.imp (.le .zero y) (.le .zero (.mul x y)))) <|
    both (OForm.eq (.exp .zero) .one) <|
    both (OForm.eq (.exp (.add x y)) (.mul (.exp x) (.exp y))) <|
    both (ltF .zero (.exp x)) <|
    both (OForm.imp (ltF x y) (ltF (.exp x) (.exp y))) <|
    both (OForm.imp (ltF .zero x) (ex 3 (.eq (.exp (.bvar 3)) x))) <|
    OForm.le (.add .one x) (.exp x))))

def coreSentence : L.Sentence := toBF core (k := 0) (by decide)
def base : L.Theory := insert coreSentence (incl.onTheory Theory.field)

theorem base_finite : base.Finite := by
  let f : Fin 9 → FirstOrder.Field.FieldAxiom :=
    ![.addAssoc, .zeroAdd, .negAddCancel, .mulAssoc, .mulComm, .oneMul,
      .existsInv, .leftDistrib, .existsPairNE]
  have h : Function.Surjective f := by
    intro a
    cases a
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨7, rfl⟩
    · exact ⟨8, rfl⟩
  have : Finite FirstOrder.Field.FieldAxiom := Finite.of_surjective f h
  exact ((Set.finite_range FirstOrder.Field.FieldAxiom.toSentence).image incl.onSentence).insert _

variable {M : Type*} [L.Structure M]

def plus (x y : M) : M := Structure.funMap (L := L) fAdd ![x,y]
def times (x y : M) : M := Structure.funMap (L := L) fMul ![x,y]
def oneR (M : Type*) [L.Structure M] : M := Structure.funMap (L := L) fOne Fin.elim0
def E (x : M) : M := Structure.funMap (L := L) fExp ![x]
def ltR (x y : M) := ¬leR y x

def Laws (M : Type*) [L.Structure M] : Prop :=
  ∀ x y z : M,
    leR x x ∧
    (leR x y → leR y x → x = y) ∧
    (leR x y → leR y z → leR x z) ∧
    (ltR y x → leR y x) ∧
    (leR x y → leR (plus z x) (plus z y)) ∧
    leR (zeroR M) (oneR M) ∧
    (leR (zeroR M) x → leR (zeroR M) y → leR (zeroR M) (times x y)) ∧
    E (zeroR M) = oneR M ∧
    E (plus x y) = times (E x) (E y) ∧
    ltR (zeroR M) (E x) ∧
    (ltR x y → ltR (E x) (E y)) ∧
    (ltR (zeroR M) x → ∃ y, E y = x) ∧
    leR (plus (oneR M) x) (E x)

theorem core_iff (M : Type*) [L.Structure M] : M ⊨ coreSentence ↔ Laws M := by
  rw [coreSentence, toSent_realize (fun _ => zeroR M) (fun _ => zeroR M)]
  simp only [core, realize_both, realize_ex, ltF, OForm.Realize, OTerm.eval,
    Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 3),
    Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
    Function.update_of_ne (by decide : (0 : ℕ) ≠ 1),
    Function.update_of_ne (by decide : (1 : ℕ) ≠ 2)]
  rfl

theorem laws_real : Laws ℝ := by
  intro x y z
  change x ≤ x ∧ (x ≤ y → y ≤ x → x = y) ∧ (x ≤ y → y ≤ z → x ≤ z) ∧
    (¬ x ≤ y → y ≤ x) ∧ (x ≤ y → z + x ≤ z + y) ∧ (0:ℝ) ≤ 1 ∧
    (0 ≤ x → 0 ≤ y → 0 ≤ x*y) ∧ Real.exp 0 = 1 ∧
    Real.exp (x+y) = Real.exp x * Real.exp y ∧ ¬ Real.exp x ≤ 0 ∧
    (¬ y ≤ x → ¬ Real.exp y ≤ Real.exp x) ∧
    (¬ x ≤ 0 → ∃ y, Real.exp y = x) ∧ 1+x ≤ Real.exp x
  exact ⟨le_rfl, le_antisymm, le_trans, fun h => le_of_not_ge h,
    fun h => add_le_add_right h z, zero_le_one, fun hx hy => mul_nonneg hx hy,
    Real.exp_zero, Real.exp_add x y, not_le.mpr (Real.exp_pos x),
    fun h => not_le.mpr (Real.exp_lt_exp.mpr (not_le.mp h)),
    fun h => ⟨Real.log x, Real.exp_log (not_le.mp h)⟩,
    by rw [add_comm]; exact Real.add_one_le_exp x⟩

theorem base_iff (M : Type*) [L.Structure M] :
    M ⊨ base ↔ Laws M ∧ M ⊨ incl.onTheory Theory.field := by
  simp only [base, Theory.model_iff, Set.mem_insert_iff, or_imp, forall_and, forall_eq,
    core_iff]

theorem base_real : ℝ ⊨ base := by
  refine (base_iff ℝ).mpr ⟨laws_real, ?_⟩
  unfold incl
  rw [LHom.onTheory_model]
  infer_instance

end TarskiDC
end

-- Interpret.lean
section
open FirstOrder FirstOrder.Language OMA.TarskiH3

namespace TarskiDC

variable {M : Type*} [L.Structure M]

def extend {d : ℕ} (v : Fin d → M) (n : ℕ) : M :=
  if h : n < d then v ⟨n,h⟩ else zeroR M

theorem extend_snoc {d : ℕ} (v : Fin d → M) (x : M) :
    Function.update (extend v) d x = extend (Fin.snoc v x : Fin (d+1) → M) := by
  funext i
  by_cases h : i = d
  · subst i
    rw [Function.update_self, extend, dite_eq_left (by omega)]
    change x = (Fin.snoc v x : Fin (d+1) → M) (Fin.last d)
    rw [Fin.snoc_last]
  rw [Function.update_of_ne h]
  by_cases hi : i < d
  · rw [extend, extend, dite_eq_left hi, dite_eq_left (by omega)]
    change _ = (Fin.snoc v x : Fin (d+1) → M) (Fin.castSucc ⟨i,hi⟩)
    rw [Fin.snoc_castSucc]
  · simp [extend, hi, show ¬i < d+1 by omega]

theorem extension_realize {d : ℕ} (p : OForm) (hp : p.isBounded d = true) (v : Fin d → M) :
    p.Realize M (fun _ => zeroR M) (extend v) ↔ (toBF p hp).Realize Empty.elim v := by
  have h := fromBF_realize (fun _ => zeroR M) (extend v) v
    (fun i => by simp [extend, i.isLt]) (toBF p hp)
  rwa [fromBF_toBF] at h

def zeros {d : ℕ} (v : Fin d → M) : Fin (d+2) → M :=
  Fin.snoc (Fin.snoc v (zeroR M)) (zeroR M)

theorem realize_ax (d : ℕ) (p : OForm) (hp : p.isBounded (d+3) = true) :
    M ⊨ ax d p hp ↔ ∀ v : Fin d → M,
      SupProperty (fun x => (toBF p hp).Realize Empty.elim (Fin.snoc (zeros v) x)) := by
  change (toBF (body d p) _).alls.Realize (default : Empty → M) ↔ _
  rw [show (default : Empty → M) = Empty.elim from Subsingleton.elim _ _,
      BoundedFormula.realize_alls]
  apply forall_congr'
  intro v
  rw [← extension_realize, realize_body]
  apply iff_of_eq
  apply congrArg SupProperty
  funext x
  unfold fiber zeros
  rw [extend_snoc, extend_snoc, extend_snoc]
  exact propext (extension_realize p hp _)

theorem lift_eq {d : ℕ} (v : Fin d → M) (x : M) (φ : L.BoundedFormula Empty (d+1)) :
    (φ.liftAt 2 d).Realize Empty.elim (Fin.snoc (zeros v) x) ↔
    φ.Realize Empty.elim (Fin.snoc v x) := by
  rw [BoundedFormula.realize_liftAt (Nat.le_succ _)]
  apply iff_of_eq
  apply congrArg (φ.Realize Empty.elim)
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Function.comp_apply, Fin.val_last, lt_self_iff_false, ↓reduceIte]
    change (Fin.snoc (zeros v) x : Fin (d+3) → M) (Fin.last (d+2)) = _
    rw [Fin.snoc_last, Fin.snoc_last]
  · simp only [Function.comp_apply, Fin.val_castSucc, j.isLt, ↓reduceIte, Fin.snoc_castSucc]
    change (Fin.snoc (zeros v) x : Fin (d+3) → M) j.castSucc.castSucc.castSucc = _
    simp [zeros]

theorem scheme_iff (M : Type*) [L.Structure M] : M ⊨ scheme ↔ DC M := by
  rw [Theory.model_iff]
  constructor
  · intro h d φ v
    have hp := fromBF_isBounded (φ.liftAt 2 d)
    have ha := (realize_ax d _ hp).mp (h _ ⟨d,_,hp,rfl⟩) v
    rw [toBF_fromBF] at ha
    simpa only [lift_eq] using ha
  · rintro h _ ⟨d,p,hp,rfl⟩
    exact (realize_ax d p hp).mpr fun v => h (d+2) (toBF p hp) (zeros v)

theorem dc_real : DC ℝ := by
  intro d φ v
  let S := {x : ℝ | φ.Realize Empty.elim (Fin.snoc v x)}
  intro hn hb
  have h : IsLUB S (sSup S) := isLUB_csSup hn hb
  exact ⟨sSup S, fun _ => ⟨fun _ hx => h.1 hx, fun hz => h.2 (fun _ hx => hz _ hx)⟩⟩

end TarskiDC
end

-- Craig.lean
section
open FirstOrder FirstOrder.Language Encodable OMA.TarskiH3

namespace TarskiDC

def mark (φ : L.Sentence) : L.Sentence :=
  ((⊥ : L.Sentence).imp ⊥).imp φ

def tag (n : ℕ) : ℕ :=
  Nat.pair 3 (Nat.pair 3 (Nat.pair 11 (Nat.pair 11 n + 1) + 1) + 1) + 1

theorem tag_enc (φ : L.Sentence) : encode (mark φ) = tag (encode φ) := by
  rw [sentence_encode_eq, sentence_encode_eq φ]
  change encode (3 :: 3 :: 11 :: 11 :: fListEnc 0 (fromBF φ)) = _
  simp only [encode_list_cons, encode_nat, tag]

theorem tag_strict (n : ℕ) : n < tag n := by
  have h (a b : ℕ) : b < Nat.pair a b + 1 := by have := pair_add_ge a b; omega
  exact lt_trans (h 11 _) (lt_trans (h 11 _) (lt_trans (h 3 _) (h 3 _)))

theorem tag_prim : Primrec tag :=
  primrec_pair_succ.comp (Primrec.const 3)
    (primrec_pair_succ.comp (Primrec.const 3)
      (primrec_pair_succ.comp (Primrec.const 11)
        (primrec_pair_succ.comp (Primrec.const 11) Primrec.id)))

theorem marks_code (i : ℕ) (φ : L.Sentence) :
    encode (mark^[i] φ) = tag^[i] (encode φ) ∧ i ≤ encode (mark^[i] φ) := by
  induction i with
  | zero => exact ⟨rfl, Nat.zero_le _⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply', tag_enc, Function.iterate_succ_apply']
    exact ⟨congrArg tag ih.1, Nat.succ_le_of_lt (lt_of_le_of_lt ih.2 (tag_strict _))⟩

theorem marks_realize (M : Type*) [L.Structure M] (i : ℕ) (φ : L.Sentence) :
    M ⊨ mark^[i] φ ↔ M ⊨ φ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', mark, Sentence.realize_imp, Sentence.realize_imp]
    exact ⟨fun h => ih.mp (h id), fun h _ => ih.mpr h⟩

def padded (e : ℕ → Option ℕ) : L.Theory :=
  {ψ | ∃ i, ∃ φ : L.Sentence, e i = some (encode φ) ∧ mark^[i] φ = ψ}

def Presents (e : ℕ → Option ℕ) (T : L.Theory) : Prop :=
  (∀ i n, e i = some n → ∃ φ ∈ T, encode φ = n) ∧
  (∀ φ ∈ T, ∃ i, e i = some (encode φ))

theorem padded_equiv {e : ℕ → Option ℕ} {T : L.Theory} (he : Presents e T)
    (M : Type*) [L.Structure M] : M ⊨ padded e ↔ M ⊨ T := by
  rw [Theory.model_iff, Theory.model_iff]
  constructor
  · intro h φ hφ
    obtain ⟨i,hi⟩ := he.2 φ hφ
    exact (marks_realize M i φ).mp (h _ ⟨i, φ, hi, rfl⟩)
  · rintro h _ ⟨i, φ, hi, rfl⟩
    obtain ⟨ψ,hψ,heq⟩ := he.1 _ _ hi
    obtain rfl := encode_injective heq
    exact (marks_realize M i _).mpr (h _ hψ)

def PaddedCode (e : ℕ → Option ℕ) (n : ℕ) : Prop :=
  ∃ i < n+1, (e i).map (tag^[i]) = some n

theorem prim_padded {e : ℕ → Option ℕ} (he : Primrec e) : PrimrecPred (PaddedCode e) := by
  have hp : Primrec₂ fun i n : ℕ => (tag^[i]) n :=
    (Primrec.nat_iterate Primrec.fst Primrec.snd (tag_prim.comp Primrec.snd).to₂).to₂
  have hr : PrimrecRel fun i n : ℕ => (e i).map (tag^[i]) = some n :=
    (Primrec.eq.comp ((Primrec.option_map he hp).comp Primrec.fst)
      (Primrec.option_some.comp Primrec.snd)).primrecRel
  exact hr.exists_lt.comp Primrec.succ Primrec.id

theorem mem_padded {e : ℕ → Option ℕ} {T : L.Theory} (he : Presents e T)
    (ψ : L.Sentence) : PaddedCode e (encode ψ) ↔ ψ ∈ padded e := by
  constructor
  · rintro ⟨i, -, hi⟩
    cases h : e i with
    | none => simp [h] at hi
    | some n =>
      obtain ⟨φ, _, rfl⟩ := he.1 i n h
      refine ⟨i,φ,h,encode_injective ?_⟩
      rw [(marks_code i φ).1]
      simpa only [h, Option.map_some, Option.some.injEq] using hi
  · rintro ⟨i, φ, hi, rfl⟩
    exact ⟨i, Nat.lt_succ_of_le (marks_code i φ).2, by rw [hi, Option.map_some, (marks_code i φ).1]⟩

theorem finite_codes (B : L.Theory) (hb : B.Finite) :
    PrimrecPred fun n : ℕ => ∃ φ ∈ B, encode φ = n := by
  induction B, hb using Set.Finite.induction_on with
  | empty =>
    exact (Primrec.eq.comp (Primrec.const (0 : ℕ)) (Primrec.const 1)).of_eq fun _ => by simp
  | @insert a s _ _ ih =>
    exact ((Primrec.eq.comp (Primrec.const (encode a)) Primrec.id).or ih).of_eq fun n => by
      simp

theorem recursive_union {e : ℕ → Option ℕ} {T B : L.Theory}
    (hc : Primrec e) (he : Presents e T) (hb : B.Finite) : (B ∪ padded e : L.Theory).IsRecursive := by
  classical
  have hp := (finite_codes B hb).or (prim_padded hc)
  refine ⟨_, hp.decide.to_comp, fun ψ => ?_⟩
  simp only [decide_eq_true_eq, mem_padded he, Set.mem_union, encode_inj]
  simp

end TarskiDC
end

-- Generate.lean
section
open FirstOrder FirstOrder.Language Encodable OMA.TarskiH3

namespace TarskiDC

def allC (k a : ℕ) := Nat.pair 4 (Nat.pair k a) + 1
def varC (k : ℕ) := Nat.pair 1 k + 1
def exC (k a : ℕ) := mkImpCode (allC k (mkImpCode a mkBotCode)) mkBotCode
def bothC (a b : ℕ) := mkImpCode (mkImpCode a (mkImpCode b mkBotCode)) mkBotCode

def mkBody (d c : ℕ) : ℕ :=
  let a := substBFCode (d+1, encT .zero) (substBFCode (d, encT .zero) c)
  let u := fun i => allC (d+2) (mkImpCode a (mkLeCode (varC (d+2)) (varC i)))
  mkImpCode (exC d (exC (d+1) (exC (d+2) a)))
    (mkImpCode (exC d (exC (d+1) (u d)))
      (exC d (allC (d+1) (bothC (u d)
        (mkImpCode (u (d+1)) (mkLeCode (varC d) (varC (d+1))))))))

theorem enc_sub (d : ℕ) (p : OForm) :
    substBFCode (d, encT .zero) (encF p) = encF (p.substB d .zero) := by
  simp only [substBFCode, decF_encF, decT_encT]

theorem enc_body (d : ℕ) (p : OForm) : mkBody d (encF p) = encF (body d p) := by
  unfold mkBody
  rw [enc_sub, enc_sub]
  rfl

theorem allC_prim : Primrec₂ allC :=
  (primrec_pair_succ.comp (Primrec.const 4) Primrec₂.natPair).to₂

theorem varC_prim : Primrec varC :=
  primrec_pair_succ.comp (Primrec.const 1) Primrec.id

theorem exC_prim : Primrec₂ exC :=
  (primrec_mkImpCode.comp
    (allC_prim.comp Primrec.fst (primrec_mkImpCode.comp Primrec.snd (Primrec.const mkBotCode)))
    (Primrec.const mkBotCode)).to₂

theorem bothC_prim : Primrec₂ bothC :=
  (primrec_mkImpCode.comp
    (primrec_mkImpCode.comp Primrec.fst (primrec_mkImpCode.comp Primrec.snd (Primrec.const mkBotCode)))
    (Primrec.const mkBotCode)).to₂

theorem mkBody_prim : Primrec₂ mkBody := by
  have hd : Primrec fun t : ℕ × ℕ => t.1 := Primrec.fst
  have h1 := Primrec.succ.comp hd
  have h2 := Primrec.succ.comp h1
  have hz : Primrec fun _ : ℕ × ℕ => encT .zero := Primrec.const _
  have ha := primrec_substBFCode.comp (h1.pair hz)
    (primrec_substBFCode.comp (hd.pair hz) Primrec.snd)
  have hu {f : ℕ × ℕ → ℕ} (hf : Primrec f) :=
    allC_prim.comp h2 (primrec_mkImpCode.comp ha
      (primrec_mkLeCode.comp (varC_prim.comp h2) (varC_prim.comp hf)))
  exact (primrec_mkImpCode.comp
    (exC_prim.comp hd (exC_prim.comp h1 (exC_prim.comp h2 ha)))
    (primrec_mkImpCode.comp (exC_prim.comp hd (exC_prim.comp h1 (hu hd)))
      (exC_prim.comp hd (allC_prim.comp h1 (bothC_prim.comp (hu hd)
        (primrec_mkImpCode.comp (hu h1)
          (primrec_mkLeCode.comp (varC_prim.comp hd) (varC_prim.comp h1)))))))).to₂

def quantify : ℕ → OForm → OForm
  | 0, p => p
  | n+1, p => quantify n (.all n p)

theorem quantify_bound (d : ℕ) (p : OForm) :
    (quantify d p).isBounded 0 = p.isBounded d := by
  induction d generalizing p with
  | zero => rfl
  | succ d ih => simp [quantify, ih, OForm.isBounded]

theorem from_alls {d : ℕ} (p : L.BoundedFormula Empty d) :
    fromBF p.alls = quantify d (fromBF p) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [BoundedFormula.alls, ih]; rfl

def stepC (s : ℕ × ℕ) : ℕ × ℕ := (s.1 - 1, allC (s.1 - 1) s.2)
def closeC (d c : ℕ) : ℕ := (stepC^[d] (d,c)).2

theorem enc_close (d : ℕ) (p : OForm) : closeC d (encF p) = encF (quantify d p) := by
  induction d generalizing p with
  | zero => rfl
  | succ d ih =>
    unfold closeC
    rw [Function.iterate_succ_apply]
    exact ih (.all d p)

theorem closeC_prim : Primrec₂ closeC := by
  have h : Primrec stepC := (primrec_sub1.comp Primrec.fst).pair
    (allC_prim.comp (primrec_sub1.comp Primrec.fst) Primrec.snd)
  exact (Primrec.snd.comp (Primrec.nat_iterate Primrec.fst Primrec.id (h.comp Primrec.snd).to₂)).to₂

def generate (n : ℕ) : Option ℕ :=
  let d := n.unpair.1
  let c := n.unpair.2
  if isValidFCode c then encodeIfBounded (closeC d (mkBody d c)) else none

theorem generate_prim : Primrec generate :=
  primrec_ite_bool (primrec_isValidFCode.comp primrec_unpair_snd)
    (primrec_encodeIfBounded.comp (closeC_prim.comp primrec_unpair_fst
      (mkBody_prim.comp primrec_unpair_fst primrec_unpair_snd))) (Primrec.const none)

theorem generate_ax (d : ℕ) (p : OForm) (hp : p.isBounded (d+3) = true) :
    generate (Nat.pair d (encF p)) = some (encode (ax d p hp)) := by
  simp only [generate, Nat.unpair_pair, isValidFCode, decF_encF, Option.isSome_some, ↓reduceIte,
    enc_body, enc_close, sentence_encode_eq, ax, from_alls, fromBF_toBF]
  exact encodeIfBounded_encF _ (by rw [quantify_bound, body_bound, hp])

theorem present_scheme : Presents generate scheme := by
  constructor
  · intro i n h
    obtain ⟨d,c,rfl⟩ : ∃ d c, i = Nat.pair d c := ⟨_,_,(Nat.pair_unpair i).symm⟩
    cases hv : decF c with
    | none => simp [generate, isValidFCode, hv] at h
    | some p =>
      obtain rfl := encF_decF hv
      have h' := h
      simp only [generate, Nat.unpair_pair, isValidFCode, decF_encF, Option.isSome_some, ↓reduceIte,
        enc_body, enc_close] at h'
      obtain ⟨q,hq,hb,_⟩ := (encodeIfBounded_eq_some_iff _ _).mp h'
      rw [encF_injective hq, quantify_bound, body_bound] at hb
      exact ⟨ax d p hb, ⟨d,p,hb,rfl⟩, Option.some.inj ((generate_ax d p hb).symm.trans h)⟩
  · rintro _ ⟨d,p,hp,rfl⟩
    exact ⟨_, generate_ax d p hp⟩

def theory (B : L.Theory) : L.Theory := B ∪ padded generate

theorem recursive {B : L.Theory} (h : B.Finite) : (theory B).IsRecursive :=
  recursive_union generate_prim present_scheme h

end TarskiDC
end

-- Root.lean
section
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiExponentialFunctionProblem
open OMA.R_TarskiExponentialFunctionProblem_isDecidable_completeTheory_realExp_of_realSchanuelConjecture_R1

namespace TarskiDC

def dcTheory : L.Theory := base ∪ scheme

theorem dc_model_iff (M : Type*) [L.Structure M] :
    M ⊨ dcTheory ↔ (Laws M ∧ M ⊨ incl.onTheory Theory.field) ∧ DC M := by
  rw [dcTheory, Theory.model_union_iff, base_iff, scheme_iff]

theorem dc_model_real : ℝ ⊨ dcTheory :=
  base_real.union ((scheme_iff ℝ).mpr dc_real)

theorem padded_iff (M : Type*) [L.Structure M] : M ⊨ theory base ↔ M ⊨ dcTheory := by
  rw [theory, dcTheory, Theory.model_union_iff, Theory.model_union_iff, padded_equiv present_scheme]

theorem recursive_base : (theory base).IsRecursive := recursive base_finite

theorem same_consequences (φ : L.Sentence) : theory base ⊨ᵇ φ ↔ dcTheory ⊨ᵇ φ := by
  constructor
  · intro h
    apply Theory.models_sentence_iff.mpr
    intro M
    have : M ⊨ theory base := (padded_iff M).mpr inferInstance
    exact h.realize_sentence M
  · intro h
    apply Theory.models_sentence_iff.mpr
    intro M
    have : M ⊨ dcTheory := (padded_iff M).mp inferInstance
    exact h.realize_sentence M

theorem signed_search (b : Bool) :
    REPred fun n : ℕ => ∃ φ : L.Sentence, Encodable.encode φ = n ∧
      dcTheory ⊨ᵇ (if b then φ else φ.not) := by
  apply (OMA.solutionSearch _ recursive_base b).of_eq
  intro n
  simp only [same_consequences]

def SemanticStep : Prop := RealSchanuelConjecture → dcTheory.IsComplete

theorem h2_of_semantic (h : SemanticStep) : H2 := by
  intro sc
  refine ⟨theory base, recursive_base, fun φ => ?_⟩
  have : ℝ ⊨ dcTheory := dc_model_real
  rw [same_consequences, Language.mem_completeTheory]
  exact ((h sc).realize_sentence_iff φ ℝ).symm

theorem of_semantic (sc : RealSchanuelConjecture) (h : SemanticStep) :
    (Language.orderedExpField.completeTheory ℝ).IsDecidable :=
  OMA.R_TarskiExponentialFunctionProblem_isDecidable_completeTheory_realExp_of_realSchanuelConjecture_R1.main
    OMA.solutionParser (h2_of_semantic h) OMA.solutionSearch sc

end TarskiDC
end
