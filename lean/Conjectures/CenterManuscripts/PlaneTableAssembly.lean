import Mathlib

import Conjectures.CenterManuscripts.SparsePlaneEquality

namespace TableAssemble
open MvPolynomial

abbrev T := List (ℤ × ℕ × ℕ)
abbrev U := ℚ × ℚ
noncomputable section
def P (l : T) : MvPolynomial (Fin 2) ℤ :=
  (l.map (fun t => C t.1 * X 0 ^ t.2.1 * X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum
def Q (l : T) := MvPolynomial.map (Int.castRingHom ℚ) (P l)
def V (l : T) : Set U := {u | aeval ![u.1,u.2] (P l) = 0}
lemma zq (l : T) : Q l = 0 ↔ P l = 0 :=
  map_eq_zero_iff _ (MvPolynomial.map_injective _ (Int.cast_injective (α := ℚ)))

lemma iszero : PrimrecPred fun l => Q l = 0 := by
  have h : PrimrecRel (fun l r => P l = P r) :=
    Conjectures.CenterManuscripts.SparsePlaneEquality
  apply (h.comp Primrec.id (Primrec.const [])).of_eq
  intro l
  rw [zq]
  simp [P]

lemma zeros {l : T} {c : ℚ} {bs : List T}
    (hc : c ≠ 0) (eq : Q l = C c * (bs.map Q).prod) (u : U) :
    u ∈ V l ↔ ∃ b ∈ bs, u ∈ V b := by
  let ev := MvPolynomial.eval ![u.1,u.2]
  have evQ (p : T) : u ∈ V p ↔ ev (Q p) = 0 := by
    unfold ev Q
    rw [MvPolynomial.eval_map]
    rfl
  rw [evQ, eq, map_mul, map_list_prod, List.map_map]
  have he : ev (C c) = c := MvPolynomial.eval_C c
  simp only [he, mul_eq_zero, hc, false_or, List.prod_eq_zero_iff, List.mem_map,
    Function.comp_apply, evQ]

lemma collect {B : Type} [Primcodable B] (pieces : T → List T) (f : T →. B)
    (R : T → B → Prop) (cp : Computable pieces) (cf : Partrec f)
    (valid : ∀ x, ∀ b ∈ pieces x, ∃ v ∈ f b, R b v) :
    ∃ g : T → List B, Computable g ∧ ∀ x, List.Forall₂ R (pieces x) (g x) := by
  let step : T → ℕ × List B → Part (List B) := fun x p =>
    (f ((pieces x).getD p.1 [])).map (fun v => p.2 ++ [v])
  have cs : Partrec₂ step := by
    have idx : Computable fun p : T × ℕ × List B => (pieces p.1).getD p.2.1 [] :=
      (Primrec.list_getD []).to_comp.comp (cp.comp Computable.fst)
        (Computable.fst.comp Computable.snd)
    have cm : Computable₂ fun p : T × ℕ × List B => fun v => p.2.2 ++ [v] :=
      (Computable.list_append.comp
        (Computable.snd.comp (Computable.snd.comp Computable.fst))
        (Computable.list_cons.comp Computable.snd (Computable.const []))).to₂
    exact (cf.comp idx).map cm
  let run : T → ℕ → Part (List B) := fun x => Nat.rec (motive := fun _ => Part (List B))
    (Part.some []) (fun j old => old.bind fun v => step x (j,v))
  have cr : Partrec (fun x => run x (pieces x).length) :=
    Partrec.nat_rec (Computable.list_length.comp cp) (Partrec.const' (Part.some [])) cs
  have inv (x : T) (j : ℕ) (hj : j ≤ (pieces x).length) :
      ∃ vs ∈ run x j, List.Forall₂ R ((pieces x).take j) vs := by
    induction j with
    | zero => exact ⟨[], Part.mem_some _, by simp⟩
    | succ j ih =>
      have lt : j < (pieces x).length := hj
      obtain ⟨vs, hv, rel⟩ := ih (Nat.le_of_lt lt)
      obtain ⟨a, ha, ra⟩ := valid x (pieces x)[j] (List.getElem_mem lt)
      have hi : (pieces x).getD j [] = (pieces x)[j] := by
        simp [List.getD_eq_getElem?_getD, lt]
      refine ⟨vs ++ [a], ?_, ?_⟩
      · change vs ++ [a] ∈ (run x j).bind (fun w => step x (j,w))
        apply Part.mem_bind hv
        change vs ++ [a] ∈ (f ((pieces x).getD j [])).map (fun v => vs ++ [v])
        rw [hi]
        exact Part.mem_map _ ha
      · rw [List.take_succ_eq_append_getElem lt]
        exact List.rel_append rel (.cons ra .nil)
  choose g hg rg using fun x => inv x (pieces x).length le_rfl
  refine ⟨g, cr.of_eq_tot hg, fun x => ?_⟩
  simpa only [List.take_length] using rg x

lemma pieces_computable {f : T → ℚ × List T} (cf : Computable f) :
    Computable (fun l => if Q l = 0 then [] else (f l).2) := by
  apply (Computable.cond iszero.decide.to_comp (Computable.const [])
    (Computable.snd.comp cf)).of_eq
  intro x
  simp [Bool.cond_eq_ite]

lemma all_zero {l : T} (h : Q l = 0) : V l = Set.univ := by
  ext u
  simp [V, (zq l).mp h]

lemma dedupP : Primrec (@List.dedup U _) := by
  let ins : U × List U → List U := fun t =>
    cond (t.2.any (fun y => t.1 == y)) t.2 (t.1 :: t.2)
  have pi : Primrec ins := by
    have pa : Primrec fun t : U × List U => t.2.any (fun y => t.1 == y) :=
      Primrec.list_any Primrec.snd
        (Primrec.beq.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
    exact Primrec.cond pa Primrec.snd (Primrec.list_cons.comp Primrec.fst Primrec.snd)
  have pf : Primrec (fun l : List U => l.foldr (fun x z => ins (x,z)) []) :=
    Primrec.list_foldr (h := fun _ p => ins p) Primrec.id (Primrec.const [])
      (pi.comp Primrec.snd).to₂
  apply pf.of_eq
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldr_cons, ih, List.dedup_cons']
    simp [ins, Bool.cond_eq_ite]

def Table (l : T) (v : List U) := (V l).Finite → ∀ u, u ∈ v ↔ u ∈ V l
lemma merge {bs : List T} {ys : List (List U)} (h : List.Forall₂ Table bs ys)
    (hf : ∀ b ∈ bs, (V b).Finite) (u : U) :
    u ∈ ys.flatten ↔ ∃ b ∈ bs, u ∈ V b := by
  induction h with
  | nil => simp
  | @cons b vs bs ys h _ ih =>
    have he := h (hf b (by simp)) u
    have hi := ih (fun a ha => hf a (List.mem_cons_of_mem _ ha))
    simp only [List.flatten_cons, List.mem_append, he, hi, List.mem_cons, or_and_right,
      exists_or, exists_eq_left]

end
end TableAssemble
open TableAssemble

theorem Conjectures.CenterManuscripts.PlaneTableAssembly : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let q := fun l => MvPolynomial.map (Int.castRingHom ℚ) (poly l); (∃ f : List (ℤ × ℕ × ℕ) → ℚ × List (List (ℤ × ℕ × ℕ)), Computable f ∧ ∀ l, q l ≠ 0 → (f l).1 ≠ 0 ∧ q l = MvPolynomial.C (f l).1 * (((f l).2.map q).prod) ∧ (∀ b ∈ (f l).2, Irreducible (q b)) ∧ (((f l).2.map (fun b => (poly b).totalDegree)).sum = (poly l).totalDegree)) → (∃ g : List (ℤ × ℕ × ℕ) →. List (ℚ × ℚ), Partrec g ∧ ∀ l, Irreducible (q l) → ∃ v ∈ g l, ((Z l).Finite → ∀ u, (u ∈ v ↔ u ∈ Z l))) → ∃ f : List (ℤ × ℕ × ℕ) → List (ℚ × ℚ), Computable f ∧ ∀ l, (Z l).Finite → (f l).Nodup ∧ ∀ u, (u ∈ f l ↔ u ∈ Z l)) := by
  intro poly Z q hfac hbranch
  obtain ⟨f, cf, fac⟩ := hfac
  obtain ⟨g, cg, branch⟩ := hbranch
  let bs : T → List T := fun l => if Q l = 0 then [] else (f l).2
  have valid : ∀ l, ∀ b ∈ bs l, ∃ v ∈ g b, Table b v := by
    intro l b hb
    by_cases h : Q l = 0
    · simp [bs,h] at hb
    · rw [show bs l = (f l).2 by simp [bs,h]] at hb
      exact branch b ((fac l h).2.2.1 b hb)
  obtain ⟨L, cL, spec⟩ := collect bs g Table (pieces_computable cf) cg valid
  refine ⟨fun l => (L l).flatten.dedup,
    dedupP.to_comp.comp (Primrec.list_flatten.to_comp.comp cL), ?_⟩
  intro l hf
  change (V l).Finite at hf
  by_cases hz : Q l = 0
  · rw [all_zero hz] at hf
    exact (Set.infinite_univ hf).elim
  obtain ⟨hc, eq, _⟩ := fac l hz
  have mem (u : U) : u ∈ V l ↔ ∃ b ∈ bs l, u ∈ V b := by
    rw [show bs l = (f l).2 by simp [bs,hz]]
    exact zeros hc eq u
  have sub (b) (hb : b ∈ bs l) : (V b).Finite :=
    hf.subset (fun u hu => (mem u).mpr ⟨b,hb,hu⟩)
  refine ⟨List.nodup_dedup _, fun u => ?_⟩
  rw [List.mem_dedup]
  exact (merge (spec l) sub u).trans (mem u).symm
