import Conjectures.Cuts.Refute22a2df44e921e2d0386f74a5.Scheme1170B

/-!
SPDX-License-Identifier: MIT AND Apache-2.0
Row construction (via transfiniteRec on ω₂) and scheme1170_exists under CH.
Adapted from dotcsv/ErdosProblems (MIT, ba0cbda4909749d616c90f91430bfda26f9fc6f3)
and Challenge.lean (Apache-2.0, Elliot Glazer).
-/

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos1170V2

section Scheme1170C
universe u
variable {M : Type u} [L.Structure M] [Nonempty M]

/-! ### Helper formulas for row construction -/

/-- Formula for Mem s (funSpace hM om t) (params: s, t). -/
noncomputable def isSeqToFm : L.BoundedFormula Empty 2 :=
  (andF (allIn (varT 0) fun w => exIn omT fun i => exIn (varT 1) fun x =>
          eqF (varT w) (pairT (varT i) (varT x)))
        (functionOn (varT 0) omT (varT 1))) 2

lemma realize_isSeqToFm (hM : M ⊨ ZFC) (s t : M) :
    isSeqToFm.Realize Empty.elim ![s, t] ↔ Mem s (funSpace hM om t) := by
  let ps : Fin 2 → M := ![s, t]
  have hps0 : ps ⟨0, by omega⟩ = s := rfl
  have hps1 : ps ⟨1, by omega⟩ = t := rfl
  change isSeqToFm.Realize Empty.elim ps ↔ _
  simp only [isSeqToFm, allIn, exIn, Nat.succ_eq_add_one, Nat.reduceAdd,
    realize_andF, realize_allF, realize_impF, realize_memF, realize_exF,
    realize_omT, realize_eqF, realize_pairT, functionOn, app, realize_app,
    realize_varT_lt (show (0:ℕ) < 3 by omega), realize_varT_lt (show (0:ℕ) < 4 by omega),
    realize_varT_lt (show (0:ℕ) < 5 by omega),
    realize_varT_lt (show (1:ℕ) < 4 by omega), realize_varT_lt (show (1:ℕ) < 5 by omega),
    realize_varT_lt (show (2:ℕ) < 3 by omega), realize_varT_lt (show (2:ℕ) < 4 by omega),
    realize_varT_lt (show (2:ℕ) < 5 by omega),
    realize_varT_lt (show (3:ℕ) < 4 by omega), realize_varT_lt (show (3:ℕ) < 5 by omega),
    realize_varT_lt (show (4:ℕ) < 5 by omega),
    snoc_lt _ _ (show (0:ℕ) < 5 by omega) (show (0:ℕ) < 4 by omega),
    snoc_lt _ _ (show (0:ℕ) < 4 by omega) (show (0:ℕ) < 3 by omega),
    snoc_lt _ _ (show (0:ℕ) < 3 by omega) (show (0:ℕ) < 2 by omega),
    snoc_lt _ _ (show (1:ℕ) < 5 by omega) (show (1:ℕ) < 4 by omega),
    snoc_lt _ _ (show (1:ℕ) < 4 by omega) (show (1:ℕ) < 3 by omega),
    snoc_lt _ _ (show (1:ℕ) < 3 by omega) (show (1:ℕ) < 2 by omega),
    snoc_lt _ _ (show (2:ℕ) < 5 by omega) (show (2:ℕ) < 4 by omega),
    snoc_lt _ _ (show (2:ℕ) < 4 by omega) (show (2:ℕ) < 3 by omega),
    snoc_lt _ _ (show (3:ℕ) < 5 by omega) (show (3:ℕ) < 4 by omega),
    snoc_eq, hps0, hps1, mem_funSpace_iff, mem_prod_iff, Sub, FuncOn]
  constructor
  · rintro ⟨hsub, hfun⟩
    exact ⟨fun w hw => by obtain ⟨i, hi, x, hx, he⟩ := hsub w hw; exact ⟨i, x, hi, hx, he⟩, hfun⟩
  · rintro ⟨hsub, hfun⟩
    exact ⟨fun w hw => by obtain ⟨i, x, hi, hx, he⟩ := hsub w hw; exact ⟨i, hi, x, hx, he⟩, hfun⟩

/-- TestMatch_M ω₁ B s prev p T: ∀ i ∈ om, T i = B i ∪ marks (prev (s i)) p. -/
def TestMatch_M (ω₁ B s prev p T : M) : Prop :=
  ∀ i ti : M, Mem i om → App T i ti →
    ∀ w : M, Mem w ti ↔
      (∃ bi : M, App B i bi ∧ Mem w bi) ∨
      (∃ k v : M, Mem k om ∧ Mem v ω₁ ∧ Mem (pair k v) p ∧
        ∃ si hsi c : M, App s i si ∧ App prev si hsi ∧ FuncOn hsi ω₁ ω₁ ∧
          App hsi v c ∧ w = pair k (pair v c))

/-- Formula for TestMatch_M (params: ω₁, B, s, prev, p, T). -/
noncomputable def isTestMatchFm : L.BoundedFormula Empty 6 :=
  (allIn omT fun i => allF fun ti =>
    impF (app (varT 5) (varT i) (varT ti))
         (allF fun w => iffF (memF (varT w) (varT ti))
           (orF (exF fun bi => andF (app (varT 1) (varT i) (varT bi)) (memF (varT w) (varT bi)))
                (exIn omT fun k => exIn (varT 0) fun v =>
                  andF (memF (pairT (varT k) (varT v)) (varT 4))
                       (exF fun si => exF fun hsi => exF fun c =>
                         andF (app (varT 2) (varT i) (varT si))
                         (andF (app (varT 3) (varT si) (varT hsi))
                         (andF (embedFm funcOnFm (![⟨12, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩] : Fin 3 → Fin 14))
                         (andF (app (varT hsi) (varT v) (varT c))
                               (eqF (varT w) (pairT (varT k) (pairT (varT v) (varT c)))))))))))) 6

lemma realize_isTestMatchFm (ω₁ B s prev p T : M) :
    isTestMatchFm.Realize Empty.elim ![ω₁, B, s, prev, p, T] ↔ TestMatch_M ω₁ B s prev p T := by
  let ps : Fin 6 → M := ![ω₁, B, s, prev, p, T]
  have hps0 : ps ⟨0, by omega⟩ = ω₁ := rfl
  have hps1 : ps ⟨1, by omega⟩ = B := rfl
  have hps2 : ps ⟨2, by omega⟩ = s := rfl
  have hps3 : ps ⟨3, by omega⟩ = prev := rfl
  have hps4 : ps ⟨4, by omega⟩ = p := rfl
  have hps5 : ps ⟨5, by omega⟩ = T := rfl
  change isTestMatchFm.Realize Empty.elim ps ↔ _
  simp only [isTestMatchFm, allIn, exF, exIn, Nat.succ_eq_add_one, Nat.reduceAdd,
    realize_allF, realize_impF, realize_memF, realize_omT, realize_app,
    realize_iffF, realize_orF, BoundedFormula.realize_ex, realize_exF,
    realize_andF, realize_pairT, realize_embedFm, realize_eqF,
    realize_varT_lt (show (0:ℕ) < 11 by omega), realize_varT_lt (show (1:ℕ) < 10 by omega),
    realize_varT_lt (show (2:ℕ) < 14 by omega), realize_varT_lt (show (3:ℕ) < 14 by omega),
    realize_varT_lt (show (4:ℕ) < 11 by omega), realize_varT_lt (show (5:ℕ) < 8 by omega),
    realize_varT_lt (show (6:ℕ) < 7 by omega), realize_varT_lt (show (6:ℕ) < 8 by omega),
    realize_varT_lt (show (6:ℕ) < 10 by omega), realize_varT_lt (show (6:ℕ) < 14 by omega),
    realize_varT_lt (show (7:ℕ) < 8 by omega), realize_varT_lt (show (7:ℕ) < 9 by omega),
    realize_varT_lt (show (8:ℕ) < 9 by omega), realize_varT_lt (show (8:ℕ) < 10 by omega),
    realize_varT_lt (show (8:ℕ) < 14 by omega),
    realize_varT_lt (show (9:ℕ) < 10 by omega), realize_varT_lt (show (9:ℕ) < 11 by omega),
    realize_varT_lt (show (9:ℕ) < 14 by omega),
    realize_varT_lt (show (10:ℕ) < 11 by omega), realize_varT_lt (show (10:ℕ) < 14 by omega),
    realize_varT_lt (show (11:ℕ) < 14 by omega),
    realize_varT_lt (show (12:ℕ) < 14 by omega), realize_varT_lt (show (13:ℕ) < 14 by omega),
    snoc_lt _ _ (show (0:ℕ) < 11 by omega) (show (0:ℕ) < 10 by omega),
    snoc_lt _ _ (show (0:ℕ) < 10 by omega) (show (0:ℕ) < 9 by omega),
    snoc_lt _ _ (show (0:ℕ) < 9 by omega) (show (0:ℕ) < 8 by omega),
    snoc_lt _ _ (show (0:ℕ) < 8 by omega) (show (0:ℕ) < 7 by omega),
    snoc_lt _ _ (show (0:ℕ) < 7 by omega) (show (0:ℕ) < 6 by omega),
    snoc_lt _ _ (show (1:ℕ) < 10 by omega) (show (1:ℕ) < 9 by omega),
    snoc_lt _ _ (show (1:ℕ) < 9 by omega) (show (1:ℕ) < 8 by omega),
    snoc_lt _ _ (show (1:ℕ) < 8 by omega) (show (1:ℕ) < 7 by omega),
    snoc_lt _ _ (show (1:ℕ) < 7 by omega) (show (1:ℕ) < 6 by omega),
    snoc_lt _ _ (show (2:ℕ) < 14 by omega) (show (2:ℕ) < 13 by omega),
    snoc_lt _ _ (show (2:ℕ) < 13 by omega) (show (2:ℕ) < 12 by omega),
    snoc_lt _ _ (show (2:ℕ) < 12 by omega) (show (2:ℕ) < 11 by omega),
    snoc_lt _ _ (show (2:ℕ) < 11 by omega) (show (2:ℕ) < 10 by omega),
    snoc_lt _ _ (show (2:ℕ) < 10 by omega) (show (2:ℕ) < 9 by omega),
    snoc_lt _ _ (show (2:ℕ) < 9 by omega) (show (2:ℕ) < 8 by omega),
    snoc_lt _ _ (show (2:ℕ) < 8 by omega) (show (2:ℕ) < 7 by omega),
    snoc_lt _ _ (show (2:ℕ) < 7 by omega) (show (2:ℕ) < 6 by omega),
    snoc_lt _ _ (show (3:ℕ) < 14 by omega) (show (3:ℕ) < 13 by omega),
    snoc_lt _ _ (show (3:ℕ) < 13 by omega) (show (3:ℕ) < 12 by omega),
    snoc_lt _ _ (show (3:ℕ) < 12 by omega) (show (3:ℕ) < 11 by omega),
    snoc_lt _ _ (show (3:ℕ) < 11 by omega) (show (3:ℕ) < 10 by omega),
    snoc_lt _ _ (show (3:ℕ) < 10 by omega) (show (3:ℕ) < 9 by omega),
    snoc_lt _ _ (show (3:ℕ) < 9 by omega) (show (3:ℕ) < 8 by omega),
    snoc_lt _ _ (show (3:ℕ) < 8 by omega) (show (3:ℕ) < 7 by omega),
    snoc_lt _ _ (show (3:ℕ) < 7 by omega) (show (3:ℕ) < 6 by omega),
    snoc_lt _ _ (show (4:ℕ) < 11 by omega) (show (4:ℕ) < 10 by omega),
    snoc_lt _ _ (show (4:ℕ) < 10 by omega) (show (4:ℕ) < 9 by omega),
    snoc_lt _ _ (show (4:ℕ) < 9 by omega) (show (4:ℕ) < 8 by omega),
    snoc_lt _ _ (show (4:ℕ) < 8 by omega) (show (4:ℕ) < 7 by omega),
    snoc_lt _ _ (show (4:ℕ) < 7 by omega) (show (4:ℕ) < 6 by omega),
    snoc_lt _ _ (show (5:ℕ) < 8 by omega) (show (5:ℕ) < 7 by omega),
    snoc_lt _ _ (show (5:ℕ) < 7 by omega) (show (5:ℕ) < 6 by omega),
    snoc_lt _ _ (show (6:ℕ) < 14 by omega) (show (6:ℕ) < 13 by omega),
    snoc_lt _ _ (show (6:ℕ) < 13 by omega) (show (6:ℕ) < 12 by omega),
    snoc_lt _ _ (show (6:ℕ) < 12 by omega) (show (6:ℕ) < 11 by omega),
    snoc_lt _ _ (show (6:ℕ) < 11 by omega) (show (6:ℕ) < 10 by omega),
    snoc_lt _ _ (show (6:ℕ) < 10 by omega) (show (6:ℕ) < 9 by omega),
    snoc_lt _ _ (show (6:ℕ) < 9 by omega) (show (6:ℕ) < 8 by omega),
    snoc_lt _ _ (show (6:ℕ) < 9 by omega) (show (6:ℕ) < 8 by omega),
    snoc_lt _ _ (show (6:ℕ) < 8 by omega) (show (6:ℕ) < 7 by omega),
    snoc_lt _ _ (show (7:ℕ) < 9 by omega) (show (7:ℕ) < 8 by omega),
    snoc_lt _ _ (show (8:ℕ) < 14 by omega) (show (8:ℕ) < 13 by omega),
    snoc_lt _ _ (show (8:ℕ) < 13 by omega) (show (8:ℕ) < 12 by omega),
    snoc_lt _ _ (show (8:ℕ) < 12 by omega) (show (8:ℕ) < 11 by omega),
    snoc_lt _ _ (show (8:ℕ) < 11 by omega) (show (8:ℕ) < 10 by omega),
    snoc_lt _ _ (show (8:ℕ) < 10 by omega) (show (8:ℕ) < 9 by omega),
    snoc_lt _ _ (show (9:ℕ) < 14 by omega) (show (9:ℕ) < 13 by omega),
    snoc_lt _ _ (show (9:ℕ) < 13 by omega) (show (9:ℕ) < 12 by omega),
    snoc_lt _ _ (show (9:ℕ) < 12 by omega) (show (9:ℕ) < 11 by omega),
    snoc_lt _ _ (show (9:ℕ) < 11 by omega) (show (9:ℕ) < 10 by omega),
    snoc_lt _ _ (show (10:ℕ) < 14 by omega) (show (10:ℕ) < 13 by omega),
    snoc_lt _ _ (show (10:ℕ) < 13 by omega) (show (10:ℕ) < 12 by omega),
    snoc_lt _ _ (show (10:ℕ) < 12 by omega) (show (10:ℕ) < 11 by omega),
    snoc_lt _ _ (show (11:ℕ) < 14 by omega) (show (11:ℕ) < 13 by omega),
    snoc_lt _ _ (show (11:ℕ) < 13 by omega) (show (11:ℕ) < 12 by omega),
    snoc_lt _ _ (show (12:ℕ) < 14 by omega) (show (12:ℕ) < 13 by omega),
    snoc_eq, hps0, hps1, hps2, hps3, hps4, hps5, TestMatch_M]
  have hfn_iff : ∀ (i ti w k v si hsi c : M),
      funcOnFm.Realize Empty.elim
        (fun j : Fin 3 =>
          (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps i) ti) w) k) v) si) hsi) c : Fin 14 → M)
            ((![⟨12, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩] : Fin 3 → Fin 14) j)) ↔
        FuncOn hsi ω₁ ω₁ := fun i ti w k v si hsi c => by
    have harg : (fun j : Fin 3 =>
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps i) ti) w) k) v) si) hsi) c : Fin 14 → M)
          ((![⟨12, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩] : Fin 3 → Fin 14) j)) = ![hsi, ω₁, ω₁] := by
      funext j; fin_cases j <;> simp [snoc_lt, snoc_eq] <;> first | exact hps0 | rfl
    exact (Iff.of_eq (congrArg (funcOnFm.Realize Empty.elim) harg)).trans (realize_funcOnFm hsi ω₁ ω₁)
  constructor
  · intro h i ti hi hti w
    exact (h i hi ti hti w).trans (or_congr Iff.rfl
      ⟨fun ⟨k, hk, v, hv, hp, si, hsi, c, h1, h2, h3, h4, h5⟩ =>
        ⟨k, v, hk, hv, hp, si, hsi, c, h1, h2, (hfn_iff i ti w k v si hsi c).mp h3, h4, h5⟩,
       fun ⟨k, v, hk, hv, hp, si, hsi, c, h1, h2, h3, h4, h5⟩ =>
        ⟨k, hk, v, hv, hp, si, hsi, c, h1, h2, (hfn_iff i ti w k v si hsi c).mpr h3, h4, h5⟩⟩)
  · intro h i hi ti hti w
    exact (h i ti hi hti w).trans (or_congr Iff.rfl
      ⟨fun ⟨k, v, hk, hv, hp, si, hsi, c, h1, h2, h3, h4, h5⟩ =>
        ⟨k, hk, v, hv, hp, si, hsi, c, h1, h2, (hfn_iff i ti w k v si hsi c).mpr h3, h4, h5⟩,
       fun ⟨k, hk, v, hv, hp, si, hsi, c, h1, h2, h3, h4, h5⟩ =>
        ⟨k, v, hk, hv, hp, si, hsi, c, h1, h2, (hfn_iff i ti w k v si hsi c).mp h3, h4, h5⟩⟩)

/-- ReqBound ω₁ RE Test Pat code t prev y z: z bounds all requirements indexed ≤ y. -/
def ReqBound (hM : M ⊨ ZFC) (ω₁ RE Test Pat code t prev y z : M) : Prop :=
  (∀ s rt rq : M, Mem s t → App RE t rt → App rt (pair emp s) rq → (rq = y ∨ Mem rq y) →
    ∀ hs : M, App prev s hs → FuncOn hs ω₁ ω₁ → ∀ v : M, App hs y v → Mem v z) ∧
  (∀ s B rt rq : M, Mem s (funSpace hM om t) → Mem B Test →
    App RE t rt → App rt (pair one_M (pair s B)) rq → (rq = y ∨ Mem rq y) →
    ∀ p : M, Mem p Pat → (∀ k v : M, Mem (pair k v) p → v = y ∨ Mem v y) →
    ∀ T : M, Mem T Test → TestMatch_M ω₁ B s prev p T →
    ∀ c : M, App code T c → Mem c z)

/-- Formula for ReqBound (params: ω₁, RE, Test, Pat, code, t, prev, y, z). -/
noncomputable def isReqBoundFm : L.BoundedFormula Empty 9 :=
  (andF
    (allIn (varT 5) fun s => allF fun rt => allF fun rq =>
      impF (app (varT 1) (varT 5) (varT rt))
      (impF (app (varT rt) (pairT empT (varT s)) (varT rq))
      (impF (orF (eqF (varT rq) (varT 7)) (memF (varT rq) (varT 7)))
      (allF fun hs => impF (app (varT 6) (varT s) (varT hs))
        (impF (embedFm funcOnFm (![⟨12, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩] : Fin 3 → Fin 13))
              (allF fun v => impF (app (varT hs) (varT 7) (varT v)) (memF (varT v) (varT 8))))))))
    (allF fun s => allIn (varT 2) fun B =>
      impF (embedFm isSeqToFm (![⟨9, by omega⟩, ⟨5, by omega⟩] : Fin 2 → Fin 11))
      (allF fun rt => impF (app (varT 1) (varT 5) (varT rt))
      (allF fun rq => impF (app (varT rt) (pairT (powT empT) (pairT (varT s) (varT B))) (varT rq))
      (impF (orF (eqF (varT rq) (varT 7)) (memF (varT rq) (varT 7)))
      (allIn (varT 3) fun p =>
        impF (allF fun k => allF fun v =>
                impF (memF (pairT (varT k) (varT v)) (varT p))
                     (orF (eqF (varT v) (varT 7)) (memF (varT v) (varT 7))))
        (allIn (varT 2) fun T =>
          impF (embedFm isTestMatchFm (![⟨0, by omega⟩, ⟨10, by omega⟩, ⟨9, by omega⟩, ⟨6, by omega⟩, ⟨13, by omega⟩, ⟨14, by omega⟩] : Fin 6 → Fin 15))
               (allF fun c => impF (app (varT 4) (varT T) (varT c)) (memF (varT c) (varT 8)))))))))) 9

lemma realize_isReqBoundFm (hM : M ⊨ ZFC) (ω₁ RE Test Pat code t prev y z : M) :
    isReqBoundFm.Realize Empty.elim ![ω₁, RE, Test, Pat, code, t, prev, y, z] ↔
      ReqBound hM ω₁ RE Test Pat code t prev y z := by
  have hone_eq : (one_M : M) = pow emp := rfl
  let ps : Fin 9 → M := ![ω₁, RE, Test, Pat, code, t, prev, y, z]
  have hps0 : ps ⟨0, by omega⟩ = ω₁ := rfl
  have hps1 : ps ⟨1, by omega⟩ = RE := rfl
  have hps2 : ps ⟨2, by omega⟩ = Test := rfl
  have hps3 : ps ⟨3, by omega⟩ = Pat := rfl
  have hps4 : ps ⟨4, by omega⟩ = code := rfl
  have hps5 : ps ⟨5, by omega⟩ = t := rfl
  have hps6 : ps ⟨6, by omega⟩ = prev := rfl
  have hps7 : ps ⟨7, by omega⟩ = y := rfl
  have hps8 : ps ⟨8, by omega⟩ = z := rfl
  change isReqBoundFm.Realize Empty.elim ps ↔ _
  simp only [isReqBoundFm, allIn, Nat.succ_eq_add_one, Nat.reduceAdd,
    realize_andF, realize_allF, realize_impF, realize_memF, realize_app,
    realize_pairT, realize_empT, realize_powT, realize_orF, realize_eqF,
    realize_embedFm,
    realize_varT_lt (show (1:ℕ) < 12 by omega), realize_varT_lt (show (2:ℕ) < 15 by omega),
    realize_varT_lt (show (3:ℕ) < 14 by omega), realize_varT_lt (show (4:ℕ) < 16 by omega),
    realize_varT_lt (show (5:ℕ) < 12 by omega), realize_varT_lt (show (6:ℕ) < 13 by omega),
    realize_varT_lt (show (7:ℕ) < 16 by omega), realize_varT_lt (show (8:ℕ) < 16 by omega),
    realize_varT_lt (show (9:ℕ) < 13 by omega), realize_varT_lt (show (10:ℕ) < 13 by omega),
    realize_varT_lt (show (11:ℕ) < 13 by omega), realize_varT_lt (show (12:ℕ) < 14 by omega),
    realize_varT_lt (show (13:ℕ) < 16 by omega), realize_varT_lt (show (14:ℕ) < 16 by omega),
    realize_varT_lt (show (15:ℕ) < 16 by omega),
    realize_varT_lt (show (2:ℕ) < 11 by omega), realize_varT_lt (show (5:ℕ) < 10 by omega),
    realize_varT_lt (show (7:ℕ) < 12 by omega), realize_varT_lt (show (7:ℕ) < 13 by omega),
    realize_varT_lt (show (7:ℕ) < 14 by omega), realize_varT_lt (show (8:ℕ) < 14 by omega),
    realize_varT_lt (show (9:ℕ) < 10 by omega), realize_varT_lt (show (9:ℕ) < 12 by omega),
    realize_varT_lt (show (10:ℕ) < 11 by omega), realize_varT_lt (show (10:ℕ) < 12 by omega),
    realize_varT_lt (show (11:ℕ) < 12 by omega), realize_varT_lt (show (11:ℕ) < 13 by omega),
    realize_varT_lt (show (12:ℕ) < 13 by omega), realize_varT_lt (show (12:ℕ) < 14 by omega),
    realize_varT_lt (show (13:ℕ) < 14 by omega), realize_varT_lt (show (14:ℕ) < 15 by omega),
    snoc_lt _ _ (show (1:ℕ) < 12 by omega) (show (1:ℕ) < 11 by omega),
    snoc_lt _ _ (show (1:ℕ) < 11 by omega) (show (1:ℕ) < 10 by omega),
    snoc_lt _ _ (show (1:ℕ) < 10 by omega) (show (1:ℕ) < 9 by omega),
    snoc_lt _ _ (show (2:ℕ) < 15 by omega) (show (2:ℕ) < 14 by omega),
    snoc_lt _ _ (show (2:ℕ) < 14 by omega) (show (2:ℕ) < 13 by omega),
    snoc_lt _ _ (show (2:ℕ) < 13 by omega) (show (2:ℕ) < 12 by omega),
    snoc_lt _ _ (show (2:ℕ) < 12 by omega) (show (2:ℕ) < 11 by omega),
    snoc_lt _ _ (show (2:ℕ) < 11 by omega) (show (2:ℕ) < 10 by omega),
    snoc_lt _ _ (show (2:ℕ) < 10 by omega) (show (2:ℕ) < 9 by omega),
    snoc_lt _ _ (show (3:ℕ) < 14 by omega) (show (3:ℕ) < 13 by omega),
    snoc_lt _ _ (show (3:ℕ) < 13 by omega) (show (3:ℕ) < 12 by omega),
    snoc_lt _ _ (show (3:ℕ) < 12 by omega) (show (3:ℕ) < 11 by omega),
    snoc_lt _ _ (show (3:ℕ) < 11 by omega) (show (3:ℕ) < 10 by omega),
    snoc_lt _ _ (show (3:ℕ) < 10 by omega) (show (3:ℕ) < 9 by omega),
    snoc_lt _ _ (show (4:ℕ) < 16 by omega) (show (4:ℕ) < 15 by omega),
    snoc_lt _ _ (show (4:ℕ) < 15 by omega) (show (4:ℕ) < 14 by omega),
    snoc_lt _ _ (show (4:ℕ) < 14 by omega) (show (4:ℕ) < 13 by omega),
    snoc_lt _ _ (show (4:ℕ) < 13 by omega) (show (4:ℕ) < 12 by omega),
    snoc_lt _ _ (show (4:ℕ) < 12 by omega) (show (4:ℕ) < 11 by omega),
    snoc_lt _ _ (show (4:ℕ) < 11 by omega) (show (4:ℕ) < 10 by omega),
    snoc_lt _ _ (show (4:ℕ) < 10 by omega) (show (4:ℕ) < 9 by omega),
    snoc_lt _ _ (show (5:ℕ) < 12 by omega) (show (5:ℕ) < 11 by omega),
    snoc_lt _ _ (show (5:ℕ) < 11 by omega) (show (5:ℕ) < 10 by omega),
    snoc_lt _ _ (show (5:ℕ) < 10 by omega) (show (5:ℕ) < 9 by omega),
    snoc_lt _ _ (show (6:ℕ) < 13 by omega) (show (6:ℕ) < 12 by omega),
    snoc_lt _ _ (show (6:ℕ) < 12 by omega) (show (6:ℕ) < 11 by omega),
    snoc_lt _ _ (show (6:ℕ) < 11 by omega) (show (6:ℕ) < 10 by omega),
    snoc_lt _ _ (show (6:ℕ) < 10 by omega) (show (6:ℕ) < 9 by omega),
    snoc_lt _ _ (show (7:ℕ) < 16 by omega) (show (7:ℕ) < 15 by omega),
    snoc_lt _ _ (show (7:ℕ) < 15 by omega) (show (7:ℕ) < 14 by omega),
    snoc_lt _ _ (show (7:ℕ) < 14 by omega) (show (7:ℕ) < 13 by omega),
    snoc_lt _ _ (show (7:ℕ) < 13 by omega) (show (7:ℕ) < 12 by omega),
    snoc_lt _ _ (show (7:ℕ) < 12 by omega) (show (7:ℕ) < 11 by omega),
    snoc_lt _ _ (show (7:ℕ) < 11 by omega) (show (7:ℕ) < 10 by omega),
    snoc_lt _ _ (show (7:ℕ) < 10 by omega) (show (7:ℕ) < 9 by omega),
    snoc_lt _ _ (show (8:ℕ) < 16 by omega) (show (8:ℕ) < 15 by omega),
    snoc_lt _ _ (show (8:ℕ) < 15 by omega) (show (8:ℕ) < 14 by omega),
    snoc_lt _ _ (show (8:ℕ) < 14 by omega) (show (8:ℕ) < 13 by omega),
    snoc_lt _ _ (show (8:ℕ) < 13 by omega) (show (8:ℕ) < 12 by omega),
    snoc_lt _ _ (show (8:ℕ) < 12 by omega) (show (8:ℕ) < 11 by omega),
    snoc_lt _ _ (show (8:ℕ) < 11 by omega) (show (8:ℕ) < 10 by omega),
    snoc_lt _ _ (show (8:ℕ) < 10 by omega) (show (8:ℕ) < 9 by omega),
    snoc_lt _ _ (show (9:ℕ) < 13 by omega) (show (9:ℕ) < 12 by omega),
    snoc_lt _ _ (show (9:ℕ) < 12 by omega) (show (9:ℕ) < 11 by omega),
    snoc_lt _ _ (show (9:ℕ) < 11 by omega) (show (9:ℕ) < 10 by omega),
    snoc_lt _ _ (show (10:ℕ) < 13 by omega) (show (10:ℕ) < 12 by omega),
    snoc_lt _ _ (show (10:ℕ) < 12 by omega) (show (10:ℕ) < 11 by omega),
    snoc_lt _ _ (show (11:ℕ) < 13 by omega) (show (11:ℕ) < 12 by omega),
    snoc_lt _ _ (show (12:ℕ) < 14 by omega) (show (12:ℕ) < 13 by omega),
    snoc_lt _ _ (show (13:ℕ) < 16 by omega) (show (13:ℕ) < 15 by omega),
    snoc_lt _ _ (show (13:ℕ) < 15 by omega) (show (13:ℕ) < 14 by omega),
    snoc_lt _ _ (show (14:ℕ) < 16 by omega) (show (14:ℕ) < 15 by omega),
    snoc_eq, hps0, hps1, hps2, hps3, hps4, hps5, hps6, hps7, hps8, ← hone_eq, ReqBound]
  refine and_congr ?_ ?_
  · constructor
    · intro h s rt rq hs hrt hrq hle hsw hwf hfn v hv
      have harg : (fun j : Fin 3 =>
          (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps s) rt) rq) hsw : Fin 13 → M)
            ((![⟨12, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩] : Fin 3 → Fin 13) j)) = ![hsw, ω₁, ω₁] := by
        funext j; fin_cases j <;> simp [snoc_lt, snoc_eq] <;> first | exact hps0 | rfl
      exact h s hs rt rq hrt hrq hle hsw hwf (by rw [harg]; exact (realize_funcOnFm hsw ω₁ ω₁).mpr hfn) v hv
    · intro h s hs rt rq hrt hrq hle hsw hwf hfn v hv
      have harg : (fun j : Fin 3 =>
          (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps s) rt) rq) hsw : Fin 13 → M)
            ((![⟨12, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩] : Fin 3 → Fin 13) j)) = ![hsw, ω₁, ω₁] := by
        funext j; fin_cases j <;> simp [snoc_lt, snoc_eq] <;> first | exact hps0 | rfl
      exact h s rt rq hs hrt hrq hle hsw hwf ((realize_funcOnFm hsw ω₁ ω₁).mp (by rwa [harg] at hfn)) v hv
  · have hseq_iff : ∀ (s B : M),
        isSeqToFm.Realize Empty.elim
          (fun j : Fin 2 =>
            (Fin.snoc (Fin.snoc ps s) B : Fin 11 → M)
              ((![⟨9, by omega⟩, ⟨5, by omega⟩] : Fin 2 → Fin 11) j)) ↔ Mem s (funSpace hM om t) :=
      fun s B => by
        have harg : (fun j : Fin 2 =>
            (Fin.snoc (Fin.snoc ps s) B : Fin 11 → M)
              ((![⟨9, by omega⟩, ⟨5, by omega⟩] : Fin 2 → Fin 11) j)) = ![s, t] := by
          funext j; fin_cases j <;> simp [snoc_lt, snoc_eq] <;> first | exact hps5 | rfl
        exact (Iff.of_eq (congrArg (isSeqToFm.Realize Empty.elim) harg)).trans (realize_isSeqToFm hM s t)
    have htm_iff : ∀ (s B rt rq p T : M),
        isTestMatchFm.Realize Empty.elim
          (fun j : Fin 6 =>
            (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps s) B) rt) rq) p) T : Fin 15 → M)
              ((![⟨0, by omega⟩, ⟨10, by omega⟩, ⟨9, by omega⟩, ⟨6, by omega⟩, ⟨13, by omega⟩, ⟨14, by omega⟩] : Fin 6 → Fin 15) j)) ↔
          TestMatch_M ω₁ B s prev p T :=
      fun s B rt rq p T => by
        have harg : (fun j : Fin 6 =>
            (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps s) B) rt) rq) p) T : Fin 15 → M)
              ((![⟨0, by omega⟩, ⟨10, by omega⟩, ⟨9, by omega⟩, ⟨6, by omega⟩, ⟨13, by omega⟩, ⟨14, by omega⟩] : Fin 6 → Fin 15) j)) =
            ![ω₁, B, s, prev, p, T] := by
          funext j; fin_cases j <;> simp [snoc_lt, snoc_eq] <;> first | exact hps0 | exact hps6 | rfl
        exact (Iff.of_eq (congrArg (isTestMatchFm.Realize Empty.elim) harg)).trans (realize_isTestMatchFm ω₁ B s prev p T)
    constructor
    · intro h s B rt rq hs hB hrt hrq hle p hp hpy T hT htm c hc
      exact h s B hB ((hseq_iff s B).mpr hs) rt hrt rq hrq hle p hp hpy T hT
        ((htm_iff s B rt rq p T).mpr htm) c hc
    · intro h s B hB hs rt hrt rq hrq hle p hp hpy T hT htm c hc
      exact h s B rt rq ((hseq_iff s B).mp hs) hB hrt hrq hle p hp hpy T hT
        ((htm_iff s B rt rq p T).mp htm) c hc

/-! ### Row construction via transfinite recursion on ω₂ -/

lemma rows_exists (hM : M ⊨ ZFC) {ω₁ ω₂ e_ch code : M}
    (hω₁ : IsHartogs om ω₁) (hω₂ : IsHartogs ω₁ ω₂)
    (he : BijOn_M e_ch ω₁ (pow om)) (hcode : InjOn_M code (Test_M hM ω₁) ω₁) :
    ∃ H : M, FuncOn H ω₂ (funSpace hM ω₁ ω₁) ∧
      (∀ s t : M, Mem s ω₂ → Mem t ω₂ → Mem s t →
        ∃ b : M, Mem b ω₁ ∧ ∀ y : M, Mem y ω₁ → (b = y ∨ Mem b y) →
          val (val H s) y ≠ val (val H t) y ∧ Mem (val (val H s) y) (val (val H t) y)) ∧
      (∀ t s B : M, Mem t ω₂ → FuncOn s om t → Mem B (Test_M hM ω₁) →
        ∃ b : M, Mem b ω₁ ∧ ∀ y : M, Mem y ω₁ → (b = y ∨ Mem b y) →
          ∀ p : M, Mem p (Pat_M hM ω₁) → (∀ k v : M, Mem (pair k v) p → v = y ∨ Mem v y) →
          ∀ T : M, Mem T (Test_M hM ω₁) →
            (∀ i : M, Mem i om → ∀ w : M, Mem w (val T i) ↔
              Mem w (val B i) ∨ ∃ k v : M, Mem k om ∧ Mem v ω₁ ∧ Mem (pair k v) p ∧
                w = pair k (pair v (val (val H (val s i)) v))) →
            Mem (val code T) (val (val H t) y)) := by
  let Tag := Tag_M hM ω₁
  let finTag := finsetSet hM Tag
  let Test := Test_M hM ω₁
  let Pat := Pat_M hM ω₁
  let seqs := funSpace hM ω₁ ω₁
  obtain ⟨RE, hRE, hRE_inj⟩ := req_emb_family_exists hM hω₁ hω₂ he
  obtain ⟨ch, hch, hch_spec⟩ := choice_fn hM ω₁
  have hchf := ((mem_funSpace_iff hM _ ω₁ ch).mp hch).2
  have h01 : Mem emp ω₁ := ord_trans hω₁.1 (om_lt_ω₁ hM hω₁) emp (om_zero hM)
  have hsucc_ω₁ : ∀ x : M, Mem x ω₁ → Mem (succ hM x) ω₁ := fun x hx => by
    rcases ord_trichotomy_all hM (ord_succ hM (ord_mem_isOrd hM hω₁.1 hx)) hω₁.1 with he | hlt | hgt
    · exact (hω₁.2.1 (he ▸ countable_Iic_ω₁ hM hω₁ hx)).elim
    · exact hlt
    · rcases (mem_succ_iff hM x ω₁).mp hgt with h | he
      · exact (not_mem_self hM ω₁ (ord_trans hω₁.1 hx ω₁ h)).elim
      · exact (not_mem_self hM x (he ▸ hx)).elim
  let G (t prev ht : M) : Prop :=
    Mem ht seqs ∧
    ∀ y : M, Mem y ω₁ → ∃ S : M,
      (∀ z : M, Mem z S ↔ Mem z ω₁ ∧ ReqBound hM ω₁ RE Test Pat code t prev y z) ∧
      ∃ v : M, App ch S v ∧ App ht y v
  -- Params: 0=ω₁, 1=RE, 2=Test, 3=Pat, 4=code, 5=seqs, 6=ch; t=7, prev=8, ht=9.
  let GFm : L.BoundedFormula Empty 10 :=
    (andF (memF (varT 9) (varT 5))
          (allIn (varT 0) fun y => exF fun S =>
            andF (allF fun z => iffF (memF (varT z) (varT S))
                    (andF (memF (varT z) (varT 0))
                          (embedFm isReqBoundFm (![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩,
                            ⟨4, by omega⟩, ⟨7, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩] : Fin 9 → Fin 13))))
                 (exF fun v => andF (app (varT 6) (varT S) (varT v)) (app (varT 9) (varT y) (varT v))))) 10
  have hG_real : ∀ t prev ht : M,
      GFm.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc ![ω₁, RE, Test, Pat, code, seqs, ch] t) prev) ht) ↔
        G t prev ht := fun t prev ht => by
    let xs : Fin 10 → M := Fin.snoc (Fin.snoc (Fin.snoc ![ω₁, RE, Test, Pat, code, seqs, ch] t) prev) ht
    have hx0 : xs ⟨0, by omega⟩ = ω₁ := rfl
    have hx1 : xs ⟨1, by omega⟩ = RE := rfl
    have hx2 : xs ⟨2, by omega⟩ = Test := rfl
    have hx3 : xs ⟨3, by omega⟩ = Pat := rfl
    have hx4 : xs ⟨4, by omega⟩ = code := rfl
    have hx5 : xs ⟨5, by omega⟩ = seqs := rfl
    have hx6 : xs ⟨6, by omega⟩ = ch := rfl
    have hx7 : xs ⟨7, by omega⟩ = t := rfl
    have hx8 : xs ⟨8, by omega⟩ = prev := rfl
    have hx9 : xs ⟨9, by omega⟩ = ht := rfl
    change GFm.Realize Empty.elim xs ↔ _
    simp only [GFm, allIn, exF, Nat.succ_eq_add_one, Nat.reduceAdd,
      realize_andF, realize_memF, realize_allF, realize_impF, BoundedFormula.realize_ex,
      realize_iffF, realize_embedFm, realize_app,
      realize_varT_lt (show (0:ℕ) < 11 by omega), realize_varT_lt (show (0:ℕ) < 13 by omega),
      realize_varT_lt (show (5:ℕ) < 10 by omega),
      realize_varT_lt (show (6:ℕ) < 13 by omega),
      realize_varT_lt (show (9:ℕ) < 10 by omega), realize_varT_lt (show (9:ℕ) < 13 by omega),
      realize_varT_lt (show (10:ℕ) < 11 by omega), realize_varT_lt (show (10:ℕ) < 13 by omega),
      realize_varT_lt (show (11:ℕ) < 13 by omega), realize_varT_lt (show (12:ℕ) < 13 by omega),
      snoc_lt _ _ (show (0:ℕ) < 13 by omega) (show (0:ℕ) < 12 by omega),
      snoc_lt _ _ (show (0:ℕ) < 12 by omega) (show (0:ℕ) < 11 by omega),
      snoc_lt _ _ (show (0:ℕ) < 11 by omega) (show (0:ℕ) < 10 by omega),
      snoc_lt _ _ (show (6:ℕ) < 13 by omega) (show (6:ℕ) < 12 by omega),
      snoc_lt _ _ (show (6:ℕ) < 12 by omega) (show (6:ℕ) < 11 by omega),
      snoc_lt _ _ (show (6:ℕ) < 11 by omega) (show (6:ℕ) < 10 by omega),
      snoc_lt _ _ (show (9:ℕ) < 13 by omega) (show (9:ℕ) < 12 by omega),
      snoc_lt _ _ (show (9:ℕ) < 12 by omega) (show (9:ℕ) < 11 by omega),
      snoc_lt _ _ (show (9:ℕ) < 11 by omega) (show (9:ℕ) < 10 by omega),
      snoc_lt _ _ (show (10:ℕ) < 13 by omega) (show (10:ℕ) < 12 by omega),
      snoc_lt _ _ (show (10:ℕ) < 12 by omega) (show (10:ℕ) < 11 by omega),
      snoc_lt _ _ (show (11:ℕ) < 13 by omega) (show (11:ℕ) < 12 by omega),
      snoc_eq, hx0, hx5, hx6, hx9, G]
    refine and_congr_right fun _ => forall_congr' fun y => imp_congr_right fun _ =>
      exists_congr fun S => and_congr (forall_congr' fun z => iff_congr Iff.rfl (and_congr_right fun _ => ?_)) Iff.rfl
    have harg : (fun j : Fin 9 =>
        (Fin.snoc (Fin.snoc (Fin.snoc xs y) S) z : Fin 13 → M)
          ((![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩,
            ⟨4, by omega⟩, ⟨7, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩] : Fin 9 → Fin 13) j)) =
        ![ω₁, RE, Test, Pat, code, t, prev, y, z] := by
      funext j; fin_cases j <;> simp [snoc_lt, snoc_eq] <;>
        first | exact hx0 | exact hx1 | exact hx2 | exact hx3 | exact hx4 | exact hx7 | exact hx8 | rfl
    exact (Iff.of_eq (congrArg (isReqBoundFm.Realize Empty.elim) harg)).trans
      (realize_isReqBoundFm hM ω₁ RE Test Pat code t prev y z)
  -- Nonemptiness of S(t, prev, y) for any t ∈ ω₂, hprev, y ∈ ω₁:
  have hS_exists : ∀ t prev y : M, Mem t ω₂ →
      (∀ s : M, Mem s t → ∃! w : M, App prev s w) → Mem y ω₁ →
      ∃ S : M, (∀ z : M, Mem z S ↔ Mem z ω₁ ∧ ReqBound hM ω₁ RE Test Pat code t prev y z) ∧
        Mem S (pow ω₁) ∧ S ≠ emp := by
    intro t prev y ht hprev hy
    obtain ⟨S, hS0_raw⟩ := sep_exists hM isReqBoundFm ![ω₁, RE, Test, Pat, code, t, prev, y] ω₁
    have hS0 : ∀ z : M, Mem z S ↔ Mem z ω₁ ∧ ReqBound hM ω₁ RE Test Pat code t prev y z := fun z =>
      (hS0_raw z).trans (and_congr_right fun _ => by
        have he : Fin.snoc ![ω₁, RE, Test, Pat, code, t, prev, y] z = ![ω₁, RE, Test, Pat, code, t, prev, y, z] := by
          funext j; fin_cases j <;> rfl
        rw [he]; exact realize_isReqBoundFm hM ω₁ RE Test Pat code t prev y z)
    -- Show S is nonempty via upper_bound_ω₁ on Qy × Py!
    have hREt : InjOn_M (val RE t) (Req_M hM ω₁ t) ω₁ := hRE_inj t ht
    obtain ⟨Qy, hQy⟩ := preimage_exists hM (val RE t) (Req_M hM ω₁ t) ω₁ (succ hM y) hREt.1
    have hQy_c : Countable_M Qy := by
      obtain ⟨fc, hfcm, hfv⟩ := restrict_exists hM (val RE t) (Req_M hM ω₁ t) ω₁ Qy hREt.1
        (fun q hq => ((hQy q).mp hq).1)
      have hfcf := ((mem_funSpace_iff hM Qy ω₁ fc).mp hfcm).2
      have hfc_inj : InjOn_M fc Qy (succ hM y) :=
        ⟨fun q hq => ⟨val fc q, by rw [hfv q hq]; exact ((hQy q).mp hq).2,
          app_val_of_funcOn hfcf hq, fun z hz => (val_eq_of_app hfcf hq hz).symm⟩,
         fun q1 h1 q2 h2 z _ a1 a2 => by
          have e1 : z = val (val RE t) q1 := (val_eq_of_app hfcf h1 a1).symm.trans (hfv q1 h1)
          have e2 : z = val (val RE t) q2 := (val_eq_of_app hfcf h2 a2).symm.trans (hfv q2 h2)
          exact hREt.2 q1 ((hQy q1).mp h1).1 q2 ((hQy q2).mp h2).1 (val (val RE t) q1)
            (val_mem_cod hREt.1 ((hQy q1).mp h1).1) (app_val_of_funcOn hREt.1 ((hQy q1).mp h1).1)
            ((e1.symm.trans e2) ▸ app_val_of_funcOn hREt.1 ((hQy q2).mp h2).1)⟩
      exact countable_of_inj hM ⟨fc, hfc_inj⟩ (countable_Iic_ω₁ hM hω₁ hy)
    obtain ⟨Py, hPy, hPy_c⟩ := countable_patterns_1170 hM hω₁ hy
    let idx := prod hM Qy Py
    have hidx_c : Countable_M idx := countable_prod hM hQy_c hPy_c
    have hone_ne : (emp : M) ≠ one_M := fun h =>
      ax_emptyset hM emp (h.symm ▸ (mem_one_iff hM emp).mpr rfl)
    -- Params: 0=ω₁, 1=Test, 2=code, 3=t, 4=prev, 5=y; zp=6, b=7.
    let bp (q p b : M) : Prop :=
      (∀ s : M, Mem s t → q = pair emp s →
        ∀ hs : M, App prev s hs → FuncOn hs ω₁ ω₁ → ∀ v : M, App hs y v → Mem v b) ∧
      (∀ s B : M, Mem B Test → q = pair one_M (pair s B) → Mem s (funSpace hM om t) →
        ∀ T : M, Mem T Test → TestMatch_M ω₁ B s prev p T →
        ∀ c : M, App code T c → Mem c b)
    let bFm : L.BoundedFormula Empty 8 :=
      (exF fun q => exF fun p => andF (eqF (varT 6) (pairT (varT q) (varT p)))
        (andF
          (allIn (varT 3) fun s => impF (eqF (varT 8) (pairT empT (varT s)))
            (allF fun hs => impF (app (varT 4) (varT s) (varT hs))
              (impF (embedFm funcOnFm (![⟨11, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩] : Fin 3 → Fin 12))
                    (allF fun v => impF (app (varT hs) (varT 5) (varT v)) (memF (varT v) (varT 7))))))
          (allF fun s => allIn (varT 1) fun B =>
            impF (eqF (varT 8) (pairT (powT empT) (pairT (varT s) (varT B))))
            (impF (embedFm isSeqToFm (![⟨10, by omega⟩, ⟨3, by omega⟩] : Fin 2 → Fin 12))
            (allIn (varT 1) fun T =>
              impF (embedFm isTestMatchFm (![⟨0, by omega⟩, ⟨11, by omega⟩, ⟨10, by omega⟩, ⟨4, by omega⟩, ⟨9, by omega⟩, ⟨12, by omega⟩] : Fin 6 → Fin 13))
                   (allF fun c => impF (app (varT 2) (varT T) (varT c)) (memF (varT c) (varT 7)))))))) 8
    obtain ⟨g, hgf, hgv⟩ := choose_witness_fun hM idx ω₁ bFm ![ω₁, Test, code, t, prev, y]
      (fun zp b => ∃ q p : M, zp = pair q p ∧ bp q p b)
      (fun zp b => by
        let ps : Fin 6 → M := ![ω₁, Test, code, t, prev, y]
        have hps0 : ps ⟨0, by omega⟩ = ω₁ := rfl
        have hps1 : ps ⟨1, by omega⟩ = Test := rfl
        have hps2 : ps ⟨2, by omega⟩ = code := rfl
        have hps3 : ps ⟨3, by omega⟩ = t := rfl
        have hps4 : ps ⟨4, by omega⟩ = prev := rfl
        have hps5 : ps ⟨5, by omega⟩ = y := rfl
        change bFm.Realize Empty.elim (Fin.snoc (Fin.snoc ps zp) b) ↔ _
        simp only [bFm, exF, allIn, Nat.succ_eq_add_one, Nat.reduceAdd,
          BoundedFormula.realize_ex, realize_andF, realize_eqF, realize_pairT,
          realize_allF, realize_impF, realize_memF, realize_empT, realize_powT,
          realize_app, realize_embedFm,
          realize_varT_lt (show (1:ℕ) < 12 by omega), realize_varT_lt (show (1:ℕ) < 13 by omega),
          realize_varT_lt (show (2:ℕ) < 14 by omega),
          realize_varT_lt (show (3:ℕ) < 11 by omega), realize_varT_lt (show (4:ℕ) < 12 by omega),
          realize_varT_lt (show (5:ℕ) < 13 by omega), realize_varT_lt (show (6:ℕ) < 10 by omega),
          realize_varT_lt (show (7:ℕ) < 13 by omega), realize_varT_lt (show (7:ℕ) < 14 by omega),
          realize_varT_lt (show (8:ℕ) < 11 by omega), realize_varT_lt (show (8:ℕ) < 12 by omega),
          realize_varT_lt (show (8:ℕ) < 10 by omega),
          realize_varT_lt (show (9:ℕ) < 10 by omega),
          realize_varT_lt (show (10:ℕ) < 11 by omega), realize_varT_lt (show (10:ℕ) < 12 by omega),
          realize_varT_lt (show (11:ℕ) < 12 by omega), realize_varT_lt (show (11:ℕ) < 13 by omega),
          realize_varT_lt (show (12:ℕ) < 13 by omega), realize_varT_lt (show (12:ℕ) < 14 by omega),
          realize_varT_lt (show (13:ℕ) < 14 by omega), realize_varT_lt (show (14:ℕ) < 15 by omega),
          snoc_lt _ _ (show (1:ℕ) < 13 by omega) (show (1:ℕ) < 12 by omega),
          snoc_lt _ _ (show (1:ℕ) < 12 by omega) (show (1:ℕ) < 11 by omega),
          snoc_lt _ _ (show (1:ℕ) < 11 by omega) (show (1:ℕ) < 10 by omega),
          snoc_lt _ _ (show (1:ℕ) < 10 by omega) (show (1:ℕ) < 9 by omega),
          snoc_lt _ _ (show (1:ℕ) < 9 by omega) (show (1:ℕ) < 8 by omega),
          snoc_lt _ _ (show (1:ℕ) < 8 by omega) (show (1:ℕ) < 7 by omega),
          snoc_lt _ _ (show (1:ℕ) < 7 by omega) (show (1:ℕ) < 6 by omega),
          snoc_lt _ _ (show (2:ℕ) < 14 by omega) (show (2:ℕ) < 13 by omega),
          snoc_lt _ _ (show (2:ℕ) < 13 by omega) (show (2:ℕ) < 12 by omega),
          snoc_lt _ _ (show (2:ℕ) < 12 by omega) (show (2:ℕ) < 11 by omega),
          snoc_lt _ _ (show (2:ℕ) < 11 by omega) (show (2:ℕ) < 10 by omega),
          snoc_lt _ _ (show (2:ℕ) < 10 by omega) (show (2:ℕ) < 9 by omega),
          snoc_lt _ _ (show (2:ℕ) < 9 by omega) (show (2:ℕ) < 8 by omega),
          snoc_lt _ _ (show (2:ℕ) < 8 by omega) (show (2:ℕ) < 7 by omega),
          snoc_lt _ _ (show (2:ℕ) < 7 by omega) (show (2:ℕ) < 6 by omega),
          snoc_lt _ _ (show (3:ℕ) < 11 by omega) (show (3:ℕ) < 10 by omega),
          snoc_lt _ _ (show (3:ℕ) < 10 by omega) (show (3:ℕ) < 9 by omega),
          snoc_lt _ _ (show (3:ℕ) < 9 by omega) (show (3:ℕ) < 8 by omega),
          snoc_lt _ _ (show (3:ℕ) < 8 by omega) (show (3:ℕ) < 7 by omega),
          snoc_lt _ _ (show (3:ℕ) < 7 by omega) (show (3:ℕ) < 6 by omega),
          snoc_lt _ _ (show (4:ℕ) < 12 by omega) (show (4:ℕ) < 11 by omega),
          snoc_lt _ _ (show (4:ℕ) < 11 by omega) (show (4:ℕ) < 10 by omega),
          snoc_lt _ _ (show (4:ℕ) < 10 by omega) (show (4:ℕ) < 9 by omega),
          snoc_lt _ _ (show (4:ℕ) < 9 by omega) (show (4:ℕ) < 8 by omega),
          snoc_lt _ _ (show (4:ℕ) < 8 by omega) (show (4:ℕ) < 7 by omega),
          snoc_lt _ _ (show (4:ℕ) < 7 by omega) (show (4:ℕ) < 6 by omega),
          snoc_lt _ _ (show (5:ℕ) < 13 by omega) (show (5:ℕ) < 12 by omega),
          snoc_lt _ _ (show (5:ℕ) < 12 by omega) (show (5:ℕ) < 11 by omega),
          snoc_lt _ _ (show (5:ℕ) < 11 by omega) (show (5:ℕ) < 10 by omega),
          snoc_lt _ _ (show (5:ℕ) < 10 by omega) (show (5:ℕ) < 9 by omega),
          snoc_lt _ _ (show (5:ℕ) < 9 by omega) (show (5:ℕ) < 8 by omega),
          snoc_lt _ _ (show (5:ℕ) < 8 by omega) (show (5:ℕ) < 7 by omega),
          snoc_lt _ _ (show (5:ℕ) < 7 by omega) (show (5:ℕ) < 6 by omega),
          snoc_lt _ _ (show (6:ℕ) < 10 by omega) (show (6:ℕ) < 9 by omega),
          snoc_lt _ _ (show (6:ℕ) < 9 by omega) (show (6:ℕ) < 8 by omega),
          snoc_lt _ _ (show (6:ℕ) < 8 by omega) (show (6:ℕ) < 7 by omega),
          snoc_lt _ _ (show (7:ℕ) < 14 by omega) (show (7:ℕ) < 13 by omega),
          snoc_lt _ _ (show (7:ℕ) < 13 by omega) (show (7:ℕ) < 12 by omega),
          snoc_lt _ _ (show (7:ℕ) < 12 by omega) (show (7:ℕ) < 11 by omega),
          snoc_lt _ _ (show (7:ℕ) < 11 by omega) (show (7:ℕ) < 10 by omega),
          snoc_lt _ _ (show (7:ℕ) < 10 by omega) (show (7:ℕ) < 9 by omega),
          snoc_lt _ _ (show (7:ℕ) < 9 by omega) (show (7:ℕ) < 8 by omega),
          snoc_lt _ _ (show (8:ℕ) < 12 by omega) (show (8:ℕ) < 11 by omega),
          snoc_lt _ _ (show (8:ℕ) < 11 by omega) (show (8:ℕ) < 10 by omega),
          snoc_lt _ _ (show (8:ℕ) < 10 by omega) (show (8:ℕ) < 9 by omega),
          snoc_lt _ _ (show (10:ℕ) < 12 by omega) (show (10:ℕ) < 11 by omega),
          snoc_lt _ _ (show (11:ℕ) < 13 by omega) (show (11:ℕ) < 12 by omega),
          snoc_lt _ _ (show (12:ℕ) < 14 by omega) (show (12:ℕ) < 13 by omega),
          snoc_eq, hps1, hps2, hps3, hps4, hps5, ← (rfl : (one_M : M) = pow emp), bp]
        refine exists_congr fun q => exists_congr fun p => and_congr_right fun _ => and_congr ?_ ?_
        · refine forall_congr' fun s => imp_congr_right fun _ => imp_congr_right fun _ =>
            forall_congr' fun hs => imp_congr_right fun _ => imp_congr ?_ Iff.rfl
          have harg : (fun j : Fin 3 =>
              (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps zp) b) q) p) s) hs : Fin 12 → M)
                ((![⟨11, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩] : Fin 3 → Fin 12) j)) = ![hs, ω₁, ω₁] := by
            funext j; fin_cases j <;> simp [snoc_lt, snoc_eq] <;> first | exact hps0 | rfl
          exact (Iff.of_eq (congrArg (funcOnFm.Realize Empty.elim) harg)).trans (realize_funcOnFm hs ω₁ ω₁)
        · refine forall_congr' fun s => forall_congr' fun B => imp_congr_right fun _ =>
            imp_congr_right fun _ => imp_congr ?_ ?_
          · have harg : (fun j : Fin 2 =>
                (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps zp) b) q) p) s) B : Fin 12 → M)
                  ((![⟨10, by omega⟩, ⟨3, by omega⟩] : Fin 2 → Fin 12) j)) = ![s, t] := by
              funext j; fin_cases j <;> simp [snoc_lt, snoc_eq] <;> first | exact hps3 | rfl
            exact (Iff.of_eq (congrArg (isSeqToFm.Realize Empty.elim) harg)).trans (realize_isSeqToFm hM s t)
          · refine forall_congr' fun T => imp_congr_right fun _ => imp_congr ?_ Iff.rfl
            have harg : (fun j : Fin 6 =>
                (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps zp) b) q) p) s) B) T : Fin 13 → M)
                  ((![⟨0, by omega⟩, ⟨11, by omega⟩, ⟨10, by omega⟩, ⟨4, by omega⟩, ⟨9, by omega⟩, ⟨12, by omega⟩] : Fin 6 → Fin 13) j)) =
                ![ω₁, B, s, prev, p, T] := by
              funext j; fin_cases j <;> simp [snoc_lt, snoc_eq] <;> first | exact hps0 | exact hps4 | rfl
            exact (Iff.of_eq (congrArg (isTestMatchFm.Realize Empty.elim) harg)).trans (realize_isTestMatchFm ω₁ B s prev p T))
      (fun zp hzp => by
        obtain ⟨q, p, _, _, rfl⟩ := (mem_prod_iff hM Qy Py zp).mp hzp
        by_cases h1 : ∃ s : M, Mem s t ∧ q = pair emp s ∧ ∃ hs : M, App prev s hs ∧ FuncOn hs ω₁ ω₁
        · obtain ⟨s, hst, rfl, hs, hps, hhs⟩ := h1
          have hvy := val_mem_cod hhs hy
          refine ⟨succ hM (val hs y), hsucc_ω₁ _ hvy, pair emp s, p, rfl, ?_, ?_⟩
          · intro s' hs' he hs'w hps' _ v hv
            obtain ⟨_, hs_eq⟩ := (ax_pair_inj hM _ _ _ _).mp he; subst hs_eq
            have hhs_eq : hs'w = hs := (hprev s hst).unique hps' hps; subst hhs_eq
            exact (mem_succ_iff hM _ v).mpr (Or.inr (val_eq_of_app hhs hy hv).symm)
          · intro _ _ _ he _ _ _ _ _ _
            exact (hone_ne ((ax_pair_inj hM _ _ _ _).mp he).1).elim
        · by_cases h2 : ∃ s B : M, Mem B Test ∧ q = pair one_M (pair s B) ∧ Mem s (funSpace hM om t) ∧
              ∃ T : M, Mem T Test ∧ TestMatch_M ω₁ B s prev p T
          · obtain ⟨s, B, hB, rfl, hsm, T, hT, htm⟩ := h2
            have hcm := val_mem_cod hcode.1 hT
            refine ⟨succ hM (val code T), hsucc_ω₁ _ hcm, pair one_M (pair s B), p, rfl, ?_, ?_⟩
            · intro _ _ he _ _ _ _ _
              exact (hone_ne ((ax_pair_inj hM _ _ _ _).mp he).1.symm).elim
            · intro s' B' _ he hsm' T' hT' htm' c hc
              obtain ⟨_, he2⟩ := (ax_pair_inj hM _ _ _ _).mp he
              obtain ⟨hs_eq, hB_eq⟩ := (ax_pair_inj hM _ _ _ _).mp he2
              subst hs_eq; subst hB_eq
              have hT_eq : T' = T := by
                refine fun_ext_graph hM hT' hT fun i hi => ax_ext hM _ _ fun w => ?_
                have hT'f := ((mem_funSpace_iff hM om finTag T').mp hT').2
                have hTf := ((mem_funSpace_iff hM om finTag T).mp hT).2
                rw [htm' i _ hi (app_val_of_funcOn hT'f hi) w, htm i _ hi (app_val_of_funcOn hTf hi) w]
              subst hT_eq
              exact (mem_succ_iff hM _ c).mpr (Or.inr (val_eq_of_app hcode.1 hT hc).symm)
          · exact ⟨emp, h01, q, p, rfl,
              fun s hs he hsw hps hhs _ _ => (h1 ⟨s, hs, he, hsw, hps, hhs⟩).elim,
              fun s B hB he hsm T hT htm _ _ => (h2 ⟨s, B, hB, he, hsm, T, hT, htm⟩).elim⟩)
    obtain ⟨z, hz_ω₁, hz_bd⟩ := upper_bound_ω₁ hM hω₁ hidx_c hgf
    have hzS : Mem z S := (hS0 z).mpr ⟨hz_ω₁,
      fun s rt rq hs hrt hrq hle hsw hps hhs v hv => by
        have hq_m : Mem (pair emp s) (Req_M hM ω₁ t) := (mem_sum_iff hM t _ _).mpr (Or.inl ⟨s, hs, rfl⟩)
        have hrt_eq : rt = val RE t := (val_eq_of_app hRE ht hrt).symm; subst hrt_eq
        have hrq_eq : rq = val (val RE t) (pair emp s) := (val_eq_of_app hREt.1 hq_m hrq).symm; subst hrq_eq
        have hq_Qy : Mem (pair emp s) Qy := (hQy _).mpr ⟨hq_m, (mem_succ_iff hM y _).mpr (hle.elim Or.inr Or.inl)⟩
        have h0_Py : Mem emp Py := (hPy emp).mpr ⟨(mem_finsetSet_iff hM _ emp).mpr (finset_emp hM _),
          fun _ _ h => (ax_emptyset hM _ h).elim⟩
        have hzp : Mem (pair (pair emp s) emp) idx := (pair_mem_prod_iff hM Qy Py _ _).mpr ⟨hq_Qy, h0_Py⟩
        obtain ⟨q', p', he, hbp, _⟩ := hgv _ hzp
        obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp he
        exact ord_trans (ord_mem_isOrd hM hω₁.1 hz_ω₁) (hz_bd _ hzp) v (hbp s hs rfl hsw hps hhs v hv),
      fun s B rt rq hs hB hrt hrq hle p hp hpy T hT htm c hc => by
        have hq_m : Mem (pair one_M (pair s B)) (Req_M hM ω₁ t) :=
          (mem_sum_iff hM t _ _).mpr (Or.inr ⟨pair s B, (pair_mem_prod_iff hM _ _ s B).mpr ⟨hs, hB⟩, rfl⟩)
        have hrt_eq : rt = val RE t := (val_eq_of_app hRE ht hrt).symm; subst hrt_eq
        have hrq_eq : rq = val (val RE t) (pair one_M (pair s B)) := (val_eq_of_app hREt.1 hq_m hrq).symm; subst hrq_eq
        have hq_Qy : Mem (pair one_M (pair s B)) Qy := (hQy _).mpr ⟨hq_m, (mem_succ_iff hM y _).mpr (hle.elim Or.inr Or.inl)⟩
        have hp_Py : Mem p Py := (hPy p).mpr ⟨hp, hpy⟩
        have hzp : Mem (pair (pair one_M (pair s B)) p) idx := (pair_mem_prod_iff hM Qy Py _ _).mpr ⟨hq_Qy, hp_Py⟩
        obtain ⟨q', p', he, _, hbp2⟩ := hgv _ hzp
        obtain ⟨rfl, rfl⟩ := (ax_pair_inj hM _ _ _ _).mp he
        exact ord_trans (ord_mem_isOrd hM hω₁.1 hz_ω₁) (hz_bd _ hzp) c (hbp2 s B hB rfl hs T hT htm c hc)⟩
    exact ⟨S, hS0, (ax_pow hM ω₁ S).mpr fun w hw => ((hS0 w).mp hw).1,
      fun he => ax_emptyset hM z (he ▸ hzS)⟩
  -- Apply transfiniteRec_exists on ω₂!
  obtain ⟨H, hH_att⟩ := transfiniteRec_exists hM ω₂ hω₂.1 GFm
    ![ω₁, RE, Test, Pat, code, seqs, ch] G hG_real
    (fun t prev ht hprev => by
      have htot : ∀ y : M, Mem y ω₁ → ∃! v : M, ∃ S : M,
          (∀ z : M, Mem z S ↔ Mem z ω₁ ∧ ReqBound hM ω₁ RE Test Pat code t prev y z) ∧
          App ch S v := fun y hy => by
        obtain ⟨S, hS, hSpow, hSne⟩ := hS_exists t prev y ht hprev hy
        have hSdom : Mem S (sdiff hM (pow ω₁) (sing hM emp)) :=
          (mem_sdiff_iff hM _ _ S).mpr ⟨hSpow, by rw [mem_sing_iff]; exact hSne⟩
        refine ⟨val ch S, ⟨S, hS, app_val_of_funcOn hchf hSdom⟩, fun v ⟨S', hS', hv⟩ => ?_⟩
        have hSeq : S' = S := ax_ext hM S' S fun z => (hS' z).trans (hS z).symm
        rw [hSeq] at hv; exact (val_eq_of_app hchf hSdom hv).symm
      -- Build ht ∈ seqs via mk_fun_of_graph using the exact same formula!
      let htFm : L.BoundedFormula Empty 10 :=
        (exF fun S =>
          andF (allF fun z => iffF (memF (varT z) (varT S))
                  (andF (memF (varT z) (varT 0))
                        (embedFm isReqBoundFm (![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩,
                          ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨11, by omega⟩] : Fin 9 → Fin 12))))
               (app (varT 7) (varT S) (varT 9))) 10
      obtain ⟨htFun, hhtM, hhtV⟩ := mk_fun_of_graph hM ω₁ ω₁ (embedFm htFm id)
        ![ω₁, RE, Test, Pat, code, t, prev, ch]
        (fun y v => ∃ S : M, (∀ z : M, Mem z S ↔ Mem z ω₁ ∧ ReqBound hM ω₁ RE Test Pat code t prev y z) ∧ App ch S v)
        (fun y v => by
          let ps : Fin 8 → M := ![ω₁, RE, Test, Pat, code, t, prev, ch]
          have hps0 : ps ⟨0, by omega⟩ = ω₁ := rfl
          have hps1 : ps ⟨1, by omega⟩ = RE := rfl
          have hps2 : ps ⟨2, by omega⟩ = Test := rfl
          have hps3 : ps ⟨3, by omega⟩ = Pat := rfl
          have hps4 : ps ⟨4, by omega⟩ = code := rfl
          have hps5 : ps ⟨5, by omega⟩ = t := rfl
          have hps6 : ps ⟨6, by omega⟩ = prev := rfl
          have hps7 : ps ⟨7, by omega⟩ = ch := rfl
          rw [realize_embedFm]
          change htFm.Realize Empty.elim (Fin.snoc (Fin.snoc ps y) v) ↔ _
          simp only [htFm, exF, Nat.succ_eq_add_one, Nat.reduceAdd,
            BoundedFormula.realize_ex, realize_andF, realize_allF, realize_iffF,
            realize_memF, realize_embedFm, realize_app,
            realize_varT_lt (show (0:ℕ) < 12 by omega), realize_varT_lt (show (7:ℕ) < 11 by omega),
            realize_varT_lt (show (9:ℕ) < 11 by omega),
            realize_varT_lt (show (10:ℕ) < 11 by omega), realize_varT_lt (show (10:ℕ) < 12 by omega),
            realize_varT_lt (show (11:ℕ) < 12 by omega),
            snoc_lt _ _ (show (0:ℕ) < 12 by omega) (show (0:ℕ) < 11 by omega),
            snoc_lt _ _ (show (0:ℕ) < 11 by omega) (show (0:ℕ) < 10 by omega),
            snoc_lt _ _ (show (0:ℕ) < 10 by omega) (show (0:ℕ) < 9 by omega),
            snoc_lt _ _ (show (0:ℕ) < 9 by omega) (show (0:ℕ) < 8 by omega),
            snoc_lt _ _ (show (7:ℕ) < 11 by omega) (show (7:ℕ) < 10 by omega),
            snoc_lt _ _ (show (7:ℕ) < 10 by omega) (show (7:ℕ) < 9 by omega),
            snoc_lt _ _ (show (7:ℕ) < 9 by omega) (show (7:ℕ) < 8 by omega),
            snoc_lt _ _ (show (9:ℕ) < 11 by omega) (show (9:ℕ) < 10 by omega),
            snoc_lt _ _ (show (10:ℕ) < 12 by omega) (show (10:ℕ) < 11 by omega),
            snoc_eq, hps0, hps7]
          refine exists_congr fun S => and_congr (forall_congr' fun z => iff_congr Iff.rfl (and_congr_right fun _ => ?_)) Iff.rfl
          have harg : (fun j : Fin 9 =>
              (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps y) v) S) z : Fin 12 → M)
                ((![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩,
                  ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨11, by omega⟩] : Fin 9 → Fin 12) j)) =
              ![ω₁, RE, Test, Pat, code, t, prev, y, z] := by
            funext j; fin_cases j <;> simp [snoc_lt, snoc_eq] <;>
              first | exact hps0 | exact hps1 | exact hps2 | exact hps3 | exact hps4 | exact hps5 | exact hps6 | rfl
          exact (Iff.of_eq (congrArg (isReqBoundFm.Realize Empty.elim) harg)).trans
            (realize_isReqBoundFm hM ω₁ RE Test Pat code t prev y z))
        htot
        (fun y v hy ⟨S, hS, hv⟩ => by
          obtain ⟨S', hS', hSpow, hSne⟩ := hS_exists t prev y ht hprev hy
          have hSeq : S = S' := ax_ext hM S S' fun z => (hS z).trans (hS' z).symm
          have hSdom : Mem S' (sdiff hM (pow ω₁) (sing hM emp)) :=
            (mem_sdiff_iff hM _ _ S').mpr ⟨hSpow, by rw [mem_sing_iff]; exact hSne⟩
          exact (val_eq_of_app hchf hSdom (hSeq ▸ hv)) ▸ val_mem_cod hchf hSdom)
      have hhtF := ((mem_funSpace_iff hM ω₁ ω₁ htFun).mp hhtM).2
      refine ⟨htFun, ⟨hhtM, fun y hy => ?_⟩, fun ht' ⟨hht'M, hht'V⟩ => ?_⟩
      · obtain ⟨S, hS, hv⟩ := hhtV y hy
        exact ⟨S, hS, val htFun y, hv, app_val_of_funcOn hhtF hy⟩
      · refine fun_ext_graph hM hht'M hhtM fun y hy => ?_
        obtain ⟨S1, hS1, v1, hcv1, hv1⟩ := hht'V y hy
        obtain ⟨S2, hS2, hv2⟩ := hhtV y hy
        have hht'F := ((mem_funSpace_iff hM ω₁ ω₁ ht').mp hht'M).2
        have hSeq : S1 = S2 := ax_ext hM S1 S2 fun z => (hS1 z).trans (hS2 z).symm
        obtain ⟨S', hS', hSpow, hSne⟩ := hS_exists t prev y ht hprev hy
        have hS2eq : S2 = S' := ax_ext hM S2 S' fun z => (hS2 z).trans (hS' z).symm
        rw [hS2eq] at hSeq hv2
        have hSdom : Mem S' (sdiff hM (pow ω₁) (sing hM emp)) :=
          (mem_sdiff_iff hM _ _ S').mpr ⟨hSpow, by rw [mem_sing_iff]; exact hSne⟩
        have e1 : v1 = val ch S' := (val_eq_of_app hchf hSdom (hSeq ▸ hcv1)).symm
        have e2 : val htFun y = val ch S' := (val_eq_of_app hchf hSdom hv2).symm
        exact (val_eq_of_app hht'F hy hv1).trans (e1.trans e2.symm))
  -- Extract H ∈ FuncOn ω₂ seqs, hgrow, hguard from IsAttempt hM G ω₂ H!
  have hH_f : FuncOn H ω₂ seqs := fun t ht => by
    obtain ⟨w, hw, hu⟩ := hH_att.2.1 t ht
    obtain ⟨q, _, hqG⟩ := hH_att.2.2 t w ht hw
    exact ⟨w, hqG.1, hw, hu⟩
  refine ⟨H, hH_f, ?_, ?_⟩
  · -- hgrow + hapart
    intro s t hs ht hst
    have hq_mem : Mem (pair emp s) (Req_M hM ω₁ t) :=
      (mem_sum_iff hM t _ _).mpr (Or.inl ⟨s, hst, rfl⟩)
    obtain ⟨_, _, hREt_app, _⟩ := (hRE_inj t ht).1 (pair emp s) hq_mem
    let b := val (val RE t) (pair emp s)
    refine ⟨b, val_mem_cod (hRE_inj t ht).1 hq_mem, fun y hy hby => ?_⟩
    obtain ⟨q, hq, hqG⟩ := hH_att.2.2 t (val H t) ht (app_val_of_funcOn hH_f ht)
    obtain ⟨S, hS, v, hcv, hv⟩ := hqG.2 y hy
    obtain ⟨S', hS', hSpow, hSne⟩ := hS_exists t q y ht
      (fun s' hs' => by
        obtain ⟨w', hw', hu'⟩ := hH_att.2.1 s' (ord_trans hω₂.1 ht s' hs')
        exact ⟨w', (hq _).mpr ⟨hw', s', w', hs', rfl⟩,
          fun w'' hw'' => hu' w'' ((hq _).mp hw'').1⟩) hy
    have hSeq : S = S' := ax_ext hM S S' fun z => (hS z).trans (hS' z).symm
    rw [hSeq] at hcv
    have hSdom : Mem S' (sdiff hM (pow ω₁) (sing hM emp)) :=
      (mem_sdiff_iff hM _ _ S').mpr ⟨hSpow, by rw [mem_sing_iff]; exact hSne⟩
    have hv_eq : v = val (val H t) y :=
      (val_eq_of_app ((mem_funSpace_iff hM ω₁ ω₁ (val H t)).mp (val_mem_cod hH_f ht)).2 hy hv).symm
    have hv_in : Mem (val (val H t) y) S := hSeq.symm ▸ hv_eq ▸ (val_eq_of_app hchf hSdom hcv) ▸ hch_spec S' hSpow hSne
    have hbd := ((hS _).mp hv_in).2.1
    have hlt : Mem (val (val H s) y) (val (val H t) y) :=
      hbd s (val RE t) b hst (app_val_of_funcOn hRE ht) (app_val_of_funcOn (hRE_inj t ht).1 hq_mem)
        hby (val H s) ((hq _).mpr ⟨app_val_of_funcOn hH_f hs, s, val H s, hst, rfl⟩)
        ((mem_funSpace_iff hM ω₁ ω₁ (val H s)).mp (val_mem_cod hH_f hs)).2
        (val (val H s) y) (app_val_of_funcOn ((mem_funSpace_iff hM ω₁ ω₁ (val H s)).mp (val_mem_cod hH_f hs)).2 hy)
    exact ⟨fun he => not_mem_self hM (val (val H s) y) (he ▸ hlt), hlt⟩
  · -- hguard
    intro t s B ht hs hB
    obtain ⟨hsm_m, hsm_app, _⟩ := restrict_to_funSpace hM hs
    let s' := binInter hM s (prod hM om t)
    have hq_mem : Mem (pair one_M (pair s' B)) (Req_M hM ω₁ t) :=
      (mem_sum_iff hM t _ _).mpr (Or.inr ⟨pair s' B, (pair_mem_prod_iff hM _ _ s' B).mpr ⟨hsm_m, hB⟩, rfl⟩)
    let b := val (val RE t) (pair one_M (pair s' B))
    refine ⟨b, val_mem_cod (hRE_inj t ht).1 hq_mem, fun y hy hby p hp hpy T hT hTspec => ?_⟩
    obtain ⟨q, hq, hqG⟩ := hH_att.2.2 t (val H t) ht (app_val_of_funcOn hH_f ht)
    obtain ⟨S, hS, v, hcv, hv⟩ := hqG.2 y hy
    obtain ⟨S', hS', hSpow, hSne⟩ := hS_exists t q y ht
      (fun s1 hs1 => by
        obtain ⟨w', hw', hu'⟩ := hH_att.2.1 s1 (ord_trans hω₂.1 ht s1 hs1)
        exact ⟨w', (hq _).mpr ⟨hw', s1, w', hs1, rfl⟩,
          fun w'' hw'' => hu' w'' ((hq _).mp hw'').1⟩) hy
    have hSeq : S = S' := ax_ext hM S S' fun z => (hS z).trans (hS' z).symm
    rw [hSeq] at hcv
    have hSdom : Mem S' (sdiff hM (pow ω₁) (sing hM emp)) :=
      (mem_sdiff_iff hM _ _ S').mpr ⟨hSpow, by rw [mem_sing_iff]; exact hSne⟩
    have hv_eq : v = val (val H t) y :=
      (val_eq_of_app ((mem_funSpace_iff hM ω₁ ω₁ (val H t)).mp (val_mem_cod hH_f ht)).2 hy hv).symm
    have hv_in : Mem (val (val H t) y) S := hSeq.symm ▸ hv_eq ▸ (val_eq_of_app hchf hSdom hcv) ▸ hch_spec S' hSpow hSne
    have htm : TestMatch_M ω₁ B s' q p T := fun i ti hi hti w => by
      have hTf := ((mem_funSpace_iff hM om finTag T).mp hT).2
      have hBf := ((mem_funSpace_iff hM om finTag B).mp hB).2
      have hti_eq : ti = val T i := (val_eq_of_app hTf hi hti).symm; subst hti_eq
      rw [hTspec i hi w]
      refine or_congr
        ⟨fun hm => ⟨val B i, app_val_of_funcOn hBf hi, hm⟩,
         fun ⟨bi, hbi, hm⟩ => (val_eq_of_app hBf hi hbi) ▸ hm⟩
        (exists_congr fun k => exists_congr fun v0 =>
          and_congr_right fun _ => and_congr_right fun hv0 => and_congr_right fun _ => ?_)
      have hsi_m : Mem (val s i) t := val_mem_cod hs hi
      have hsi_ω₂ : Mem (val s i) ω₂ := ord_trans hω₂.1 ht _ hsi_m
      have hHsi_m := val_mem_cod hH_f hsi_ω₂
      have hHsi_f := ((mem_funSpace_iff hM ω₁ ω₁ (val H (val s i))).mp hHsi_m).2
      have hs'f := ((mem_funSpace_iff hM om t s').mp hsm_m).2
      have hs'i : App s' i (val s i) := (hsm_app i (val s i) hi).mpr (app_val_of_funcOn hs hi)
      constructor
      · intro he
        exact ⟨val s i, val H (val s i), val (val H (val s i)) v0,
          hs'i, (hq _).mpr ⟨app_val_of_funcOn hH_f hsi_ω₂, _, _, hsi_m, rfl⟩,
          hHsi_f, app_val_of_funcOn hHsi_f hv0, he⟩
      · rintro ⟨si, hsi, c, hsi_app, hprev_app, _, hcv0, he⟩
        have hsie : si = val s i := (val_eq_of_app hs'f hi hsi_app).symm.trans (val_eq_of_app hs'f hi hs'i)
        subst hsie
        have hhsie : hsi = val H (val s i) :=
          (val_eq_of_app hH_f hsi_ω₂ ((hq _).mp hprev_app).1).symm
        subst hhsie
        have hce : c = val (val H (val s i)) v0 := (val_eq_of_app hHsi_f hv0 hcv0).symm
        rw [← hce]; exact he
    exact ((hS _).mp hv_in).2.2 s' B (val RE t) b hsm_m hB (app_val_of_funcOn hRE ht)
      (app_val_of_funcOn (hRE_inj t ht).1 hq_mem) hby p hp hpy T hT htm
      (val code T) (app_val_of_funcOn hcode.1 hT)

theorem scheme1170_exists (hM : M ⊨ ZFC) {ω₁ ω₂ e_ch : M}
    (hω₁ : IsHartogs om ω₁) (hω₂ : IsHartogs ω₁ ω₂) (he : BijOn_M e_ch ω₁ (pow om)) :
    ∃ H G code : M,
      FuncOn H ω₂ (funSpace hM ω₁ ω₁) ∧
      FuncOn G ω₁ (funSpace hM (Tag_M hM ω₁) (two_M hM)) ∧
      InjOn_M code (Test_M hM ω₁) ω₁ ∧
      (∀ s t : M, Mem s ω₂ → Mem t ω₂ → Mem s t →
        ∃ b : M, Mem b ω₁ ∧ ∀ y : M, Mem y ω₁ → (b = y ∨ Mem b y) →
          val (val H s) y ≠ val (val H t) y ∧ Mem (val (val H s) y) (val (val H t) y)) ∧
      (∀ t s B : M, Mem t ω₂ → FuncOn s om t → Mem B (Test_M hM ω₁) →
        ∃ b : M, Mem b ω₁ ∧ ∀ y : M, Mem y ω₁ → (b = y ∨ Mem b y) →
          ∀ p : M, Mem p (Pat_M hM ω₁) → (∀ k v : M, Mem (pair k v) p → v = y ∨ Mem v y) →
          ∀ T : M, Mem T (Test_M hM ω₁) →
            (∀ i : M, Mem i om → ∀ w : M, Mem w (val T i) ↔
              Mem w (val B i) ∨ ∃ k v : M, Mem k om ∧ Mem v ω₁ ∧ Mem (pair k v) p ∧
                w = pair k (pair v (val (val H (val s i)) v))) →
            Mem (val code T) (val (val H t) y)) ∧
      (∀ m B : M, Mem m ω₁ → Mem B (Test_M hM ω₁) →
        InjOn_M B om (finsetSet hM (Tag_M hM ω₁)) →
        (val code B = m ∨ Mem (val code B) m) →
        ∃ i j : M, Mem i om ∧ Mem j om ∧
          parity_M hM (A := Tag_M hM ω₁) (val G m) (val B i) ≠
          parity_M hM (A := Tag_M hM ω₁) (val G m) (val B j)) := by
  obtain ⟨code, hcode⟩ := code_exists hM hω₁ he
  obtain ⟨H, hH, hapart, hguard⟩ := rows_exists hM hω₁ hω₂ he hcode
  obtain ⟨G, hG, hsplit⟩ := splitter_family_exists hM hω₁ hcode
  exact ⟨H, G, code, hH, hG, hcode, hapart, hguard, hsplit⟩

end Scheme1170C

end Erdos1170V2
