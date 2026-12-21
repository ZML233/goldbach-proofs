import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterFinalResidues
import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterHEValid

/-!
Formal proof of the starter sum and prime-order two-layer list-edge-colouring families.
Reference: A. Jafari, arXiv:2608.22895v2, Sections 4 through 6.
The starter coefficient is computed from a skew circulant cofactor.
The prime translations classify fixed families and reduce their weighted sums.
-/

theorem Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies : (by
  classical
  let SetE (E : Type) : Type := Finset E
  let Lists (E : Type) : Type := E → Finset ℕ
  let Color (E : Type) : Type := E → ℕ
  let Loop (V E : Type) (ends : E → Sym2 V) : Prop := ∀ e, ¬ (ends e).IsDiag
  let Adj (V E : Type) (ends : E → Sym2 V) (e f : E) : Prop :=
    e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
  let Proper (V E : Type) (ends : E → Sym2 V) (S : SetE E) (c : Color E) : Prop :=
    ∀ e ∈ S, ∀ f ∈ S, Adj V E ends e f → c e ≠ c f
  let Fits (V E : Type) (ends : E → Sym2 V) (S : SetE E) (L : Lists E) (c : Color E) : Prop :=
    Proper V E ends S c ∧ ∀ e ∈ S, c e ∈ L e
  let Sol (V E : Type) (ends : E → Sym2 V) (S : SetE E) (L : Lists E) : Prop :=
    ∃ c, Fits V E ends S L c
  let Exact (E : Type) (S : SetE E) (k : ℕ) (L : Lists E) : Prop :=
    ∀ e ∈ S, (L e).card = k
  let Star (V E : Type) (ends : E → Sym2 V) (S : SetE E) (v : V) : SetE E :=
    S.filter (fun e => v ∈ ends e)
  let Par (V E : Type) (ends : E → Sym2 V) (S : SetE E) (e : E) : SetE E :=
    S.filter (fun f => ends f = ends e)
  let Full (V E : Type) (ends : E → Sym2 V) (S : SetE E) (k : ℕ) (e : E) : Prop :=
    (Par V E ends S e).card = 1 ∧ ∀ v ∈ ends e, (Star V E ends S v).card = k
  let Reg (V E : Type) (ends : E → Sym2 V) (S : SetE E) (k : ℕ) : Prop :=
    ∀ e ∈ S, Full V E ends S k e
  let ActV (V E : Type) (ends : E → Sym2 V) (S : SetE E) : Finset V :=
    S.biUnion (fun e => (ends e).toFinset)
  let IsPM (V E : Type) (ends : E → Sym2 V) (S M : SetE E) : Prop :=
    M ⊆ S ∧ (∀ e ∈ M, ∀ f ∈ M, ¬ Adj V E ends e f) ∧ ∀ v ∈ ActV V E ends S, ∃ e ∈ M, v ∈ ends e
  let OneFacts (V E : Type) [Fintype E] (ends : E → Sym2 V) (S : SetE E) (k : ℕ) :
      Finset (Finset (SetE E)) :=
    Finset.univ.filter (fun F : Finset (SetE E) =>
      F.card = k ∧ F.biUnion id = S ∧ (∀ M ∈ F, IsPM V E ends S M) ∧
      ∀ M ∈ F, ∀ N ∈ F, M ≠ N → Disjoint M N)
  let CrossPair (V E : Type) (ends : E → Sym2 V) {n : ℕ} (ord : Fin n ↪ V) (P : Finset E) : Prop :=
    ∃ a b c d : Fin n, a < b ∧ b < c ∧ c < d ∧
      ∃ e ∈ P, ∃ f ∈ P, ends e = s(ord a, ord c) ∧ ends f = s(ord b, ord d)
  let MatchSgn (V E : Type) (ends : E → Sym2 V) {n : ℕ} (ord : Fin n ↪ V) (M : SetE E) : ℤ :=
    (-1 : ℤ) ^ ((M.powersetCard 2).filter (CrossPair V E ends ord)).card
  let PfaffSum (V E : Type) [Fintype E] (ends : E → Sym2 V) {n : ℕ}
      (ord : Fin n ↪ V) (S : SetE E) (k : ℕ) : ℤ :=
    ∑ F ∈ OneFacts V E ends S k, ∏ M ∈ F, MatchSgn V E ends ord M
  exact
    ∀ (p : ℕ) [hp : Fact (Nat.Prime p)], Odd p →
      ((let Starters : Finset (Finset (Sym2 (Fin (p - 1)))) :=
          Finset.univ.filter (fun A =>
            (∀ e ∈ A, ¬ e.IsDiag) ∧
            (∀ e ∈ A, ∀ f ∈ A, e ≠ f → ∀ v : Fin (p - 1), ¬ (v ∈ e ∧ v ∈ f)) ∧
            (∀ v : Fin (p - 1), ∃ e ∈ A, v ∈ e) ∧
            (∀ d : ZMod p, d ≠ 0 → ∃ a b : Fin (p - 1),
              s(a, b) ∈ A ∧ ((a.val + 1 : ZMod p) - (b.val + 1 : ZMod p) = d)))
        let StarterSgn : Finset (Sym2 (Fin (p - 1))) → ℤ := fun A =>
          (-1 : ℤ) ^ ((A.powersetCard 2).filter (fun P =>
            ∃ a b c d : Fin (p - 1), a < b ∧ b < c ∧ c < d ∧ s(a, c) ∈ P ∧ s(b, d) ∈ P)).card
        ((∑ A ∈ Starters, StarterSgn A : ℤ) : ZMod p) = - (legendreSym p 2 : ZMod p)) ∧
       (∀ (V E : Type) [Fintype E] (ends : E → Sym2 V), Loop V E ends →
         ∀ (S : SetE E) (ord : Fin (p + 1) ↪ V),
           Reg V E ends S p → Finset.univ.map ord = ActV V E ends S →
           ((PfaffSum V E ends ord S p : ZMod p) = - (legendreSym p (-2) : ZMod p) ∧
            (∀ L : Lists E, Exact E S p L → Sol V E ends S L) ∧
            (∀ I : SetE E, IsPM V E ends S I →
              ∀ L : Lists E, Exact E (S \ I) (p - 1) L → Sol V E ends (S \ I) L))) ∧
       (∀ (V E : Type) [Fintype E] (ends : E → Sym2 V), Loop V E ends →
         ∀ (S : SetE E) (ord : Fin (2 * p) ↪ V),
           Reg V E ends S (2 * p - 1) → Finset.univ.map ord = ActV V E ends S →
           ((PfaffSum V E ends ord S (2 * p - 1) : ZMod (p ^ 2)) = - (p : ZMod (p ^ 2)) ∧
            (∀ L : Lists E, Exact E S (2 * p - 1) L → Sol V E ends S L) ∧
            (∀ I : SetE E, IsPM V E ends S I →
              ∀ L : Lists E, Exact E (S \ I) (2 * p - 2) L → Sol V E ends (S \ I) L))) ∧
       (let V2 : Type := Fin (p + p)
        let E2 : Type := {e : Sym2 V2 // ¬ e.IsDiag}
        let ends2 : E2 → Sym2 V2 := Subtype.val
        ∀ Eset : Finset (Fin p), 1 ≤ Eset.card → Eset.card ≤ p - 1 →
          let HE : SetE E2 := Finset.univ.filter (fun e =>
            ¬ ∃ (x d : Fin p), d ∈ Eset ∧
              e.1 = s(Fin.castAdd p x,
                Fin.natAdd p ⟨(x.val + d.val) % p, Nat.mod_lt _ hp.out.pos⟩))
          let kE : ℕ := 2 * p - 1 - Eset.card
          (PfaffSum V2 E2 ends2 (Function.Embedding.refl V2) HE kE : ZMod p) =
            (((-1 : ℤ) ^ (((p - 1) / 2) * Eset.card + 1) * (Eset.card : ℤ)) : ZMod p) ∧
          (PfaffSum V2 E2 ends2 (Function.Embedding.refl V2) HE kE : ZMod p) ≠ 0 ∧
          ∀ L : Lists E2, Exact E2 HE kE L → Sol V2 E2 ends2 HE L))) := by
  classical
  intro SetE Lists Color Loop Adj Proper Fits Sol Exact Star Par Full Reg ActV IsPM OneFacts
    CrossPair MatchSgn PfaffSum p hpInst hpOdd
  have hAct {V E : Type} (ends : E → Sym2 V) (S : Finset E) :
      ActV V E ends S = LecCross.Act ends S := by
    ext v
    simp only [ActV,LecCross.Act,Finset.mem_biUnion]
  have hReg {V E : Type} (ends : E→Sym2 V) (S : Finset E) (k : ℕ) (hr : Reg V E ends S k) :
      LecCross.Reg ends S k := by
    intro e he
    obtain ⟨ha,hb⟩ := hr e he
    have hP : Par V E ends S e = LecCross.Par ends S e :=
      Finset.filter_congr (fun _ _ => Iff.rfl)
    have hS (v : V) : Star V E ends S v = LecCross.Star ends S v :=
      Finset.filter_congr (fun _ _ => Iff.rfl)
    exact ⟨hP ▸ ha,fun v hv => hS v ▸ hb v hv⟩
  have hPF {V E : Type} [Fintype E] (ends : E→Sym2 V) {n : ℕ} (ord : Fin n ↪ V)
      (S : Finset E) (k : ℕ) :
      PfaffSum V E ends ord S k = LecCross.PF ends ord S k := by
    have hf : OneFacts V E ends S k = LecCross.Facts ends S k := by
      unfold LecCross.Facts
      exact Finset.filter_congr fun _ _ => Iff.rfl
    have hsign (M : Finset E) : MatchSgn V E ends ord M = LecCross.MS ends ord M := by
      dsimp only [MatchSgn,LecCross.MS]
    dsimp only [PfaffSum,LecCross.PF,LecCross.factorizationSign]
    rw [hf]
    exact Finset.sum_congr rfl (fun F _ => Finset.prod_congr rfl (fun M _ => hsign M))
  refine ⟨?_,?_,?_,?_⟩
  · intro Starters StarterSgn
    have hs : Starters = StarterResearch.starters p := by
      ext A
      simp only [Starters,StarterResearch.starters,StarterResearch.isStarter,Finset.mem_filter,
        Finset.mem_univ,true_and]
    have hsign (A : Finset (Sym2 (Fin (p-1)))) : StarterSgn A = StarterResearch.starterSign p A := by
      dsimp only [StarterSgn,StarterResearch.starterSign]
    calc
      _ = (StarterResearch.signedStarterCount p : ZMod p) := by
        apply congrArg (fun z : ℤ => (z : ZMod p))
        rw [hs,StarterResearch.signedStarterCount]
        exact Finset.sum_congr rfl (fun A _ => hsign A)
      _ = _ := StarterSignedCoeff.signed_starter_value p hpOdd
  · intro V E iE ends hl S ord hr ha
    have hl' : LecCross.Loop ends := hl
    have hr' := hReg ends S p hr
    have ha' := ha.trans (hAct ends S)
    have hc := StarterFinal.one_layer_complete_mod p hpOdd V E ends hl' S ord hr' ha'
    rw [hPF]
    exact StarterResearch.one_layer_complete_final p hpOdd ends S ord hl' hr' ha' hc
  · intro V E iE ends hl S ord hr ha
    have hl' : LecCross.Loop ends := hl
    have hr' := hReg ends S (2*p-1) hr
    have ha' := ha.trans (hAct ends S)
    have hc := StarterFinal.two_layer_complete_mod p hpOdd
      (StarterTwoLayer.HE2_fixed_iff_valid p ∅ (by simp))
      V E ends hl' S ord hr' ha'
    rw [hPF]
    exact StarterResearch.two_layer_complete_final p ends S ord hl' hr' ha' hc
  · intro V2 E2 ends2 Eset hE hE' HE kE
    have hE₀ : HE = StarterResearch.deletedGraph p Eset := by
      dsimp only [HE,StarterResearch.deletedGraph]
    rw [hPF,hE₀]
    exact StarterResearch.deleted_layer_final p Eset hE hE' (StarterFinal.deleted_mod p hpOdd Eset hE hE'
      (StarterTwoLayer.HE2_fixed_iff_valid p Eset hE'))
