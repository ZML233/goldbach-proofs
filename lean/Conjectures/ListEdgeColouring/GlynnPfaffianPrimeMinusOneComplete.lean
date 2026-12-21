import Conjectures.ListEdgeColouring.GlynnPfaffianPrimeMinusOneComplete.Matching

/- The coefficient and graph identities follow the argument of A. Jafari,
   The List Edge-Coloring Conjecture for New Infinite Families, arXiv 2608.22895.
   We evaluate the finite difference on the Vandermonde determinant by pairing
   complementary exponents, with the two boundary terms discarded only after
   multiplication by an arbitrary test polynomial. -/

theorem Conjectures.ListEdgeColouring.GlynnPfaffianPrimeMinusOneComplete : (by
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
    ∀ (p : ℕ) [Fact (Nat.Prime p)], Odd p →
      ((∀ (r : ℕ) (L : Matrix (Fin r) (Fin r) ℕ),
        1 ≤ r →
        (∀ i : Fin r, ∑ j : Fin r, L i j = p - 1) →
        (∀ j : Fin r, ∑ i : Fin r, L i j = p - 1) →
        let M : Matrix (Fin r) (Fin r) (MvPolynomial (Fin r × Fin r) (ZMod p)) :=
          Matrix.of (fun i j => MvPolynomial.X (i, j))
        let μ : (Fin r × Fin r) →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun q => L q.1 q.2)
        (∏ i : Fin r, ∏ j : Fin r, ((L i j).factorial : ZMod p)) *
          (M.det ^ (p - 1)).coeff μ = (-1 : ZMod p) ^ r) ∧
       (∀ (V E : Type) [Fintype E] (ends : E → Sym2 V), Loop V E ends →
         ∀ (S : SetE E) (ord : Fin (p - 1) ↪ V),
           Reg V E ends S (p - 2) → Finset.univ.map ord = ActV V E ends S →
           ((PfaffSum V E ends ord S (p - 2) : ZMod p) = (legendreSym p (-2) : ZMod p) ∧
            (∀ L : Lists E, Exact E S (p - 2) L → Sol V E ends S L) ∧
            (5 ≤ p → ∀ I : SetE E, IsPM V E ends S I →
              ∀ L : Lists E, Exact E (S \ I) (p - 3) L → Sol V E ends (S \ I) L))))) := by
  classical
  intro SetE Lists Color Loop Adj Proper Fits Sol Exact Star Par Full Reg ActV IsPM OneFacts CrossPair MatchSgn PfaffSum
  intro p hp hodd
  constructor
  · intro r L _ hr hc
    let μ : (Fin r × Fin r) →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm (fun q => L q.1 q.2)
    have h := Glynn19.glynn (p:=p) μ hr hc
    rw [Fintype.card_fin] at h
    exact h
  · intro V E instE g hg S o hr ho
    have hreg : LecCross.Reg g S (p-2) := hr
    have ho' : Finset.univ.map o = LecCross.Act g S := ho
    have hg' : LecCross.Loop g := hg
    have h := Glynn19.completePF hodd hg' ho' hreg
    have hp3 : 3 ≤ p := by
      obtain ⟨d,hd⟩ := hodd
      have := hp.out.two_le
      omega
    have hnz : LecCross.PF g o S (p-2) ≠ 0 := by
      intro he
      rw [he, Int.cast_zero, legendreSym.eq_pow] at h
      have ht : (2 : ZMod p) ≠ 0 := by
        change (↑(2:ℕ) : ZMod p) ≠ 0
        exact (ZMod.natCast_eq_zero_iff _ _).not.mpr
          (Nat.not_dvd_of_pos_of_lt (by decide) hp3)
      rw [Int.cast_neg,Int.cast_ofNat] at h
      exact (pow_ne_zero _ (neg_ne_zero.mpr ht)) h.symm
    refine ⟨h,?_,?_⟩
    · intro L hL
      exact LecCross.paint_lists hg' ho' hreg hnz L hL
    · intro h5 I hi L hL
      have hm : LecCross.PM g S I := hi
      have hn : Even (p-1) := by
        obtain ⟨d,hd⟩ := hodd
        exact ⟨d,by omega⟩
      obtain ⟨hr',ha⟩ := LecCross.residual hreg hm (by omega)
      have hnz' : LecCross.PF g o (S \ I) (p-3) ≠ 0 := by
        intro hh
        apply hnz
        have hrec := LecCross.complete_rec hg' ho' (by omega) hn hreg hm
        change LecCross.PF g o S (p-2) = _ * LecCross.PF g o (S \ I) (p-3) at hrec
        rw [hrec, hh, mul_zero]
      exact LecCross.paint_lists hg' (ho'.trans ha.symm) hr' hnz' L hL
