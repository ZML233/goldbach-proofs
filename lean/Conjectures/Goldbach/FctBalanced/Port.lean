import Conjectures.Goldbach.FctBalanced.Plan

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Conjectures.Erdos.Oai14OrderTriple (OpenAI NumberTheory).
The short square profile has multiplicity two on [1,2) and one on [2,3).
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Atlas Jets Jets.Prism Jets.Frame Matrix
variable {v : FinPlace K} {x : Fin 2 → 𝓞 K} {F : Spectral.Flag}
    {α : Type} [Fintype α] {f : α → Band} {M : Mosaic v.resPrime f} {A : ↥M.pieces}
open OrderTriple.Column
variable {k : Cover} {a : Cadence} {q : α → ℕ} {S : Finset ℝ} {l : ℕ}

structure DepictsGP (f : α → Band) (q : α → ℕ) (k : Cover) : Prop where
  val : ∀ i y, y ∈ f i → multiplicityGP k y = q i
  cover : ∀ y, 0 < multiplicityGP k y → ∃ i, y ∈ f i

lemma has_shiftGP (A : ↥M.pieces) (h : DepictsGP f q k) (n)
    (hn : 0 < multiplicityGP k (Atlas.factor v.resPrime n*A.val.lo)) :
    ∃ i : M.Hits A, shiftAt A i = n := by
  let x := Atlas.factor v.resPrime n*A.val.lo
  obtain ⟨i,hi⟩ := h.cover x hn
  obtain ⟨j,hj⟩ := level_cover M.period ((M.starts i).trans hi.1) (hi.2.trans_le (M.stops i))
  have hu : x ∈ Atlas.lift v.resPrime n A :=
    (Band.mul_mem_scale ..).mpr A.val.lo_mem
  have he := level_unique M.period hj
    (show x ∈ Atlas.lift v.resPrime n M.base from
      mem_lift.mpr (M.inner _ A.property (mem_lift.mp hu)))
  refine ⟨⟨(j,i),Finset.mem_filter.mpr ⟨mem_univ _,?_⟩⟩,he⟩
  exact M.stable _ A.property j i x (by rw [he]; exact hu) hi

lemma matches_patternGP (h : DepictsGP f q k)
    (hp : LooksGP v.resPrime k a (Atlas.lift v.resPrime l A).lo)
    (hb : (Atlas.lift v.resPrime l A).lo < v.resPrime.val) :
    Trace (shiftAt A) l a (patternAt A q) := by
  have he := LooksGP.correct (y:=A.val.lo) (l:=l) hp A.val.pos hb
  have hq : patternAt A q = a.pattern l ∘ shiftAt A := by
    funext i
    have hh := M.lies i ((Atlas.lift v.resPrime i.val.1 A).lo_mem)
    exact (h.val _ _ hh).symm.trans (he _)
  rw [hq]
  apply trace_of_positions _ _ (fun _ _ h => M.distinct A (Fin.ext h))
  intro n hn
  exact has_shiftGP A h _ (by rw [he,Cadence.after_start]; exact hn)

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
A single portfolioGP over all base cells supplying at least the accepted payoff.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Atlas Jets Jets.Prism Jets.Frame Matrix
variable {v : FinPlace K} {x : Fin 2 → 𝓞 K} {F : Spectral.Flag}
    {α : Type} [Fintype α] {f : α → Band} {M : Mosaic v.resPrime f} {A : ↥M.pieces}
open OrderTriple.Column
variable {k : Cover} {a : Cadence} {q : α → ℕ} {S : Finset ℝ} {l : ℕ}
variable [IsGalois ℚ K] {C : Fontaine v.resPrime} {w g : ℝ}
    (hp : F.pivot (position x) ≠ 0)

lemma portfolioGP (hs : DepictsGP f q k) (hc : Coherent C) (hw : 0 ≤ w) (hf : F.w = w * lp v)
    (h : PayGP C (emb v 1 (F.slope (position x))) k w g)
    (hd : ∀ i j, i ≠ j → ∀ r ∈ f i, r ∉ f j) :
    ∃ M : Mosaic v.resPrime f, Nonempty (Portfolio C M q hp g) := by
  obtain ⟨P⟩ := h.plan
  obtain ⟨m,M,hm⟩ := anchored v f P.cuts hd
  let D (A : ↥M.pieces) := Atlas.lift v.resPrime m A
  have hl (A) : 1 ≤ (D A).lo :=
    hm.1.ge.trans (mul_le_mul_of_nonneg_left (M.inner' A).1 (Atlas.positive _ _).le)
  have hu (A) : (D A).hi ≤ v.resPrime.val :=
    (mul_le_mul_of_nonneg_left (M.inner' A).2 (Atlas.positive _ _).le).trans hm.hi.le
  choose a b ha hb he using fun A => P.offer (D A) (hl A) (hu A) (hm.2 A)
  refine ⟨M,⟨fun A => proceeds C hp (patternAt A q) m (b A),?_,?_⟩⟩
  · intro A
    have ht := matches_patternGP (A:=A) (l:=m) hs (ha A) ((D A).lt.trans_le (hu A))
    apply marker_yield hp ht hw hf (E:=D A) le_rfl
    rw [hc]
    exact hb A
  unfold intake proceeds
  rw [sum_add_distrib,← mul_sum]
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ (mul_pos (degreeR_pos v) (lp_pos v)).le
  exact P.value.trans_eq ((hm.total P.meter).symm.trans
    (sum_congr rfl fun A _ => (he A).symm))

end OrderTriple.Graph
end
