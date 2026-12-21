import Conjectures.Goldbach.FcxSquareSmall.Profile
import Conjectures.Erdos.Oai14OrderTriple.Income

/-
SPDX-License-Identifier: Apache-2.0
One pair of readings and a blank remainder at each prime.
Adapted for the interval [1,2) from the OpenAI NumberTheory
constructions in Conjectures.Erdos.Oai14OrderTriple under Apache-2.0.
Source modules include Orbit, Income.
-/

noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Prism
open Real NumberField
open scoped Classical Matrix
variable {p : Nat.Primes} {C : Fontaine p} {ι : Type} {s : ℂ_[p]} {m : ι → ℕ}
    {l : ℕ} {q : ι → ℕ} {x g w : ℝ} {R : C.A}
open Atlas
variable {k : CoverIso} {a : Cadence} {u v y z : ℝ} {D : Band}

def multiplicityIso (_ : CoverIso) (x : ℝ) : ℕ :=
  if x < 1 then 0 else if x < 2 then 2 else 0


def LooksIso (p : Nat.Primes) (k : CoverIso) (a : Cadence) (r : ℝ) :=
  ∀ n, multiplicityIso k ((p.val:ℝ)^n*r) = a.list n

structure PlanIso (C : Fontaine p) (s : ℂ_[p]) (k : CoverIso) (w u v g : ℝ) where
  cuts : Finset ℝ
  meter : ℝ → ℝ
  value : g ≤ meter v - meter u
  offer (D : Band) : u ≤ D.lo → D.hi ≤ v → clear cuts D →
    ∃ (a : Cadence) (b : ℝ → ℝ), LooksIso p k a D.lo ∧ Segment (a.test C s) w D.lo D.hi b ∧
      cash D b = meter D.hi - meter D.lo

def PlanIso.restrict (h : PlanIso C s k w u v g) (he : x ≤ g) : PlanIso C s k w u v x :=
  { h with value := he.trans h.value }

def PlanIso.single (ha : 0 < u) (hs : ∀ r, u ≤ r → r < v → LooksIso p k a r)
    {b : ℝ → ℝ} (hb : Segment (a.test C s) w u v b) :
    PlanIso C s k w u v (amount u v b) where
  cuts := ∅
  meter r := amount u r b
  value := by simp [amount]
  offer D hd he _ := by
    refine ⟨a,b,hs _ hd (D.lt.trans_le he),⟨hb.1,?_⟩,?_⟩
    · intro r hr
      exact hb.2 _ ⟨(log_le_log ha hd).trans hr.1,
        hr.2.trans (log_le_log (D.pos.trans D.lt) he)⟩
    unfold cash amount
    rw [eq_sub_iff_add_eq',intervalIntegral.integral_add_adjacent_intervals
      (hb.1.intervalIntegrable ..) (hb.1.intervalIntegrable ..)]

end OrderTriple.Column
end
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Prism
open Real NumberField
open scoped Classical Matrix
variable {p : Nat.Primes} {C : Fontaine p} {ι : Type} {s : ℂ_[p]} {m : ι → ℕ}
    {l : ℕ} {q : ι → ℕ} {x g w : ℝ} {R : C.A}
open Atlas
variable {k : CoverIso} {a : Cadence} {u v y z : ℝ} {D : Band}

def PlanIso.join (h : PlanIso C s k w u v g) (h' : PlanIso C s k w v y z)
    (hv : u ≤ v) (hy : v ≤ y) : PlanIso C s k w u y (g+z) where
  cuts := insert v (h.cuts ∪ h'.cuts)
  meter r := h.meter (min r v) + h'.meter (max r v)
  value := by
    rw [min_eq_right hy,max_eq_left hy,min_eq_left hv,max_eq_right hv]
    linarith only [h.value,h'.value]
  offer D h₁ h₂ hd := by
    rcases le_or_gt v D.lo with he|he
    · obtain ⟨a,b,hs,hb,hr⟩ := h'.offer D he h₂
        (fun t ht => hd t (by simp [ht]))
      have hu := he.trans D.lt.le
      refine ⟨a,b,hs,hb,?_⟩
      rw [hr,min_eq_right hu,min_eq_right he,max_eq_left he,max_eq_left hu]; ring
    have hu := hd v (by simp) he
    obtain ⟨a,b,hs,hb,hr⟩ := h.offer D h₁ hu
      (fun t ht => hd t (by simp [ht]))
    refine ⟨a,b,hs,hb,?_⟩
    rw [hr,min_eq_left hu,min_eq_left he.le,max_eq_right hu,max_eq_right he.le]; ring

def PlanIso.skip (hs : ∀ r, u ≤ r → r < v → LooksIso p k .blank r) :
    PlanIso C s k w u v 0 where
  cuts := ∅
  meter _ := 0
  value := by simp
  offer D h₁ h₂ _ := by
    refine ⟨.blank,fun _ => 0,hs _ h₁ (D.lt.trans_le h₂),⟨continuous_const,?_⟩,?_⟩
    · intro r _; exact zero_mul _
    simp [cash,amount]


lemma first_pair (p : Nat.Primes) (k : CoverIso) (y : ℝ) (hl : 1 ≤ y) (hh : y < 2) :
    LooksIso p k .two y := by
  intro n
  by_cases hn : n = 0
  · subst n
    simp [multiplicityIso,Cadence.list,not_lt.mpr hl,hh]
  have h : 2 ≤ (p.val:ℝ)^n*y := calc
    2 ≤ (p.val:ℝ)^n := by exact_mod_cast p.prop.two_le.trans (Nat.le_self_pow hn _)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) hl
  simp [multiplicityIso,Cadence.list,hn,not_lt.mpr h,show ¬ (p.val:ℝ)^n*y < 1 by linarith]

lemma rest_blank (p : Nat.Primes) (k : CoverIso) (y : ℝ) (hy : 2 ≤ y) : LooksIso p k .blank y := by
  intro n
  have h : 2 ≤ (p.val:ℝ)^n*y := hy.trans (le_mul_of_one_le_left (by linarith)
    (one_le_pow₀ (prime_gt p).le))
  simp [multiplicityIso,Cadence.list,not_lt.mpr h,show ¬ (p.val:ℝ)^n*y < 1 by linarith]

theorem PayIso.plan (h : PayIso C s k w g) : Nonempty (PlanIso C s k w 1 p.val g) := by
  obtain ⟨f,hf,hg⟩ := h
  have hp : 2 ≤ (p.val:ℝ) := by exact_mod_cast p.prop.two_le
  let V : PlanIso C s k w 1 2 (amount 1 2 f) := PlanIso.single (by norm_num) (first_pair p k) hf
  let W : PlanIso C s k w 2 p.val 0 := PlanIso.skip (fun r h _ => rest_blank p k r h)
  exact ⟨(V.join W (by norm_num) hp).restrict (by rwa [add_zero])⟩

end OrderTriple.Column
end

noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Prism
open Real NumberField
open scoped Classical Matrix
variable {p : Nat.Primes} {C : Fontaine p} {ι : Type} {s : ℂ_[p]} {m : ι → ℕ}
    {l : ℕ} {q : ι → ℕ} {x g w : ℝ} {R : C.A}
open Atlas
variable {k : CoverIso} {a : Cadence} {u v y z : ℝ} {D : Band}

lemma LooksIso.correct (h : LooksIso p k a (Atlas.factor p l*y)) (hs : 0 < y) (hh : Atlas.factor p l*y < p.val)
    (n : ℕ) : multiplicityIso k (Atlas.factor p n*y) = a.pattern l n := by
  rcases lt_or_ge n l with hl|hl
  · rw [a.before_start hl]
    have hp : (p.val:ℝ) > 0 := lt_trans zero_lt_one (prime_gt p)
    have hb := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (prime_gt p).le
      (show n+1 ≤ l from hl)) hs.le
    have hd : Atlas.factor p n*y < 1 := by
      rw [Atlas.factor] at hh ⊢
      rw [pow_succ] at hb
      apply lt_of_mul_lt_mul_left _ hp.le
      linarith
    cases k; simp [multiplicityIso,hd]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [Cadence.after_start,← h]
  congr 1
  rw [Atlas.factor,Atlas.factor,pow_add]; ring

end OrderTriple.Column
end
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
variable {k : CoverIso} {a : Cadence} {q : α → ℕ} {S : Finset ℝ} {l : ℕ}

structure DepictsIso (f : α → Band) (q : α → ℕ) (k : CoverIso) : Prop where
  val : ∀ i y, y ∈ f i → multiplicityIso k y = q i
  cover : ∀ y, 0 < multiplicityIso k y → ∃ i, y ∈ f i

lemma has_shiftIso (A : ↥M.pieces) (h : DepictsIso f q k) (n)
    (hn : 0 < multiplicityIso k (Atlas.factor v.resPrime n*A.val.lo)) :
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

lemma matches_patternIso (h : DepictsIso f q k)
    (hp : LooksIso v.resPrime k a (Atlas.lift v.resPrime l A).lo)
    (hb : (Atlas.lift v.resPrime l A).lo < v.resPrime.val) :
    Trace (shiftAt A) l a (patternAt A q) := by
  have he := LooksIso.correct (y:=A.val.lo) (l:=l) hp A.val.pos hb
  have hq : patternAt A q = a.pattern l ∘ shiftAt A := by
    funext i
    have hh := M.lies i ((Atlas.lift v.resPrime i.val.1 A).lo_mem)
    exact (h.val _ _ hh).symm.trans (he _)
  rw [hq]
  apply trace_of_positions _ _ (fun _ _ h => M.distinct A (Fin.ext h))
  intro n hn
  exact has_shiftIso A h _ (by rw [he,Cadence.after_start]; exact hn)

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
A single portfolioIso over all base cells supplying at least the accepted payoff.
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
variable {k : CoverIso} {a : Cadence} {q : α → ℕ} {S : Finset ℝ} {l : ℕ}
variable [IsGalois ℚ K] {C : Fontaine v.resPrime} {w g : ℝ}
    (hp : F.pivot (position x) ≠ 0)
lemma portfolioIso (hs : DepictsIso f q k) (hc : Coherent C) (hw : 0 ≤ w) (hf : F.w = w * lp v)
    (h : PayIso C (emb v 1 (F.slope (position x))) k w g)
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
    have ht := matches_patternIso (A:=A) (l:=m) hs (ha A) ((D A).lt.trans_le (hu A))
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
