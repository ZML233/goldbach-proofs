import Conjectures.Goldbach.BsdClosureExportRadcomC03V2

/-
C02 export repair: Sep/CatSep/BookData vocabulary over the W40 C03 module.
Source snapshot: OAI/NumberTheory/BSD/RADCOM (C02, C05, Cat, HeckeWeil).
Root namespaces: Conjectures.Bsd.SeedC02 (nested Sep, BookData);
extra C03 Sheet stack and rational-scalar vocabulary is supplied here.
Carrier: source lemma eclose from C02/Dusk/Asset.lean.
Book and Clear pieces are not exported; see REPORT for the honest gap list.
-/

noncomputable section

namespace Conjectures.Bsd.SeedC03.Sheet

open scoped Classical

variable {C : Sheet} {ι κ : Type*}

namespace Ob

variable {X Y : C.Ob} {s : Finset ι} {f : ι → C.Arr}

def sum (X Y : C.Ob) (s : Finset ι) (f : ι → C.Arr) : C.Arr where
  src := X
  tgt := Y
  run := ∑ i ∈ s, (Arr.comp (Arr.comp Y.id (f i)) X.id).run
  good := AddSubgroup.sum_mem _ fun i _ => (Arr.comp (Arr.comp Y.id (f i)) X.id).good

def sumAll [Finite ι] (X Y : C.Ob) (f : ι → C.Arr) : C.Arr :=
  let := Fintype.ofFinite ι
  X.sum Y Finset.univ f

theorem sum_apply (hf : ∀ i ∈ s, Arr.On (f i) X Y) (x : C.El) :
    X.sum Y s f x = ∑ i ∈ s, f i x := by
  change (∑ i ∈ s, (Arr.comp (Arr.comp Y.id (f i)) X.id).run) x = _
  rw [AddMonoidHom.finsetSum_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← (hf i hi).src, ← (hf i hi).tgt]
  change C.pr (f i).tgt (f i (C.pr (f i).src x)) = _
  rw [C.src_rule (f i).good]
  exact C.pr_self _ (C.tgt_rule (f i).good x)

theorem sumAll_eq [Fintype ι] (X Y : C.Ob) (f : ι → C.Arr) :
    X.sumAll Y f = X.sum Y Finset.univ f := by
  unfold Ob.sumAll
  rw [Subsingleton.elim (Fintype.ofFinite ι) (inferInstance : Fintype ι)]

theorem sumAll_apply [Fintype ι] (hf : ∀ i, Arr.On (f i) X Y) (x : C.El) :
    X.sumAll Y f x = ∑ i, f i x := by
  rw [Ob.sumAll_eq, Ob.sum_apply (fun i _ => hf i)]

end Ob

structure Stack (C : Sheet) (ι : Type*) [Finite ι] where
  part : ι → C.Ob
  total : C.Ob
  inc : ι → C.Arr
  pr : ι → C.Arr
  inc_on (i) : Arr.On (inc i) (part i) total
  pr_on (i) : Arr.On (pr i) total (part i)
  pr_inc (i) : Arr.comp (pr i) (inc i) = (part i).id
  pr_inc_ne {i j} : i ≠ j → Arr.comp (pr i) (inc j) = (part j).zero (part i)
  sum_inc_pr : Ob.sumAll total total (fun i => Arr.comp (inc i) (pr i)) = total.id

namespace Stack

private theorem arr_ext {f g : C.Arr} (hs : f.src = g.src) (ht : f.tgt = g.tgt)
    (h : ∀ x : C.El, f x = g x) : f = g := by
  have h' : f.run = g.run := AddMonoidHom.ext h
  rcases f with ⟨⟩
  rcases g with ⟨⟩
  cases hs
  cases ht
  cases h'
  rfl

theorem pr_inc_apply [Finite ι] (s : C.Stack ι) (i j : ι) [Decidable (i = j)] (x : C.El) :
    s.pr i (s.inc j x) = if i = j then (s.part i).id x else 0 := by
  change Arr.comp (s.pr i) (s.inc j) x = _
  split
  · subst j
    rw [s.pr_inc]
  · rw [s.pr_inc_ne ‹_›]
    rfl

theorem sum_inc_pr_apply [Fintype ι] (s : C.Stack ι) (x : C.El) :
    ∑ i, s.inc i (s.pr i x) = s.total.id x := by
  rw [← s.sum_inc_pr,
    Ob.sumAll_apply (X := s.total) (Y := s.total) (f := fun i => Arr.comp (s.inc i) (s.pr i))
      (fun i => ⟨(s.pr_on i).src, (s.inc_on i).tgt⟩)]
  rfl

variable [Finite ι] [Finite κ]

def lift (s : C.Stack ι) (X : C.Ob) (f : ι → C.Arr) : C.Arr :=
  X.sumAll s.total (fun i => Arr.comp (s.inc i) (f i))

def desc (s : C.Stack ι) (Y : C.Ob) (f : ι → C.Arr) : C.Arr :=
  s.total.sumAll Y (fun i => Arr.comp (f i) (s.pr i))

def diag (s t : C.Stack ι) (f : ι → C.Arr) : C.Arr :=
  s.total.sumAll t.total (fun i => Arr.comp (Arr.comp (t.inc i) (f i)) (s.pr i))

def mat (s : C.Stack ι) (t : C.Stack κ) (f : κ → ι → C.Arr) : C.Arr :=
  t.lift s.total fun j => s.desc (t.part j) (f j)

def box (s : C.Stack ι) (U : ι → C.Cut) : C.Cut :=
  let := Fintype.ofFinite ι
  Finset.univ.sup fun i => (s.inc i).map (U i)

def ofElem [Fintype ι] [DecidableEq ι]
    (part : ι → C.Ob) (total : C.Ob) (inc pr : ι → C.Arr)
    (hi : ∀ i, Arr.On (inc i) (part i) total)
    (hp : ∀ i, Arr.On (pr i) total (part i))
    (hpi : ∀ i j x, pr i (inc j x) = if i = j then (part i).id x else 0)
    (hs : ∀ x, ∑ i, inc i (pr i x) = total.id x) : C.Stack ι where
  part := part
  total := total
  inc := inc
  pr := pr
  inc_on := hi
  pr_on := hp
  pr_inc i := by
    refine arr_ext (hi i).src (hp i).tgt fun x => ?_
    exact (hpi i i x).trans (ite_eq_left rfl)
  pr_inc_ne {i j} h := by
    refine arr_ext (hi j).src (hp i).tgt fun x => ?_
    exact (hpi i j x).trans (ite_eq_right h)
  sum_inc_pr := by
    refine arr_ext rfl rfl fun x => ?_
    rw [Ob.sumAll_apply (X := total) (Y := total) (f := fun i => Arr.comp (inc i) (pr i))
      (fun i => ⟨(hp i).src, (hi i).tgt⟩)]
    exact hs x

def reindex (s : C.Stack ι) (e : κ ≃ ι) : C.Stack κ :=
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  ofElem (fun i => s.part (e i)) s.total (fun i => s.inc (e i)) (fun i => s.pr (e i))
    (fun i => s.inc_on (e i)) (fun i => s.pr_on (e i))
    (fun i j x => by simp only [pr_inc_apply, e.injective.eq_iff])
    (fun x => (e.sum_comp (fun i => s.inc i (s.pr i x))).trans (s.sum_inc_pr_apply x))

def copy (s : C.Stack ι) (p : ι → C.Ob) (h : s.part = p) : C.Stack ι where
  part := p
  total := s.total
  inc := s.inc
  pr := s.pr
  inc_on := h ▸ s.inc_on
  pr_on := h ▸ s.pr_on
  pr_inc := h ▸ s.pr_inc
  pr_inc_ne hp := h ▸ s.pr_inc_ne hp
  sum_inc_pr := s.sum_inc_pr

def nil (C : Sheet) : C.Stack (Fin 0) :=
  ofElem Fin.elim0 0 Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i) (fun x => by
      rw [Finset.univ_eq_empty, Finset.sum_empty]
      have h := C.pr_mem C.zero x
      rw [C.fiber_zero] at h
      exact (AddSubgroup.mem_bot.mp h).symm)

def cons {n : ℕ} (X : C.Ob) (s : C.Stack (Fin n)) : C.Stack (Fin (n + 1)) :=
  let Y := s.total
  ofElem (Fin.cases X s.part) (X.plus Y)
    (Fin.cases (X.inl Y) (fun i => Arr.comp (X.inr Y) (s.inc i)))
    (Fin.cases (X.fst Y) (fun i => Arr.comp (s.pr i) (X.snd Y)))
    (fun i => by
      cases i using Fin.cases
      · exact ⟨rfl, rfl⟩
      · exact ⟨(s.inc_on _).src, rfl⟩)
    (fun i => by
      cases i using Fin.cases
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, (s.pr_on _).tgt⟩)
    (fun i j x => by
      cases i using Fin.cases <;> cases j using Fin.cases
      · rw [ite_eq_left rfl]
        change C.fst X Y (C.inl X Y x) = C.pr X x
        simpa only [map_zero, add_zero] using C.fst_pair X Y x 0
      · rename_i j
        rw [ite_eq_right (Fin.succ_ne_zero j).symm]
        change C.fst X Y (C.inr X Y (s.inc j x)) = 0
        simpa only [map_zero, zero_add] using C.fst_pair X Y 0 (s.inc j x)
      · rename_i i
        rw [ite_eq_right (Fin.succ_ne_zero i)]
        have h : C.snd X Y (C.inl X Y x) = 0 := by
          simpa only [map_zero, add_zero] using C.snd_pair X Y x 0
        change s.pr i (C.snd X Y (C.inl X Y x)) = 0
        rw [h, map_zero]
      · rename_i i j
        have h (z : C.El) : C.snd X Y (C.inr X Y z) = C.pr Y z := by
          simpa only [map_zero, zero_add] using C.snd_pair X Y 0 z
        change s.pr i (C.snd X Y (C.inr X Y (s.inc j x))) = _
        have h' (z : C.El) : s.pr i (C.pr Y z) = s.pr i z := by
          simpa only [(s.pr_on i).src] using C.src_rule (s.pr i).good z
        rw [h, h', s.pr_inc_apply]
        simp)
    (fun x => by
      rw [Fin.sum_univ_succ]
      change C.inl X Y (C.fst X Y x) +
        ∑ i, C.inr X Y (s.inc i (s.pr i (C.snd X Y x))) = _
      rw [← map_sum, s.sum_inc_pr_apply]
      change C.inl X Y (C.fst X Y x) + C.inr X Y (C.pr Y (C.snd X Y x)) = _
      rw [C.src_rule (C.inr_rule X Y)]
      exact C.pair_fst_snd X Y x)

def fin : ∀ {n}, (Fin n → C.Ob) → C.Stack (Fin n)
  | 0, _ => nil C
  | _ + 1, X => cons (X 0) (fin (fun i => X i.succ))

@[simp] lemma fin_part {n} (X : Fin n → C.Ob) : (fin X).part = X := by
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    rw [fin]
    funext i
    cases i using Fin.cases
    · rfl
    · exact congrFun (ih (fun i => X i.succ)) _

end Stack

def stack [Finite ι] (X : ι → C.Ob) : C.Stack ι :=
  let e := Finite.equivFin ι
  ((Stack.fin fun i => X (e.symm i)).reindex e).copy X <| by
    funext i
    change (Stack.fin _).part (e i) = _
    rw [Stack.fin_part, e.symm_apply_apply]

namespace Arr

open Classical in
def qsmul (q : ℚ) (f : C.Arr) : C.Arr :=
  if h : Nonempty (C.Linear ℚ) then
    let := Classical.choice h
    q • f
  else f

end Arr

end Conjectures.Bsd.SeedC03.Sheet

namespace Conjectures.Bsd.SeedC02

namespace Sep

open Real
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC03.Sheet

abbrev Mixer (k D : ℕ) := ((Fin k × Fin D) → ℚ) ≃ₗ[ℚ] ((Fin k × Fin D) → ℚ)

structure Test (D : ℕ) where
  k : ℕ
  [ne : NeZero k]
  le : k ≤ D
  g : Mixer k D

instance testNeZero {D : ℕ} (T : Test D) : NeZero T.k := T.ne

structure Request where
  p : ℕ
  D : ℕ
  ge : 2 ≤ D
  tests : Fin 3 → Test D

instance (r : Request) : NeZero r.D := ⟨by have := r.ge; omega⟩

abbrev eps (p : ℕ) : ℝ := 1 / (p + 1)

def fee (D k : ℕ) : ℝ := 9 * √(log k / log D)

def transpose (D : ℕ) : Mixer D D where
  toFun v ij := v ij.swap
  invFun v ij := v ij.swap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

structure Meets (r : Request) (displ : ∀ k : ℕ, [NeZero k] → Mixer k r.D → ℝ) : Prop where
  upper (i) : displ (r.tests i).k (r.tests i).g ≤ eps r.p + fee r.D (r.tests i).k
  lower : 0.02 ≤ displ r.D (transpose r.D)

variable {C : Sheet}

abbrev row (A : C.Ob) (D : ℕ) := stack (fun _ : Fin D => A)

abbrev rows (A : C.Ob) (k D : ℕ) := row (row A D).total k

abbrev rowRepeat (A : C.Ob) (k D : ℕ) (U : C.Cut) : C.Cut :=
  (rows A k D).box (fun _ => U)

def rowMix (A : C.Ob) {k D : ℕ} (g : Mixer k D) : C.Arr :=
  (rows A k D).mat (rows A k D) fun i j =>
    (row A D).mat (row A D) fun a b =>
      A.id.qsmul (g (Pi.single (j, b) 1) (i, a))

def distSq {L : Type*} [ValLat L] {n : ℕ} (δ : ℝ) (x y : Fin n → L) : ℝ :=
  δ ^ 2 * ∑ i, ∑ j, (len (x i ⊓ x j) + len (y i ⊓ y j) -
    len (x i ⊓ y j) - len (y i ⊓ x j))

def steps (p : ℕ) := (show ∃ n : ℕ, n = 40000 * (p + 1) from ⟨_, rfl⟩).choose

lemma steps_eq (p : ℕ) : steps p = 40000 * (p + 1) :=
  (show ∃ n : ℕ, n = 40000 * (p + 1) from ⟨_, rfl⟩).choose_spec

def mesh (p : ℕ) : ℝ := eps p / 1000

abbrev Request.ix (r : Request) := Fin (steps r.p)

section
variable [C.Length]

def catDispl (r : Request) (A : C.Ob) (x : r.ix → C.Cut)
    (k : ℕ) (g : Mixer k r.D) : ℝ :=
  let u := fun i => rowRepeat A k r.D (x i)
  √(distSq (mesh r.p) u (fun i => (rowMix A g).map (u i)) / (k * r.D))

structure CatMeets (r : Request) (A : C.Ob) (x : r.ix → C.Cut) : Prop where
  one : len A.full = 1
  onRow (i) : x i ≤ (row A r.D).total.full
  anti : Antitone x
  upper (i) : catDispl r A x (r.tests i).k (r.tests i).g ≤
      2 * eps r.p + fee r.D (r.tests i).k
  lower : 0.01 ≤ catDispl r A x r.D (transpose r.D)

end

def CatSep (D₀ : ℕ → ℕ) (C : Sheet) [C.Length] : Prop :=
  ∀ r : Request, D₀ r.p ≤ r.D →
    ∃ (A : C.Ob) (x : r.ix → C.Cut), CatMeets r A x

end Sep

namespace BookData

open MeasureTheory ProbabilityTheory

abbrev readLaw (α : Type) : Measure ℝ :=
  gaussianReal 0 (Real.log (Nat.card α)).toNNReal

abbrev Wire (n : ℕ) := Fin n → Bool

namespace Wire

def zip {n m k : ℕ} (h : n + m = k) : Wire n × Wire m ≃ Wire k :=
  h ▸ Fin.appendEquiv n m

def par {n m k : ℕ} (h : n + m = k) (g : Equiv.Perm (Wire n)) (f : Equiv.Perm (Wire m)) :
    Equiv.Perm (Wire k) :=
  (zip h).symm.trans ((g.prodCongr f).trans (zip h))

def swap {n m k : ℕ} (h : n + m = k) (h' : m + n = k) : Equiv.Perm (Wire k) :=
  (zip h).symm.trans ((Equiv.prodComm _ _).trans (zip h'))

def pad {α : Type} {n m k : ℕ} (h : n + m = k) (f : Wire n → α) (w : Wire k) : α :=
  f ((zip h).symm w).1

end Wire

end BookData

end Conjectures.Bsd.SeedC02

namespace Conjectures.Goldbach

open Filter Topology
open scoped Topology

private lemma eadd_real {ι : Type*} {l : Filter ι} {f : ι → EReal} {a : EReal}
    (hf : Tendsto f l (𝓝 a)) {g : ι → ℝ} {b : ℝ} (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun i => f i + ↑(g i)) l (𝓝 (a + b)) :=
  (EReal.continuousAt_add (p := (a, (b:EReal))) (by simp) (by simp)).tendsto.comp
    (hf.prodMk_nhds (EReal.tendsto_coe.mpr hg))

theorem BsdClosureExportRadcomC02 :
    ∀ {x y : EReal}, (∀ ε : ℝ, 0 < ε → x ≤ y + ε) → x ≤ y := by
  intro x y h
  have ht : Tendsto (fun ε : ℝ => y + ε) (𝓝[>] 0) (𝓝 (y + (0:ℝ))) :=
    eadd_real tendsto_const_nhds nhdsWithin_le_nhds
  simpa using ge_of_tendsto ht (mem_of_superset self_mem_nhdsWithin (fun ε => h ε))

end Conjectures.Goldbach
