import Conjectures.Goldbach.BuchstabD1aMultibandL4.Low.Arithmetic
import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, BuchstabD1a1717GrhThreshold and
BuchstabD1aMultibandL1 at aad9fe7. Adapted from L2c (d48a8dcf) for a fifth marked band and its reward.
-/
section
/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, PortWangRefinedOccupationAsymptoticUpperPremise/Core.lean.
Five marked bands with a sixth unmarked band.
-/

/-! Labelled prime factors and the logarithmic region for their product. -/
open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace LC4

def edge (g : ℕ) : ℝ := (endpoints[g]?.getD 0 : ℝ) / 10000
def band (g : ℕ) : Set ℝ := Set.Ico (edge g) (edge (g+1))
def slot (d : ℕ) (v : List ℕ) (i : Fin (d+1)) := (slots v)[i.val]?.getD 0

variable {d r : ℕ}

def lastExp (t : Fin d → ℝ) := 1 - ∑ i, t i
def region (g : Fin (d+1) → ℕ) : Set (Fin d → ℝ) :=
  {t | (∀ i : Fin d, t i ∈ band (g i.castSucc)) ∧ lastExp t ∈ band (g (Fin.last d))}
def density (t : Fin d → ℝ) : ℝ := (∏ i, 1 / t i) * (1 / lastExp t)
def mass (g : Fin (d+1) → ℕ) : ℝ := ∫ t in region g, density t

def val (q : Fin r → ℕ) := ∏ i, q i
def primes (N : ℕ) (a b : ℝ) : Finset ℕ :=
  (range (2*N+1)).filter fun q =>
    q.Prime ∧ ¬ q ∣ N ∧ (N:ℝ)^a ≤ (q:ℝ) ∧ (q:ℝ) < (N:ℝ)^b

def pool (g : Fin r → ℕ) (N : ℕ) : Finset (Fin r → ℕ) :=
  Fintype.piFinset fun i => primes N (edge (g i)) (edge (g i+1))

def shell (g : Fin r → ℕ) (N : ℕ) : Finset (Fin r → ℕ) :=
  (pool g N).filter fun q => val q < N ∧ (N-val q).Prime

def factorClass (N q : ℕ) : Fin 6 :=
  if (q : ℝ) < (N : ℝ) ^ (108 / 1000 : ℝ) then 0
  else if (q : ℝ) < (N : ℝ) ^ (193 / 1000 : ℝ) then 1
  else if (q : ℝ) < (N : ℝ) ^ (239 / 1000 : ℝ) then 2
  else if (q : ℝ) < (N : ℝ) ^ (3328 / 10000 : ℝ) then 3
  else if (q : ℝ) < (N : ℝ) ^ (3600 / 10000 : ℝ) then 4
  else 5

def occupation (N m : ℕ) :=
  let c := m.primeFactorsList.map (factorClass N)
  [c.count 0, c.count 1, c.count 2, c.count 3, c.count 4, c.count 5]

def applies (N p : ℕ) :=
  let m := N-p
  p.Prime ∧ ¬ p ∣ N ∧ 2 ≤ m ∧ Squarefree m ∧
  ∀ q ∈ m.primeFactorsList, (N : ℝ) ^ (7 / 100 : ℝ) ≤ (q : ℝ)

def targets (d : ℕ) (v : List ℕ) (N : ℕ) :=
  (range N).filter fun p =>
    applies N p ∧ ((N-p).primeFactorsList.length, occupation N (N-p)) = (d+1,v)

end LC4
end

end

section
/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, PortWangSquarefreeOccupationFactorialCount.lean.
Five marked bands with a sixth unmarked band.
-/

theorem LC4.OccFactor : (by
  classical
  exact
    let factorClass : ℕ → ℕ → Fin 6 := fun N q =>
        if (q : ℝ) < (N : ℝ) ^ (108 / 1000 : ℝ) then 0
        else if (q : ℝ) < (N : ℝ) ^ (193 / 1000 : ℝ) then 1
        else if (q : ℝ) < (N : ℝ) ^ (239 / 1000 : ℝ) then 2
        else if (q : ℝ) < (N : ℝ) ^ (3328 / 10000 : ℝ) then 3
        else if (q : ℝ) < (N : ℝ) ^ (3600 / 10000 : ℝ) then 4
        else 5
    let factorClasses : ℕ → ℕ → List (Fin 6) := fun N m =>
      m.primeFactorsList.map (factorClass N)
    let occupation : ℕ → ℕ → List ℕ := fun N m =>
      let c := factorClasses N m
      [c.count 0, c.count 1, c.count 2, c.count 3, c.count 4, c.count 5]
    let occupancyFactors : ℕ → ℕ → Fin 6 → List ℕ := fun N m i =>
      m.primeFactorsList.filter (fun q => factorClass N q == i)
    let arrangements : ℕ → ℕ → Finset (Fin 6 → List ℕ) := fun N m =>
      Fintype.piFinset (fun i => (occupancyFactors N m i).permutations.toFinset)
    let labelled : ℕ → ℕ → Finset (List ℕ) := fun N m =>
      (arrangements N m).image (fun f => f 0 ++ f 1 ++ f 2 ++ f 3 ++ f 4 ++ f 5)
    show Prop from
      ∀ N m : ℕ, Squarefree m → (labelled N m).card = ((occupation N m).map Nat.factorial).prod) := by
  dsimp only
  intro N m hsq
  let factorClass : ℕ → Fin 6 := fun q =>
    if (q : ℝ) < (N : ℝ) ^ (108 / 1000 : ℝ) then 0
    else if (q : ℝ) < (N : ℝ) ^ (193 / 1000 : ℝ) then 1
    else if (q : ℝ) < (N : ℝ) ^ (239 / 1000 : ℝ) then 2
    else if (q : ℝ) < (N : ℝ) ^ (3328 / 10000 : ℝ) then 3
    else if (q : ℝ) < (N : ℝ) ^ (3600 / 10000 : ℝ) then 4
    else 5
  let factorClasses : List (Fin 6) := m.primeFactorsList.map factorClass
  let occupancyFactors : Fin 6 → List ℕ := fun i =>
    m.primeFactorsList.filter (fun q => factorClass q == i)
  let arrangements : Finset (Fin 6 → List ℕ) :=
    Fintype.piFinset (fun i => (occupancyFactors i).permutations.toFinset)
  have hnodup_pf : m.primeFactorsList.Nodup := hsq.nodup_primeFactorsList
  have hnodup_occ : ∀ i : Fin 6, (occupancyFactors i).Nodup := fun i =>
    hnodup_pf.filter _
  have hlen_eq : ∀ i : Fin 6, (occupancyFactors i).length = factorClasses.count i := by
    intro i
    dsimp only [occupancyFactors, factorClasses]
    induction m.primeFactorsList with
    | nil => simp
    | cons a l ih =>
      simp only [List.filter_cons, List.map_cons, List.count_cons]
      by_cases h : factorClass a == i
      · simp only [↓reduceIte, List.length_cons, beq_iff_eq.1 h, beq_self_eq_true, ih]
      · simp only [h, Bool.false_eq_true, ↓reduceIte, ih, add_zero]
  have hinj : Set.InjOn (fun f : Fin 6 → List ℕ => f 0 ++ f 1 ++ f 2 ++ f 3 ++ f 4 ++ f 5) ↑arrangements := by
    intro f hf g hg hEq
    rw [Finset.mem_coe, Fintype.mem_piFinset] at hf hg
    have hlen : ∀ i : Fin 6, (f i).length = (g i).length := fun i => by
      have hf' : (f i).Perm (occupancyFactors i) :=
        List.mem_permutations.1 (List.mem_toFinset.1 (hf i))
      have hg' : (g i).Perm (occupancyFactors i) :=
        List.mem_permutations.1 (List.mem_toFinset.1 (hg i))
      exact hf'.length_eq.trans hg'.length_eq.symm
    have hpre : f 0 ++ f 1 ++ f 2 ++ f 3 ++ f 4 = g 0 ++ g 1 ++ g 2 ++ g 3 ++ g 4 ∧ f 5 = g 5 :=
      List.append_inj hEq (by simp [hlen 0, hlen 1, hlen 2, hlen 3, hlen 4])
    have h0 : f 0 ++ f 1 ++ f 2 ++ f 3 = g 0 ++ g 1 ++ g 2 ++ g 3 ∧ f 4 = g 4 :=
      List.append_inj hpre.1 (by simp [hlen 0, hlen 1, hlen 2, hlen 3])
    have h1 : f 0 ++ f 1 ++ f 2 = g 0 ++ g 1 ++ g 2 ∧ f 3 = g 3 :=
      List.append_inj h0.1 (by simp [hlen 0, hlen 1, hlen 2])
    have h2 : f 0 ++ f 1 = g 0 ++ g 1 ∧ f 2 = g 2 :=
      List.append_inj h1.1 (by simp [hlen 0, hlen 1])
    have h3 : f 0 = g 0 ∧ f 1 = g 1 :=
      List.append_inj h2.1 (hlen 0)
    funext i
    fin_cases i
    · exact h3.1
    · exact h3.2
    · exact h2.2
    · exact h1.2
    · exact h0.2
    · exact hpre.2
  have hcard_img :
      (arrangements.image (fun f => f 0 ++ f 1 ++ f 2 ++ f 3 ++ f 4 ++ f 5)).card = arrangements.card :=
    Finset.card_image_of_injOn hinj
  rw [show ((Fintype.piFinset (fun i : Fin 6 =>
      (m.primeFactorsList.filter (fun q => factorClass q == i)).permutations.toFinset)).image
      (fun f => f 0 ++ f 1 ++ f 2 ++ f 3 ++ f 4 ++ f 5)).card = arrangements.card from hcard_img]
  rw [Fintype.card_piFinset]
  have hcard_each : ∀ i : Fin 6,
      ((occupancyFactors i).permutations.toFinset).card = (factorClasses.count i).factorial := by
    intro i
    rw [List.toFinset_card_of_nodup (List.nodup_permutations _ (hnodup_occ i)),
      List.length_permutations, hlen_eq i]
  simp_rw [hcard_each]
  rw [Fin.prod_univ_succ, Fin.prod_univ_five]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
  rfl

end

section
/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, PortWangRefinedOccupationAsymptoticUpperPremise/Label.lean.
Five marked bands with a sixth unmarked band.
-/

/-!
Use the labelled arrangements of PortWangSquarefreeOccupationFactorialCount.
Their class order is exactly that of the slots, and retaining all labels is
injective because their product recovers the original prime by subtraction.
-/

open Finset
noncomputable section
namespace LC4

theorem slot_le {d : ℕ} (v : List ℕ) (i : Fin (d+1)) : slot d v i ≤ 5 := by
  unfold slot
  cases he : (slots v)[i.val]? with
  | none => exact Nat.zero_le _
  | some q =>
    obtain ⟨j,hj,hq⟩ := List.mem_flatMap.mp (List.mem_of_getElem? he)
    change q ≤ 5
    rw [(List.mem_replicate.mp hq).2]
    simp at hj
    omega

private def bucket (N m : ℕ) (i : Fin 6) :=
  m.primeFactorsList.filter fun q => factorClass N q == i

private def blocks (f : Fin 6 → List ℕ) := f 0 ++ f 1 ++ f 2 ++ f 3 ++ f 4 ++ f 5

private def labels (N m : ℕ) : Finset (List ℕ) :=
  (Fintype.piFinset (fun i => (bucket N m i).permutations.toFinset)).image blocks

private theorem labels_card (N m : ℕ) (h : Squarefree m) :
    (labels N m).card = ((occupation N m).map Nat.factorial).prod :=
  LC4.OccFactor N m h

private theorem bucket_count (N m q : ℕ) (i : Fin 6) :
    (bucket N m i).count q =
      if factorClass N q = i then m.primeFactorsList.count q else 0 := by
  split
  next he => exact List.count_filter (beq_iff_eq.mpr he)
  next he =>
    apply List.count_eq_zero_of_not_mem
    exact fun hm => he (beq_iff_eq.mp (List.mem_filter.mp hm).2)

private theorem blocks_perm (N m : ℕ) :
    (blocks (bucket N m)).Perm m.primeFactorsList := by
  apply List.perm_iff_count.mpr
  intro q
  simp only [blocks,List.count_append,bucket_count]
  generalize factorClass N q = i
  fin_cases i <;> simp

private theorem label_class {N m : ℕ} {l : List ℕ} (hl : l ∈ labels N m) :
    l.Perm m.primeFactorsList ∧
      l.map (fun q => (factorClass N q).val) = slots (occupation N m) := by
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hl
  have hh (i : Fin 6) : (f i).Perm (bucket N m i) :=
    List.mem_permutations.mp (List.mem_toFinset.mp (Fintype.mem_piFinset.mp hf i))
  refine ⟨((((hh 0).append (hh 1)).append (hh 2)).append (hh 3) |>.append (hh 4) |>.append (hh 5)).trans
    (blocks_perm N m),?_⟩
  have he (i : Fin 6) : (f i).map (fun q => (factorClass N q).val) =
      List.replicate ((m.primeFactorsList.map (factorClass N)).count i) i.val := by
    have hn : (m.primeFactorsList.map (factorClass N)).count i = (f i).length := by
      rw [(hh i).length_eq, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
      rfl
    rw [hn]
    refine List.map_eq_replicate_iff.mpr fun q hq => ?_
    exact congrArg Fin.val (beq_iff_eq.mp
      (List.mem_filter.mp ((hh i).mem_iff.mp hq)).2)
  simp only [blocks,List.map_append,he]
  simp [slots,occupation,List.append_assoc]

set_option maxHeartbeats 800000 in
private lemma class_range {N q : ℕ} (hl : (N:ℝ) ^ (7/100:ℝ) ≤ (q:ℝ)) (hu : q < N) :
    (N:ℝ)^edge (factorClass N q).val ≤ q ∧
      (q:ℝ) < (N:ℝ)^edge ((factorClass N q).val+1) := by
  have hn : (q:ℝ) < N := by exact_mod_cast hu
  unfold factorClass
  split_ifs <;> norm_num [edge,endpoints] at * <;>
    exact ⟨by assumption,by assumption⟩

private def vector (d : ℕ) (l : List ℕ) : Fin (d+1) → ℕ :=
  fun i => l[i.val]?.getD 0

private lemma list_vector {l : List ℕ} {d : ℕ} (hl : l.length = d+1) :
    List.ofFn (vector d l) = l := by
  apply List.ext_getElem ((List.length_ofFn).trans hl.symm)
  intro i h₁ h₂
  rw [List.getElem_ofFn]
  exact congrArg (fun o : Option ℕ => o.getD 0) (List.getElem?_eq_getElem h₂)

private lemma in_pool {N p d : ℕ} {l : List ℕ} {v : List ℕ}
    (ha : applies N p) (hv : occupation N (N-p) = v)
    (hl : l ∈ labels N (N-p)) (hlen : l.length = d+1) :
    vector d l ∈ pool (slot d v) N := by
  obtain ⟨hperm,hslots⟩ := label_class hl
  rw [hv] at hslots
  obtain ⟨hp,hpn,hm,_,hrough⟩ := ha
  refine Fintype.mem_piFinset.mpr fun i => ?_
  let q := vector d l i
  have hq : l[i.val]? = some q := by
    have hi : i.val < l.length := hlen.symm ▸ i.isLt
    simp only [q,vector,List.getElem?_eq_getElem hi,Option.getD_some]
  have hmemb : q ∈ (N-p).primeFactorsList := hperm.mem_iff.mp (List.mem_of_getElem? hq)
  have hslot : slot d v i = (factorClass N q).val := by
    rw [slot, ← hslots,List.getElem?_map,hq]
    rfl
  have hpr := Nat.prime_of_mem_primeFactorsList hmemb
  have hlt : q < N := by
    have := Nat.le_of_mem_primeFactorsList hmemb
    have := hp.pos
    omega
  have hnd : ¬ q ∣ N := by
    intro hd
    have hp' : q ∣ p := by
      rw [← Nat.sub_sub_self (by omega : p ≤ N)]
      exact Nat.dvd_sub hd (Nat.dvd_of_mem_primeFactorsList hmemb)
    exact hpn ((Nat.prime_dvd_prime_iff_eq hpr hp).mp hp' ▸ hd)
  rw [hslot]
  exact mem_filter.mpr ⟨mem_range.mpr (show q < 2*N+1 by omega),hpr,hnd,
    class_range (hrough q hmemb) hlt⟩

private def rows (d : ℕ) (v : List ℕ) (N : ℕ) : Finset (Σ _ : ℕ, List ℕ) :=
  (targets d v N).sigma fun p => labels N (N-p)

private lemma row_info {d N : ℕ} {v : List ℕ} {x : Σ _ : ℕ, List ℕ}
    (hx : x ∈ rows d v N) :
    List.ofFn (vector d x.2) = x.2 ∧ N - val (vector d x.2) = x.1 ∧
      vector d x.2 ∈ shell (slot d v) N := by
  classical
  obtain ⟨hp,hl⟩ := mem_sigma.mp hx
  obtain ⟨hpn,ha,he⟩ := mem_filter.mp hp
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  have hm := (label_class hl).1
  have hlen := hm.length_eq.trans h₁
  have hpf := in_pool ha h₂ hl hlen
  have hlist := list_vector hlen
  have hp' : x.1 < N := mem_range.mp hpn
  obtain ⟨hprime,_,h₃,_,_⟩ := ha
  have hval : val (vector d x.2) = N-x.1 := by
    rw [val,← Fin.prod_ofFn,hlist,hm.prod_eq,Nat.prod_primeFactorsList (by omega)]
  have hpv : N - val (vector d x.2) = x.1 := by omega
  refine ⟨hlist,hpv,mem_filter.mpr ⟨hpf,?_,hpv.symm ▸ hprime⟩⟩
  have := hprime.pos
  omega

theorem label_bound_all (d : ℕ) (v : List ℕ) (N : ℕ) :
    (targets d v N).card * (v.map Nat.factorial).prod ≤ (shell (slot d v) N).card := by
  classical
  have hcard : (rows d v N).card = (targets d v N).card * (v.map Nat.factorial).prod := by
    rw [rows,card_sigma,← smul_eq_mul,← sum_const]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨_,ha,he⟩ := mem_filter.mp hp
    rw [labels_card _ _ ha.2.2.2.1,(Prod.mk.inj he).2]
  rw [← hcard]
  refine card_le_card_of_injOn (fun x => vector d x.2) (fun x hx => (row_info hx).2.2) ?_
  intro x hx y hy he
  obtain ⟨hl,hp,_⟩ := row_info hx
  obtain ⟨hl',hp',_⟩ := row_info hy
  exact Sigma.ext (hp.symm.trans ((congrArg (fun q => N-val q) he).trans hp'))
    (heq_of_eq (hl.symm.trans ((congrArg List.ofFn he).trans hl')))

/-- The uniform counting statement restricted to the parameters of the asymptotic. -/
theorem label_bound {d : ℕ} {v : List ℕ} :
    (hv : v.length = 6) → (hs : v.sum = d+1) → ∀ {N : ℕ}, (hN : 2 ≤ N) →
      (targets d v N).card * (v.map Nat.factorial).prod ≤ (shell (slot d v) N).card :=
  fun _ _ {N} _ => label_bound_all d v N

end LC4
end

end

section
/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, PortWangRefinedOccupationAsymptoticUpperPremise/Mesh.lean.
Five marked bands with a sixth unmarked band.
-/

/-! Upper sums of the logarithmic density. An extra mesh width in the
last coordinate accounts for both ends of the product interval. -/

open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace LC4.Grid

variable {d : ℕ}

def step (n : ℕ) : ℝ := 1/n
def cells (d n : ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun _ => range n

def left (n : ℕ) (i : Fin d → ℕ) (j : Fin d) : ℝ := (i j:ℝ) / n
def right (n : ℕ) (i : Fin d → ℕ) (j : Fin d) : ℝ := ((i j:ℝ)+1) / n
def remLo (n : ℕ) (i : Fin d → ℕ) := lastExp (right n i) - step n
def remHi (n : ℕ) (i : Fin d → ℕ) := lastExp (left n i) + step n
def rect (n : ℕ) (i : Fin d → ℕ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun j => Set.Ico (left n i j) (right n i j)

def keep (g : Fin (d+1) → ℕ) (n : ℕ) (i : Fin d → ℕ) : Prop :=
  (∀ j : Fin d, 0.06 ≤ left n i j ∧ edge (g j.castSucc) ≤ right n i j ∧
    left n i j ≤ edge (g j.castSucc + 1)) ∧
  0.06 ≤ remLo n i ∧ edge (g (Fin.last d)) ≤ remHi n i ∧
    remLo n i ≤ edge (g (Fin.last d)+1)

def active (g : Fin (d+1) → ℕ) (n : ℕ) := (cells d n).filter (keep g n)
def value (n : ℕ) (i : Fin d → ℕ) :=
  (∏ j, 1 / left n i j) * (1 / remLo n i)
def fee (n : ℕ) (i : Fin d → ℕ) :=
  (∏ j, (right n i j - left n i j) / left n i j) * (1 / remLo n i)
def total (g : Fin (d+1) → ℕ) (n : ℕ) := ∑ i ∈ active g n, fee n i
def approx (g : Fin (d+1) → ℕ) (n : ℕ) (t : Fin d → ℝ) :=
  ∑ i ∈ active g n, (rect n i).indicator (fun _ => value n i) t

end LC4.Grid
end

end

section
/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, PortWangRefinedOccupationAsymptoticUpperPremise/VolumeBasic.lean.
Five marked bands with a sixth unmarked band.
-/

/-! Measurability and null boundary of the region in the logarithmic coordinates. -/

open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace LC4

variable {d : ℕ} {g : Fin (d+1) → ℕ}

theorem continuous_lastExp : Continuous (lastExp (d:=d)) := by
  unfold lastExp
  fun_prop

theorem measurable_density : Measurable (density (d:=d)) := by
  unfold density lastExp
  fun_prop

theorem measurableSet_region (g : Fin (d+1) → ℕ) : MeasurableSet (region g) := by
  have h : region g =
      (⋂ i : Fin d, (fun t : Fin d → ℝ => t i) ⁻¹' band (g i.castSucc)) ∩
        lastExp ⁻¹' band (g (Fin.last d)) := by
    ext t
    simp [region]
  rw [h]
  exact (MeasurableSet.iInter fun i => measurableSet_Ico.preimage (measurable_pi_apply i)).inter
    (measurableSet_Ico.preimage continuous_lastExp.measurable)

theorem volume_lastExp_eq_zero (hd : 0 < d) (x : ℝ) :
    volume {t : Fin d → ℝ | lastExp t = x} = 0 := by
  let V : AffineSubspace ℝ (Fin d → ℝ) :=
    { carrier := {t | lastExp t = x}
      smul_vsub_vadd_mem' := by
        intro a u v w hu hv hw
        simp only [Set.mem_ofPred_eq, lastExp, vsub_eq_sub, vadd_eq_add, Pi.add_apply,
          Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, Finset.sum_sub_distrib] at hu hv hw ⊢
        linear_combination a * hu - a * hv + hw }
  refine Measure.addHaar_affineSubspace volume V fun h => ?_
  have hz : (0 : Fin d → ℝ) ∈ V := by rw [h]; trivial
  have ho : (fun _ => (1:ℝ)) ∈ V := by rw [h]; trivial
  change lastExp (0 : Fin d → ℝ) = x at hz
  change lastExp (fun _ : Fin d => 1) = x at ho
  simp [lastExp] at hz ho
  have : 0 < (d:ℝ) := by exact_mod_cast hd
  linarith

theorem ae_ne_lastExp (hd : 0 < d) (x : ℝ) :
    ∀ᵐ t : Fin d → ℝ, lastExp t ≠ x :=
  compl_mem_ae_iff.mpr (volume_lastExp_eq_zero hd x)

theorem ae_ne_coord (i : Fin d) (x : ℝ) :
    ∀ᵐ t : Fin d → ℝ, t i ≠ x := by
  exact Measure.ae_eval_ne (α:=fun _ : Fin d => ℝ) (fun _ => volume) i x

theorem edge_bounds {j : ℕ} (hj : j ≤ 5) :
    0.07 ≤ edge j ∧ edge j < edge (j+1) ∧ edge (j+1) ≤ 1 := by
  interval_cases j <;> norm_num [edge,endpoints]

theorem band_bounds {j : ℕ} {x : ℝ} (hj : j ≤ 5) (hx : x ∈ band j) :
    0.07 ≤ x ∧ x ≤ 1 :=
  ⟨(edge_bounds hj).1.trans hx.1, hx.2.le.trans (edge_bounds hj).2.2⟩

theorem region_coord_bounds (hg : ∀ i, g i ≤ 5) {t : Fin d → ℝ} (ht : t ∈ region g)
    (i : Fin d) : 0.07 ≤ t i ∧ t i < 1 :=
  ⟨(band_bounds (hg i.castSucc) (ht.1 i)).1, (ht.1 i).2.trans_le (edge_bounds (hg i.castSucc)).2.2⟩

theorem region_subset_unit (hg : ∀ i, g i ≤ 5) :
    region g ⊆ Set.Icc (fun _ => 0) (fun _ => 1) := by
  intro t ht
  exact ⟨fun i => (by norm_num : (0:ℝ) ≤ 0.07).trans (region_coord_bounds hg ht i).1,
    fun i => (region_coord_bounds hg ht i).2.le⟩

theorem density_pos (hg : ∀ i, g i ≤ 5) {t : Fin d → ℝ} (ht : t ∈ region g) :
    0 < density t := by
  have hp (i : Fin d) : 0 < t i :=
    lt_of_lt_of_le (by norm_num : (0:ℝ) < 0.07) (region_coord_bounds hg ht i).1
  have hf : 0 < lastExp t :=
    lt_of_lt_of_le (by norm_num : (0:ℝ) < 0.07) (band_bounds (hg (Fin.last d)) ht.2).1
  exact mul_pos (Finset.prod_pos fun i _ => one_div_pos.mpr (hp i)) (one_div_pos.mpr hf)

theorem mass_nonneg (hg : ∀ i, g i ≤ 5) : 0 ≤ mass g :=
  setIntegral_nonneg (measurableSet_region g) fun _ ht => (density_pos hg ht).le

theorem weight_bound {t : Fin d → ℝ} {r : ℝ} (ht : ∀ i, 0.06 ≤ t i) (hr : 0.06 ≤ r) :
    ‖(∏ i, 1 / t i) * (1 / r)‖ ≤ (17 : ℝ) ^ (d+1) := by
  have h (y : ℝ) (hy : 0.06 ≤ y) : 0 ≤ 1 / y ∧ 1 / y ≤ 17 := by
    have hy' : 0 < y := by linarith
    exact ⟨(one_div_pos.mpr hy').le, (div_le_iff₀ hy').mpr (by linarith)⟩
  have hprod : (∏ i, 1 / t i) ≤ ∏ _i : Fin d, (17:ℝ) :=
    Finset.prod_le_prod₀ (fun i _ => (h _ (ht i)).1) (fun i _ => (h _ (ht i)).2)
  have h0 : 0 ≤ ∏ i, 1 / t i := Finset.prod_nonneg fun i _ => (h _ (ht i)).1
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
  rw [Real.norm_of_nonneg (mul_nonneg h0 (h _ hr).1), pow_succ]
  exact mul_le_mul hprod (h _ hr).2 (h _ hr).1 (by positivity)

theorem density_bound (hg : ∀ i, g i ≤ 5) {t : Fin d → ℝ} (ht : t ∈ region g) :
    ‖density t‖ ≤ (17 : ℝ) ^ (d+1) := by
  have h : (0.06:ℝ) ≤ 0.07 := by norm_num
  exact weight_bound (fun i => h.trans (region_coord_bounds hg ht i).1)
    (h.trans (band_bounds (hg (Fin.last d)) ht.2).1)

theorem integrableOn_density (hg : ∀ i, g i ≤ 5) : IntegrableOn density (region g) := by
  have hv : volume (region g) ≠ ⊤ :=
    ((measure_mono (region_subset_unit hg)).trans_lt measure_Icc_lt_top).ne
  exact (integrableOn_const (C:=(17:ℝ)^(d+1)) hv).mono' measurable_density.aestronglyMeasurable
    ((ae_restrict_mem (measurableSet_region g)).mono fun _ ht => density_bound hg ht)

theorem continuousAt_density (hg : ∀ i, g i ≤ 5) {t : Fin d → ℝ} (ht : t ∈ region g) :
    ContinuousAt density t := by
  have hp (i : Fin d) : t i ≠ 0 :=
    ((by norm_num : (0:ℝ) < 0.07).trans_le (region_coord_bounds hg ht i).1).ne'
  have hf : lastExp t ≠ 0 :=
    ((by norm_num : (0:ℝ) < 0.07).trans_le (band_bounds (hg (Fin.last d)) ht.2).1).ne'
  unfold density
  refine ContinuousAt.mul ?_ (continuousAt_const.div continuous_lastExp.continuousAt hf)
  exact tendsto_finsetProd (f := fun i (x : Fin d → ℝ) => 1 / x i) (a := fun i => 1 / t i) Finset.univ fun i _ =>
    tendsto_const_nhds.div (continuous_apply i).continuousAt (hp i)

end LC4
end

end

section
/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, PortWangRefinedOccupationAsymptoticUpperPremise/VolumeCell.lean.
Five marked bands with a sixth unmarked band.
-/

/-! Unique cell of a point and a common integrable bound for all mesh sums. -/

open Finset MeasureTheory Filter
open scoped Classical Topology

noncomputable section
namespace LC4.Grid

variable {d : ℕ} {t : Fin d → ℝ} {n : ℕ} {i : Fin d → ℕ}

def InCube (t : Fin d → ℝ) : Prop := ∀ j, 0 ≤ t j ∧ t j < 1

def boxIndex (n : ℕ) (t : Fin d → ℝ) (j : Fin d) : ℕ := ⌊t j * n⌋₊

theorem boxIndex_mem (hn : 0 < n) (ht : InCube t) : boxIndex n t ∈ cells d n := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  apply Fintype.mem_piFinset.mpr
  intro j
  apply mem_range.mpr
  rw [boxIndex, Nat.floor_lt (mul_nonneg (ht j).1 hp.le)]
  simpa using (mul_lt_mul_of_pos_right (ht j).2 hp)

theorem mem_boxIndex_rect (hn : 0 < n) (ht : InCube t) : t ∈ rect n (boxIndex n t) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  apply Set.mem_univ_pi.mpr
  intro j
  exact ⟨(div_le_iff₀ hp).mpr (Nat.floor_le (mul_nonneg (ht j).1 hp.le)),
    (lt_div_iff₀ hp).mpr (Nat.lt_floor_add_one _)⟩

private theorem index_of_mem (hn : 0 < n) (ht : t ∈ rect n i) : boxIndex n t = i := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  funext j
  have hj : left n i j ≤ t j ∧ t j < right n i j := Set.mem_univ_pi.mp ht j
  have hlo : (i j:ℝ) ≤ t j * (n:ℝ) := (div_le_iff₀ hp).mp hj.1
  exact (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans hlo)).mpr
    ⟨hlo, (lt_div_iff₀ hp).mp hj.2⟩

private theorem cube_of_mem (hn : 0 < n) (hi : i ∈ cells d n) (ht : t ∈ rect n i) :
    InCube t := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  intro j
  have hj : left n i j ≤ t j ∧ t j < right n i j := Set.mem_univ_pi.mp ht j
  have hij : i j + 1 ≤ n := mem_range.mp (Fintype.mem_piFinset.mp hi j)
  refine ⟨le_trans (by unfold left; positivity) hj.1, hj.2.trans_le ?_⟩
  rw [right, div_le_iff₀ hp, one_mul]
  exact_mod_cast hij

theorem approx_eval (g : Fin (d+1) → ℕ) (hn : 0 < n) (t : Fin d → ℝ) :
    approx g n t =
      if InCube t ∧ keep g n (boxIndex n t) then value n (boxIndex n t) else 0 := by
  unfold approx
  split_ifs with h
  · have ha : boxIndex n t ∈ active g n := mem_filter.mpr ⟨boxIndex_mem hn h.1, h.2⟩
    rw [sum_eq_single_of_mem (boxIndex n t) ha]
    · exact Set.indicator_of_mem (mem_boxIndex_rect hn h.1) _
    · intro i _ hne
      exact Set.indicator_of_notMem (fun hti => hne (index_of_mem hn hti).symm) _
  · apply sum_eq_zero
    intro i hi
    obtain ⟨hc,hk⟩ := mem_filter.mp hi
    refine Set.indicator_of_notMem (fun hti => h ⟨cube_of_mem hn hc hti, ?_⟩) _
    rwa [index_of_mem hn hti]

def envelope (d : ℕ) : (Fin d → ℝ) → ℝ :=
  (Set.Icc (fun _ => (0:ℝ)) (fun _ => 1)).indicator (fun _ => (17:ℝ)^(d+1))

theorem integrable_envelope (d : ℕ) : Integrable (envelope d) :=
  (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc

theorem approx_bound (g : Fin (d+1) → ℕ) (hn : 0 < n) (t : Fin d → ℝ) :
    ‖approx g n t‖ ≤ envelope d t := by
  rw [approx_eval g hn, envelope]
  split_ifs with h
  · have ht : t ∈ Set.Icc (fun _ => (0:ℝ)) (fun _ => 1) :=
      ⟨fun j => (h.1 j).1, fun j => (h.1 j).2.le⟩
    rw [Set.indicator_of_mem ht]
    exact weight_bound (fun j => (h.2.1 j).1) h.2.2.1
  · rw [norm_zero]
    exact Set.indicator_nonneg (fun _ _ => by positivity) _

end LC4.Grid
end

end

section
/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, PortWangRefinedOccupationAsymptoticUpperPremise/CellIntegral.lean.
Five marked bands with a sixth unmarked band.
-/

/-! Each term of the upper sum integrates to its value times the volume
of its half-open rectangle, including the empty product in dimension zero. -/

open Finset MeasureTheory
noncomputable section
namespace LC4.Grid

variable {d : ℕ}

private theorem rect_measure {n : ℕ} (hn : 0 < n) (i : Fin d → ℕ) :
    MeasurableSet (rect n i) ∧ volume (rect n i) ≠ ⊤ ∧
      volume.real (rect n i) = ∏ j, (right n i j - left n i j) := by
  have h : left n i ≤ right n i := by
    intro j
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (by positivity : 0 ≤ (n:ℝ))
  unfold rect
  refine ⟨MeasurableSet.univ_pi (fun _ => measurableSet_Ico), ?_, ?_⟩
  · rw [Real.volume_pi_Ico]
    exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
  · exact Real.volume_pi_Ico_toReal h

private theorem integrable_cell {n : ℕ} (hn : 0 < n) (i : Fin d → ℕ) :
    Integrable ((rect n i).indicator (fun _ => value n i)) :=
  (integrable_indicator_iff (rect_measure hn i).1).mpr
    (integrableOn_const (rect_measure hn i).2.1)

theorem integrable_approx (g : Fin (d+1) → ℕ) {n : ℕ} (hn : 0 < n) : Integrable (approx g n) :=
  integrable_finsetSum (active g n) fun i _ => integrable_cell hn i

theorem integral_approx (g : Fin (d+1) → ℕ) {n : ℕ} (hn : 0 < n) :
    (∫ t, approx g n t) = total g n := by
  unfold approx total
  rw [integral_finsetSum _ (fun i _ => integrable_cell hn i)]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨hs,_,hvol⟩ := rect_measure hn i
  rw [integral_indicator hs, setIntegral_const, hvol, smul_eq_mul, value, fee,
    ← mul_assoc, ← prod_mul_distrib]
  simp only [mul_one_div]

end LC4.Grid
end

end

section
open Finset LC4 LC4.Grid

namespace L4Occ.Pack

theorem code_spec (b : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    code b f n = ∑ j ∈ range n, f j * b^j := by
  induction n with
  | zero => simp [code]
  | succ n ih => rw [code, ih, sum_range_succ]

variable {d : ℕ}
def indexSum (i : Fin d → ℕ) := ∑ j, i j
end L4Occ.Pack

end

section
open Finset LC4 LC4.Grid MeasureTheory
noncomputable section
namespace L4Occ.Pack

variable {n d j k : ℕ} {x : ℝ}

theorem bot_le (hn : 0 < n) (_hj : j ≤ 5) (hx : x ∈ band j) :
    (bot n j : ℝ) ≤ n*x ∧ n*x < (hi n j:ℝ) / 10000 := by
  obtain ⟨hl,hu⟩ := hx
  have hb := Nat.div_mul_le_self (n*(endpoints[j]?.getD 0)) 10000
  have hb' : (bot n j:ℝ)*10000 ≤ (n:ℝ) * (endpoints[j]?.getD 0:ℕ) := by
    unfold bot
    exact_mod_cast hb
  unfold edge at hl hu
  unfold hi
  rw [Nat.cast_mul]
  constructor
  · linarith only [hb',mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg n)]
  · exact (mul_lt_mul_of_pos_left hu (by positivity : (0:ℝ)<n)).trans_eq
      (mul_div_assoc _ _ _).symm

theorem round {u t : ℕ} {y : ℝ} (hu : 0 < u) (h : (u:ℝ) ≤ y) :
    (t:ℝ) ≤ ((↑(t/u+1 : ℕ)):ℝ) * y := by
  have ht : t < (t/u+1)*u := Nat.lt_mul_div_succ t hu |>.trans_eq (mul_comm ..)
  exact (Nat.cast_le.mpr ht.le).trans (by rw [Nat.cast_mul]; gcongr)

theorem bot_pos (hn : 100 ≤ n) (hj : j ≤ 5) : 1 ≤ bot n j := by
  apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 10000)).mpr
  have hh : 700 ≤ endpoints[j]?.getD 0 := by
    interval_cases j <;> norm_num [endpoints]
  exact le_trans (by norm_num : 1*10000 ≤ 100*700) (Nat.mul_le_mul hn hh)

end L4Occ.Pack
end

end

section
namespace L4Occ.Pack
theorem fixed_eq (f : ℕ → ℕ) : fixed f = f := by
  funext i
  unfold fixed
  split_ifs <;> subst_vars <;> rfl

end L4Occ.Pack

end

section
/- Adapted from Goldbach-Proofs, PortWangCorrectionGridOccupationEnumeration, Apache-2.0. -/
namespace L4Occ.Pack
def entries := (List.range 9).flatMap fun k => (comps 6 (k+3)).map (k+3, ·)
def patterns := entries.toFinset

theorem enumeration :
    (∀ (rank : ℕ) (v : List ℕ),
        (rank, v) ∈ entries ↔ 3 ≤ rank ∧ rank ≤ 11 ∧ v.length = 6 ∧ v.sum = rank) ∧ entries.Nodup := by
  let make := fun t w => comps w t
  have spec : ∀ w t : ℕ, (∀ v : List ℕ, v ∈ make t w ↔ v.length = w ∧ v.sum = t) ∧
      (make t w).Nodup := by
    intro w
    induction w with
    | zero =>
      intro t
      change (∀ v : List ℕ, v ∈ (if t = 0 then [[]] else []) ↔ _) ∧ _
      cases t <;> simp [make,comps]
    | succ w ih =>
      intro t
      have eq : make t (w+1) = (List.range (t+1)).flatMap
          (fun k => (make (t-k) w).map (k :: ·)) := by rfl
      rw [eq]
      constructor
      · intro v
        simp only [List.mem_flatMap, List.mem_range, List.mem_map]
        constructor
        · rintro ⟨k, hk, u, hu, rfl⟩
          obtain ⟨hlen, hsum⟩ := (ih (t-k)).1 u |>.mp hu
          simp only [List.length_cons, List.sum_cons]
          omega
        · cases v with
          | nil => simp
          | cons k u =>
            simp only [List.length_cons, List.sum_cons]
            rintro ⟨h1,h2⟩
            exact ⟨k, by omega, u, ((ih (t-k)).1 u).mpr (by omega), rfl⟩
      · apply List.nodup_flatMap.mpr
        constructor
        · exact fun k _ => (ih (t-k)).2.map (by intro u v h; exact (List.cons.inj h).2)
        · refine List.pairwise_lt_range.imp ?_
          intro i j hij
          apply List.disjoint_left.mpr
          intro z hi hj
          obtain ⟨u, _, rfl⟩ := List.mem_map.mp hi
          obtain ⟨v, _, e⟩ := List.mem_map.mp hj
          exact hij.ne (List.cons.inj e).1.symm
  constructor
  · intro r v
    unfold entries
    simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ⟨k,hk,u,hu,rfl,rfl⟩
      exact ⟨by omega, by omega, ((spec 6 (k+3)).1 u).mp hu⟩
    · rintro ⟨ha,hb,hv⟩
      exact ⟨r-3, by omega, v, ((spec 6 (r-3+3)).1 v).mpr (by rw [Nat.sub_add_cancel ha]; exact hv),
        Nat.sub_add_cancel ha, rfl⟩
  · unfold entries
    apply List.nodup_flatMap.mpr
    constructor
    · exact fun k _ => (spec 6 (k+3)).2.map (by intro u v h; exact (Prod.mk.inj h).2)
    · refine List.pairwise_lt_range.imp ?_
      intro i j hij
      apply List.disjoint_left.mpr
      intro z hi hj
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hi
      obtain ⟨v, _, e⟩ := List.mem_map.mp hj
      have := (Prod.mk.inj e).1
      omega

end L4Occ.Pack

end

section
open Finset LC4 LC4.Grid
namespace L4Occ.Pack.Dense
theorem tree_sum (b : ℕ) (f : ℕ → ℕ) (k a n : ℕ) :
    tree b f k a n = ∑ i ∈ range n, f (a+i) * b^i := by
  induction k generalizing a n with
  | zero => rw [tree,code_spec]
  | succ k ih =>
    rw [tree]
    split
    · have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl <;> simp
    rw [ih,ih,sum_mul]
    conv => rhs; arg 1; arg 1; rw [show n = n/2 + (n-n/2) by omega]
    rw [sum_range_add]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [Nat.add_assoc,mul_assoc,← pow_add,add_comm i]


theorem trim_sum (b : ℕ) (f : ℕ → ℕ) (n lo up : ℕ)
    (hs : ∀ i, i < lo ∨ up ≤ i → f i = 0) :
    trim b f n lo up = ∑ i ∈ range n, f i * b ^ i := by
  let a := min lo n
  let k := min (n-a) (up-a)
  have ha : a ≤ lo := min_le_left _ _
  have hak : a+k ≤ n := by dsimp [a,k]; omega
  have hz : (∑ i ∈ range a, f i * b^i) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [hs i (Or.inl ((mem_range.mp hi).trans_le ha)), zero_mul]
  have he : (∑ i ∈ range (a+k), f i * b^i) = ∑ i ∈ range n, f i * b^i := by
    apply sum_subset (range_mono hak)
    intro i hi ho
    rw [mem_range] at hi ho
    rw [hs i (Or.inr (by dsimp [k] at ho; omega)),zero_mul]
  change tree b f 16 a k * b ^ a = _
  rw [← he,sum_range_add,hz,zero_add,tree_sum,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_assoc, ← pow_add, Nat.add_comm i a]

theorem block_sum (d n j : ℕ) :
    block d n j = ∑ i ∈ range n, w n j i * base d ^ i := by
  apply trim_sum
  intro i hi'
  unfold w
  split <;> omega

theorem tailBlock_sum (d n j : ℕ) :
    tailBlock d n j = ∑ i ∈ range (n+1), lastW d n j i * base d ^ i := by
  apply trim_sum
  intro i hi'
  unfold lastW
  split <;> omega
variable {d : ℕ}
def packed (n : ℕ) (g : Fin (d+1) → ℕ) :=
  (∏ j : Fin d, block d n (g j.castSucc)) * tailBlock d n (g (Fin.last d))
def pay (n : ℕ) (g : Fin (d+1) → ℕ) (i : Fin d → ℕ) :=
  if indexSum i ≤ n then
    (∏ j, w n (g j.castSucc) (i j)) * lastW d n (g (Fin.last d)) (n-indexSum i)
  else 0

end L4Occ.Pack.Dense

end

section
/- Adapted from Goldbach-Proofs contributors, BuchstabD1a1717GrhThreshold, Apache-2.0. -/
open Finset LC4 LC4.Grid MeasureTheory
noncomputable section
namespace L4Occ.Pack.Dense
private theorem digit {ι : Type*} (s : Finset ι) (a t : ι → ℕ)
    {b n : ℕ} (hn : 0 < n) (hb : ∑ i ∈ s, a i < b) :
    (∑ i ∈ s, if t i = n then a i else 0) =
    ((∑ i ∈ s, a i * b^(t i)) / b^n) % b := by
  let x := fun i => if t i < n then a i * b^(t i) else 0
  let y := fun i => if t i = n then a i else 0
  let z := fun i => if n < t i then a i * b^(t i - (n+1)) else 0
  have bp : 0 < b := Nat.zero_lt_of_lt hb
  have eq : (∑ i ∈ s, a i * b^(t i)) =
      (∑ i ∈ s, x i) + b^n * ((∑ i ∈ s, y i) + b * ∑ i ∈ s, z i) := by
    rw [mul_sum,← sum_add_distrib,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rcases lt_trichotomy (t i) n with h|h|h
    · simp [x,y,z,h,h.ne,not_lt.mpr h.le]
    · simp [x,y,z,h,mul_comm]
    · simp only [x,y,z,ite_eq_left h,ite_eq_right h.ne',ite_eq_right (not_lt.mpr h.le),zero_add]
      conv => lhs; rw [← Nat.add_sub_of_le h, pow_add, pow_succ]
      ring
  have hy : ∑ i ∈ s, y i < b := lt_of_le_of_lt (sum_le_sum (fun i _ => by
    dsimp [y]; split <;> simp)) hb
  have hx : ∑ i ∈ s, x i < b^n := by
    calc
      _ ≤ ∑ i ∈ s, a i * b^(n-1) := by
        apply sum_le_sum
        intro i _
        dsimp [x]
        split
        · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right bp (by omega))
        · exact Nat.zero_le _
      _ < b*b^(n-1) := by rw [← sum_mul]; exact Nat.mul_lt_mul_of_pos_right hb (by positivity)
      _ = b^n := by rw [← pow_succ', Nat.sub_add_cancel hn]
  rw [eq,Nat.add_mul_div_left _ _ (pow_pos bp n),Nat.div_eq_of_lt hx,zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hy]


variable {d : ℕ}
theorem packed_spec {n : ℕ} (hn : 0 < n) (hu : n ≤ 48000) (g : Fin (d+1) → ℕ) :
    ∑ i ∈ cells d n, pay n g i = extract d n (packed n g) := by
  let s := cells d n ×ˢ range (n+1)
  let a := fun p : (Fin d → ℕ) × ℕ =>
    (∏ j, w n (g j.castSucc) (p.1 j)) * lastW d n (g (Fin.last d)) p.2
  let t := fun p : (Fin d → ℕ) × ℕ => indexSum p.1 + p.2
  have eq : packed n g = ∑ p ∈ s, a p * base d ^ t p := by
    simp only [packed,block_sum,tailBlock_sum]
    rw [prod_univ_sum,sum_mul,sum_product]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    simp only [a,t,indexSum,prod_mul_distrib,← prod_pow_eq_pow_sum,pow_add]
    ring
  have hcap : ∑ p ∈ s, a p < base d := by
    have hw (j : ℕ) : (∑ i ∈ range n, w n j i) < 2^64 := by
      refine lt_of_le_of_lt (sum_le_sum (g:=fun _ => S+1) fun i _ => ?_) ?_
      · unfold w
        split
        · exact Nat.succ_le_succ (Nat.div_le_self _ _)
        · exact Nat.zero_le _
      · rw [sum_const,smul_eq_mul,card_range]
        unfold S
        omega
    have hl : (∑ i ∈ range (n+1), lastW d n (g (Fin.last d)) i) < 2^64 := by
      refine lt_of_le_of_lt (sum_le_sum (g:=fun _ => 48000*S+1) fun i _ => ?_) ?_
      · unfold lastW
        split
        · exact Nat.succ_le_succ ((Nat.div_le_self _ _).trans (Nat.mul_le_mul_right _ hu))
        · exact Nat.zero_le _
      · rw [sum_const,smul_eq_mul,card_range]
        unfold S
        omega
    unfold s a cells base
    rw [sum_product]
    simp_rw [← mul_sum]
    rw [← sum_mul,← prod_univ_sum,pow_succ]
    apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_left hl (by positivity : 0 < (2^64:ℕ)^d))
    apply Nat.mul_le_mul_right
    exact (Finset.prod_le_prod (fun j _ => (hw (g j.castSucc)).le)).trans_eq (by simp)
  rw [extract,eq,← digit s a t hn hcap,sum_product]
  apply sum_congr rfl
  intro i _
  dsimp only [pay,t,a]
  split
  next h =>
    rw [sum_eq_single_of_mem (n-indexSum i) (mem_range.mpr (by omega))]
    · rw [ite_eq_left (Nat.add_sub_of_le h)]
    · intro k _ hne
      rw [ite_eq_right (by omega)]
  next h =>
    symm
    exact sum_eq_zero fun k _ => ite_eq_right (by omega)


variable {n d j k : ℕ} {x : ℝ}

theorem w_bound (hn : 100 ≤ n) (hj : j ≤ 5) (hx : x ∈ band j)
    (hl : (k:ℝ) ≤ n*x) (hu : (n:ℝ)*x < k+1) :
    1/x ≤ (n:ℝ) * w n j k / S := by
  obtain ⟨h₁,h₂⟩ := bot_le (by omega : 0 < n) hj hx
  have hb : bot n j ≤ k := by apply Nat.le_of_lt_succ; exact_mod_cast (show (bot n j : ℝ) < ((k+1:ℕ):ℝ) by
    push_cast; linarith)
  have hk : k*10000 < hi n j := by
    exact_mod_cast (show (k:ℝ)*10000 < (hi n j:ℝ) by linarith)
  have hp : 0 < x := by linarith [(band_bounds hj hx).1]
  rw [w,ite_eq_left ⟨hb,hk⟩,div_le_div_iff₀ hp (by norm_num [S] : (0:ℝ)<S),one_mul]
  exact (round (t:=S) ((bot_pos hn hj).trans hb) hl).trans_eq (by ring)

theorem last_bound (hn : 100 ≤ n) (hj : j ≤ 5) (hx : x ∈ band j)
    (hl : (k-d:ℕ) ≤ (n:ℝ)*x) (hu : (n:ℝ)*x ≤ k) :
    1/x ≤ (lastW d n j k:ℝ)/S := by
  obtain ⟨h₁,h₂⟩ := bot_le (by omega : 0 < n) hj hx
  have hb : bot n j ≤ k := Nat.cast_le.mp (h₁.trans hu)
  have hk : (k-d)*10000 < hi n j := by
    exact_mod_cast (show ((k-d:ℕ):ℝ)*10000 < (hi n j:ℝ) by linarith)
  have hp : 0 < x := by linarith [(band_bounds hj hx).1]
  rw [lastW,ite_eq_left ⟨hb,hk⟩,div_le_div_iff₀ hp (by norm_num [S] : (0:ℝ)<S),one_mul]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<n)
  have hv : ((max (bot n j) (k-d):ℕ):ℝ) ≤ n*x := by rw [Nat.cast_max]; exact max_le h₁ hl
  rw [← Nat.cast_mul]
  exact (round (t:=n*S) ((bot_pos hn hj).trans (le_max_left ..)) hv).trans_eq (by ring)

def height (n : ℕ) (g : Fin (d+1) → ℕ) (i : Fin d → ℕ) : ℝ :=
  (n:ℝ)^d * pay n g i / (S:ℝ)^(d+1)

theorem covers (hn : 100 ≤ n) {g : Fin (d+1) → ℕ} (hg : ∀ i, g i ≤ 5)
    {t : Fin d → ℝ} (ht : t ∈ region g) {i : Fin d → ℕ} (hi : t ∈ rect n i) :
    density t ≤ height n g i := by
  have hp : (0:ℝ) < n := by positivity
  have hr (j : Fin d) : (i j : ℝ) ≤ n*t j ∧ (n:ℝ)*t j < i j + 1 := by
    have h := hi j (Set.mem_univ j)
    rw [mul_comm]
    exact ⟨(div_le_iff₀ hp).mp h.1,(lt_div_iff₀ hp).mp h.2⟩
  have hb : (indexSum i:ℝ) ≤ n * ∑ j, t j := by
    rw [indexSum,Nat.cast_sum,mul_sum]
    exact sum_le_sum fun j _ => (hr j).1
  have hu : (n:ℝ) * ∑ j, t j ≤ (indexSum i:ℝ)+d := by
    rw [mul_sum,indexSum,Nat.cast_sum]
    simpa [sum_add_distrib] using sum_le_sum (s:=univ) fun j _ => (hr j).2.le
  have hz : 0 ≤ (n:ℝ)*lastExp t :=
    mul_nonneg hp.le ((by norm_num : (0:ℝ) ≤ 0.07).trans (band_bounds (hg _) ht.2).1)
  have hle : indexSum i ≤ n := Nat.cast_le.mp (show (indexSum i:ℝ) ≤ n by
    unfold lastExp at hz; linarith)
  have hl : ((n-indexSum i-d:ℕ):ℝ) ≤ n*lastExp t := by
    rcases le_total d (n-indexSum i) with h|h
    · rw [Nat.cast_sub h,Nat.cast_sub hle,lastExp]; linarith
    · simpa only [Nat.sub_eq_zero_of_le h,Nat.cast_zero] using hz
  have hu' : (n:ℝ)*lastExp t ≤ ((n-indexSum i:ℕ):ℝ) := by
    rw [Nat.cast_sub hle,lastExp]; linarith
  have hm := last_bound hn (hg _) ht.2 hl hu'
  have hw (j : Fin d) := w_bound hn (hg _) (ht.1 j) (hr j).1 (hr j).2
  refine (mul_le_mul (prod_le_prod₀ (s:=univ) (fun j _ => one_div_nonneg.mpr
    ((by norm_num : (0:ℝ) ≤ 0.07).trans (region_coord_bounds hg ht j).1))
    (fun j _ => hw j)) hm (one_div_nonneg.mpr
      ((by norm_num : (0:ℝ) ≤ 0.07).trans (band_bounds (hg _) ht.2).1))
      (by positivity)).trans_eq ?_
  simp only [height,pay,ite_eq_left hle,Nat.cast_mul,Nat.cast_prod,prod_div_distrib,
    prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,pow_succ]
  ring

theorem grid_bound {n d : ℕ} (hn : 100 ≤ n) (hu : n ≤ 48000)
    {g : Fin (d+1) → ℕ} (hg : ∀ i, g i ≤ 5) :
    mass g ≤ (extract d n (packed n g) : ℝ) / (S:ℝ)^(d+1) := by
  have hp : 0 < n := by omega
  let F := fun i : Fin d → ℕ => (rect n i).indicator (fun _ => height n g i)
  have hf (i) : Integrable (F i) :=
    (integrable_indicator_iff (LC4.Grid.rect_measure hp i).1).mpr
      (integrableOn_const (LC4.Grid.rect_measure hp i).2.1)
  have hnneg (t : Fin d → ℝ) (i) : 0 ≤ F i t := by
    unfold F Set.indicator height
    split <;> positivity
  rw [mass,← integral_indicator (measurableSet_region g)]
  calc
    _ ≤ ∫ t, ∑ i ∈ cells d n, F i t := by
      refine integral_mono ((integrableOn_density hg).integrable_indicator
        (measurableSet_region g)) (integrable_finsetSum _ (fun i _ => hf i)) ?_
      intro t
      by_cases ht : t ∈ region g
      · have hcube : InCube t := fun j => ⟨(by norm_num : (0:ℝ) ≤ 0.07).trans
          (region_coord_bounds hg ht j).1,(region_coord_bounds hg ht j).2⟩
        have h := mem_boxIndex_rect hp hcube
        refine le_trans ?_ (single_le_sum (f:=fun i => F i t) (fun i _ => hnneg t i)
          (boxIndex_mem hp hcube))
        rw [Set.indicator_of_mem ht]; dsimp only [F]; rw [Set.indicator_of_mem h]
        exact covers hn hg ht h
      · rw [Set.indicator_of_notMem ht]
        exact sum_nonneg (fun i _ => hnneg t i)
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => hf i),← packed_spec hp hu,Nat.cast_sum,
        Finset.sum_div]
      refine sum_congr rfl fun i _ => ?_
      obtain ⟨hm,_,hv⟩ := LC4.Grid.rect_measure hp i
      dsimp only [F]; rw [integral_indicator hm,setIntegral_const,hv,smul_eq_mul]
      have he (j : Fin d) : right n i j - left n i j = 1/(n:ℝ) := by
        unfold right left; ring
      simp only [he,prod_const,card_univ,Fintype.card_fin,height,one_div,inv_pow]
      have hn' : (n:ℝ) ≠ 0 := by positivity
      field_simp


end L4Occ.Pack.Dense
end

end

section
open Filter LC4 Finset
namespace L4Occ.Pack.Dense
theorem raw_eq (d n : ℕ) (v : List ℕ) : raw d n v = packed n (slot d v) := by
  simp only [raw,fixed_eq,packed,slot,Fin.val_castSucc,Fin.val_last]
  rw [Fin.prod_univ_eq_prod_range (fun i => block d n ((slots v)[i]?.getD 0))]
  rw [← List.prod_toFinset _ List.nodup_range,List.toFinset_range]

theorem price_lt (d : ℕ) (v : List ℕ) (hc : coeff v ≠ 0) :
    (coeff v:ℝ) * mass (slot d v) / ((v.map Nat.factorial).prod:ℝ) <
      (fee d v:ℝ) / S := by
  have hs : 0 < S := by unfold S; norm_num
  have hf : 0 < (v.map Nat.factorial).prod := by
    refine List.prod_pos fun a ha => ?_
    obtain ⟨n,_,rfl⟩ := List.mem_map.mp ha
    exact Nat.factorial_pos n
  have hm := grid_bound (n:=mesh d) (by unfold mesh; split <;> norm_num)
    (by unfold mesh; split <;> norm_num) (slot_le (d:=d) v)
  rw [← raw_eq] at hm
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) ?_
  rw [← mul_div_assoc,div_div,div_lt_div_iff₀ (by positivity) (by positivity)]
  have h := Nat.lt_mul_div_succ (coeff v * extract d (mesh d) (raw d (mesh d) v) * S)
    (show 0 < S^(d+1) * (v.map Nat.factorial).prod by positivity)
  rw [mul_comm (fee d v:ℝ),fee,ite_eq_right hc]
  exact_mod_cast h

end L4Occ.Pack.Dense

end
