import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.RenderStep

/-! Local congruence classes for the base modulus, before any possible
exceptional conductor is introduced. A single free-center class works
for all four kinds of ordinary joints. -/

namespace GN06.ColumnCRT

open Finset Segments Reuse ReuseRows ReuseBridge Intersections GridClash
open GridStep.Grid

noncomputable section
open scoped Classical

variable {S : Segment} {b j s q : ℕ} {ρ : ℤ}

def prior (q : ℕ) : ℕ := if q = 2 then 1 else 0

def oddPart (S : Segment) (b j : ℕ) := Centers.modulus (S.oddSet b j)

theorem modulus_eq (S : Segment) (hz : 2 ≤ cut b j) :
    baseModulus S b j = 8 * oddPart S b j := by
  have h₂ : 2 ∈ S.used (cut b j) := mem_union_left _
    (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hz), Nat.prime_two⟩)
  have he : 2 * oddPart S b j = Centers.modulus (S.used (cut b j)) :=
    mul_prod_erase _ (fun p => p) h₂
  rw [baseModulus, ← he, ← Nat.mul_assoc]

theorem small_mem (S : Segment) (hz : 5 ≤ cut b j) (hq : q.Prime) (h5 : q ≤ 5) :
    q ∈ S.used (cut b j) :=
  mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (h5.trans hz)), hq⟩)

theorem used_iff (hs : S.Fits b j) (hz : 5 ≤ cut b j) (hq : q.Prime) :
    q ∣ baseModulus S b j ↔ q ∈ S.used (cut b j) := by
  constructor
  · intro hd
    by_cases h₂ : q = 2
    · exact small_mem S hz hq (by omega)
    rw [modulus_eq S (by omega : 2 ≤ cut b j)] at hd
    have h8 : ¬ q ∣ 8 := by
      intro hm
      have hdiv : q ∣ 2 := hq.dvd_of_dvd_pow (show q ∣ 2^3 from hm)
      exact h₂ ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hdiv)
    exact mem_of_mem_erase ((hs.odd_dvd_iff hq).mp ((hq.dvd_mul.mp hd).resolve_left h8))
  · intro h
    exact (show q ∣ Centers.modulus (S.used (cut b j)) from
      dvd_prod_of_mem (fun p => p) h).trans (Nat.dvd_mul_left _ 4)

/-- Fixed old translation class for both copies in every row. -/
structure Shift (S : Segment) (b j : ℕ) (ρ : ℤ) : Prop where
  even : (2:ℤ) ∣ ρ
  mult : (15:ℤ) ∣ ρ
  matches_old : ∀ q ∈ S.used (cut b j), (prior q:ℤ) + ρ ≡ S.value q [ZMOD (q:ℤ)]

theorem find_shift (hs : S.Fits b j) (hz : 5 ≤ cut b j) :
    ∃ ρ : ℤ, Shift S b j ρ := by
  let f := fun q => if q = 2 then 0 else S.value q
  obtain ⟨r,_,hr⟩ := Centers.crt_residue hs.primes f
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,h₂,h₃,h₅,_⟩ := hs
  have h2 : r % 2 = 0 := hr 2 (small_mem S hz (by decide) (by decide))
  have h3 : r % 3 = 0 :=
    (show r % 3 = S.value 3 % 3 from hr 3 (small_mem S hz (by decide) (by decide))).trans h₃
  have h5 : r % 5 = 0 :=
    (show r % 5 = S.value 5 % 5 from hr 5 (small_mem S hz (by decide) (by decide))).trans h₅
  have h15 : 15 ∣ r := (show Nat.Coprime 3 5 by decide).mul_dvd_of_dvd_of_dvd
    (Nat.dvd_of_mod_eq_zero h3) (Nat.dvd_of_mod_eq_zero h5)
  refine ⟨r,by omega,by omega,?_⟩
  intro q hq
  rw [← Int.natCast_add, Int.natCast_modEq_iff]
  by_cases he : q = 2
  · subst q
    change (1+r) % 2 = S.value 2 % 2
    omega
  · simpa only [f,prior,he,↓reduceIte,zero_add,Nat.ModEq] using hr q hq

theorem common_free (hs : S.Fits b j) (hq : q ∈ S.used (cut b j)) :
    (q:ℤ) ∣ (prior q:ℤ) + oddPart S b j := by
  by_cases he : q = 2
  · subst q
    have h : oddPart S b j % 2 = 1 := Gate.TreeBuild.old_odd hs
    change (2:ℤ) ∣ 1 + (oddPart S b j:ℤ)
    omega
  · have h : q ∣ oddPart S b j :=
      (hs.odd_dvd_iff (hs.primes q hq)).mpr (mem_erase.mpr ⟨he,hq⟩)
    simpa only [prior,he,↓reduceIte,Int.natCast_zero,zero_add,Int.natCast_dvd_natCast] using h

theorem free_data (hs : S.Fits b j) (hz : 5 ≤ cut b j) :
    oddPart S b j % 2 = 1 ∧ 15 ∣ oddPart S b j :=
  ⟨Gate.TreeBuild.old_odd hs,
    (show Nat.Coprime 3 5 by decide).mul_dvd_of_dvd_of_dvd
      ((hs.odd_dvd_iff (by decide : Nat.Prime 3)).mpr
        (S.small_odd_mem (by decide) (by decide) (by omega)))
      ((hs.odd_dvd_iff (by decide : Nat.Prime 5)).mpr
        (S.small_odd_mem (by decide) (by decide) hz))⟩

theorem Shift.exit_ok (hr : Shift S b j ρ) (hs : S.Fits b j)
    (hq : q ∈ S.used (cut b j)) (t : ℕ) :
    ¬ (q:ℤ) ∣ (prior q:ℤ) + (ρ + exits S t) := by
  obtain ⟨_,_,_,_,_,_,_,hend,_,_,_,_,hu,_⟩ := hs
  let d := Obstruction.neighbor (if t < 2 then S.output₁ else S.output₂)
    (decide (t % 2 = 0))
  have hd : d ∈ S.block.last := by
    rw [hend]
    unfold d Obstruction.neighbor
    split <;> split <;> simp [pair]
  have he := (hr.matches_old q hq).add_right (d:ℤ)
  rw [← add_assoc]
  intro h
  have hc := he.dvd_iff.mp h
  rw [← Int.natCast_add, Int.natCast_dvd_natCast] at hc
  exact hu d hd q hq hc

theorem Shift.entry_small (hr : Shift S b j ρ) (hs : S.Fits b j)
    (hq : q.Prime) (h5 : q ≤ 5) (t : ℕ) :
    (q:ℤ) ∣ (prior q:ℤ) + (ρ + entries S t) := by
  obtain ⟨_,_,_,_,_,hcent,_⟩ := hs
  have hin : (15:ℤ) ∣ entries S t ∧ entries S t % 2 = 1 := by
    have := hcent S.input₁ (by simp)
    have := hcent S.input₂ (by simp)
    unfold entries
    split <;> omega
  have hq' : q = 2 ∨ q = 3 ∨ q = 5 := by
    have := hq.two_le
    have := hq.eq_two_or_odd
    omega
  have := hr.mult
  have := hr.even
  rcases hq' with rfl | rfl | rfl <;> norm_num [prior] <;> omega

/-- A unit relative to the global residue at each new source, and
a nonzero label for both half-steps. -/
structure Local (q : ℕ) (α β w : ℤ) : Prop where
  first : ¬ (q:ℤ) ∣ w - α
  middle : ∀ e : ℤ, e = 1 ∨ e = -1 → ¬ (q:ℤ) ∣ (prior q:ℤ) + (w+e)
  last : ∀ e : ℤ, e = 1 ∨ e = -1 → ¬ (q:ℤ) ∣ β - (w+e)

variable {α β w w' : ℤ}

theorem Local.congr (h : Local q α β w) (hw : w' ≡ w [ZMOD (q:ℤ)]) :
    Local q α β w' := by
  refine ⟨fun hd => h.first ((hw.sub_right α).dvd_iff.mp hd),?_,?_⟩
  · intro e he hd
    exact h.middle e he (((hw.add_right e).add_left _).dvd_iff.mp hd)
  · intro e he hd
    exact h.last e he (((Int.ModEq.refl β).sub (hw.add_right e)).dvd_iff.mp hd)

theorem sign_unit (hq : q.Prime) {e : ℤ} (he : e = 1 ∨ e = -1) :
    ¬ (q:ℤ) ∣ e := by
  have hh : ¬ (q:ℤ) ∣ 1 := by
    rw [Int.natCast_dvd]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hq.one_lt
  rcases he with rfl | rfl
  · exact hh
  · exact fun hd => hh (Int.dvd_neg.mp hd)

private theorem small_local (hq : q.Prime) (ha : ¬ (q:ℤ) ∣ (prior q:ℤ) + α)
    (hb : (q:ℤ) ∣ (prior q:ℤ) + β) : Local q α β (prior q) := by
  have hp : (q:ℤ) ∣ (prior q:ℤ) + prior q := by
    by_cases h : q = 2
    · subst q
      decide
    · simp [prior, h]
  constructor
  · intro hd
    apply ha
    convert Int.dvd_sub hp hd using 1
    omega
  · intro e he hd
    rw [← add_assoc] at hd
    exact sign_unit hq he ((Int.dvd_add_right hp).mp hd)
  · intro e he hd
    apply sign_unit hq he
    convert Int.dvd_sub (Int.dvd_sub hb hp) hd using 1
    omega

/-- At most five residue classes are ruled out for one center. -/
def roots (q : ℕ) (α β : ℤ) : Finset ℤ :=
  {α, -(prior q:ℤ)-1, -(prior q:ℤ)+1, β-1, β+1}

theorem roots_card (q : ℕ) (α β : ℤ) : (roots q α β).card ≤ 5 := by
  unfold roots
  apply (card_insert_le ..).trans
  apply Nat.succ_le_succ
  apply (card_insert_le ..).trans
  apply Nat.succ_le_succ
  apply (card_insert_le ..).trans
  apply Nat.succ_le_succ
  apply (card_insert_le ..).trans
  simp

private theorem large_local (hq : q.Prime) (h5 : 5 < q) (α β : ℤ) :
    ∃ r : ℕ, Local q α β r := by
  have hcard : ((roots q α β).image (Translate.residue q)).card < (range q).card := by
    rw [card_range]
    exact (card_image_le.trans (roots_card ..)).trans_lt h5
  obtain ⟨r,hr,hbad⟩ := exists_mem_notMem_of_card_lt_card hcard
  have avoid (y : ℤ) (hy : y ∈ roots q α β) : ¬ (q:ℤ) ∣ (r:ℤ) - y := by
    intro hd
    have he := (Translate.residue_eq hq).mpr (Int.modEq_of_dvd hd)
    have he' : Translate.residue q r = r := by
      rw [Translate.residue, ← Int.natCast_mod, Nat.mod_eq_of_lt (mem_range.mp hr),
        Int.toNat_natCast]
    exact hbad (mem_image.mpr ⟨y,hy,he.trans he'⟩)
  refine ⟨r,avoid α (by simp [roots]),?_,?_⟩
  · intro e he hd
    apply avoid (-(prior q:ℤ)-e) (by rcases he with rfl | rfl <;> simp [roots])
    convert hd using 1
    omega
  · intro e he hd
    apply avoid (β-e) (by rcases he with rfl | rfl <;> simp [roots])
    convert Int.dvd_neg.mpr hd using 1
    omega

theorem local_center (hq : q.Prime) (ha : ¬ (q:ℤ) ∣ (prior q:ℤ) + α)
    (hb : q ≤ 5 → (q:ℤ) ∣ (prior q:ℤ) + β) :
    ∃ r : ℕ, Local q α β r ∧ (q ≤ 5 → r = prior q) := by
  by_cases h5 : q ≤ 5
  · exact ⟨_,small_local hq ha (hb h5),fun _ => rfl⟩
  obtain ⟨r,hr⟩ := large_local hq (Nat.lt_of_not_ge h5) α β
  exact ⟨r,hr,fun h => (h5 h).elim⟩

/-- CRT on all used primes, including 2. No higher power of 2 is
needed to impose oddness. The representative determines a class mod 8. -/
theorem Shift.center (hr : Shift S b j ρ) (hs : S.Fits b j) (hz : 5 ≤ cut b j)
    (t : ℕ) : ∃ w : ℤ, w % 2 = 1 ∧ (15:ℤ) ∣ w ∧
      ∀ q ∈ S.used (cut b j), Local q (ρ + exits S t) (ρ + entries S t) w := by
  have pick (p : ℕ) (h : p ∈ S.used (cut b j)) :=
    local_center (hs.primes p h) (hr.exit_ok hs h t)
      (fun h5 => hr.entry_small hs (hs.primes p h) h5 t)
  let f (p : ℕ) := if h : p ∈ S.used (cut b j) then (pick p h).choose else 0
  have hf (p : ℕ) (h : p ∈ S.used (cut b j)) :
      Local p (ρ + exits S t) (ρ + entries S t) (f p) ∧ (p ≤ 5 → f p = prior p) := by
    unfold f
    rw [dite_eq_left h]
    exact (pick p h).choose_spec
  obtain ⟨w,_,hw⟩ := Centers.crt_residue hs.primes f
  have small (p : ℕ) (hp : p.Prime) (h5 : p ≤ 5) : w % p = prior p % p := by
    have h := small_mem S hz hp h5
    rw [hw p h, (hf p h).2 h5]
  have h₂ : w % 2 = 1 := small 2 (by decide) (by decide)
  have h₃ : w % 3 = 0 := small 3 (by decide) (by decide)
  have h₅ : w % 5 = 0 := small 5 (by decide) (by decide)
  have h15 : 15 ∣ w := (show Nat.Coprime 3 5 by decide).mul_dvd_of_dvd_of_dvd
    (Nat.dvd_of_mod_eq_zero h₃) (Nat.dvd_of_mod_eq_zero h₅)
  exact ⟨w,by omega,by omega,fun q hq =>
    (hf q hq).1.congr (Int.natCast_modEq_iff.mpr (hw q hq))⟩

structure Classes (S : Segment) (b j : ℕ) (ρ : ℤ) (C : ℕ → ℤ) : Prop where
  shift : Shift S b j ρ
  parity : ∀ t, C t % 2 = 1
  mult : ∀ t, (15:ℤ) ∣ C t
  good : ∀ t, ∀ q ∈ S.used (cut b j), Local q (ρ + exits S t) (ρ + entries S t) (C t)

theorem choose_classes (hs : S.Fits b j) (hz : 5 ≤ cut b j) :
    ∃ ρ C, Classes S b j ρ C := by
  obtain ⟨ρ,hr⟩ := find_shift hs hz
  let h := hr.center hs hz
  exact ⟨ρ,fun t => (h t).choose,hr,fun t => (h t).choose_spec.1,
    fun t => (h t).choose_spec.2.1,fun t => (h t).choose_spec.2.2⟩

variable {C : ℕ → ℤ}

def column (s : ℕ) (ρ : ℤ) (C : ℕ → ℤ) (i : Fin (dimension s)) : ℤ :=
  if i.val % 6 < 2 then ρ else C (i.val % 6-2)

theorem row_entry {d l : ℕ} (hd : d ≤ 2^s) (hl : l < 2) :
    extendZero (column s ρ C) (6*d+l) = ρ := by
  have hi : 6*d+l < dimension s := by unfold dimension; omega
  rw [extendZero, dite_eq_left hi, column]
  exact ite_eq_left (show (6*d+l) % 6 < 2 by omega)

theorem mid_entry {d t : ℕ} (hd : d < 2^s) (ht : t < 4) :
    extendZero (column s ρ C) (6*d+2+t) = C t := by
  have hi : 6*d+2+t < dimension s := by unfold dimension; omega
  rw [extendZero, dite_eq_left hi, column]
  dsimp only
  rw [ite_eq_right (by omega : ¬ (6*d+2+t) % 6 < 2),
    show (6*d+2+t) % 6-2 = t by omega]

theorem Classes.edge (h : Classes S (2^s) j ρ C) (hs : S.Fits (2^s) j)
    (hq : q ∈ S.used (cut (2^s) j)) (e : Reuse.Edge) (he : e ∈ (diagram S s).edges) :
    let z := extendZero (column s ρ C)
    ¬ (q:ℤ) ∣ (prior q:ℤ) + (z e.u + e.h) ∧
      ¬ (q:ℤ) ∣ (z e.v + e.c) - (z e.u + e.h) := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp he
  have hx := mem_range.mp ha
  have hd : a/16 < 2^s := by omega
  have hl : a % 2 < 2 := by omega
  have ht : a/2 % 4 < 4 := by omega
  have hg := h.good (a/2 % 4) q hq
  simp only [Standard.edge]
  split <;> dsimp only
  · rw [row_entry hd.le hl, mid_entry hd ht, add_zero]
    exact ⟨h.shift.exit_ok hs hq _,hg.first⟩
  · rw [row_entry (Nat.succ_le_of_lt hd) hl, mid_entry hd ht]
    have he : (if a % 2 = 0 then (1:ℤ) else -1) = 1 ∨
        (if a % 2 = 0 then (1:ℤ) else -1) = -1 := by split <;> simp
    exact ⟨hg.middle _ he,hg.last _ he⟩

theorem Classes.marks (h : Classes S (2^s) j ρ C) (hs : S.Fits (2^s) j)
    (hq : q ∈ S.used (cut (2^s) j)) (p : Mark) (hp : p ∈ allMarks S s) :
    ¬ (q:ℤ) ∣ (prior q:ℤ) + (extendZero (column s ρ C) p.1 + p.2) := by
  rcases mem_union.mp hp with hp | hp
  · obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    exact (h.edge hs hq e he).1
  · obtain ⟨⟨l,t⟩,hm,rfl⟩ := mem_image.mp hp
    have hl : l < 2 := mem_range.mp (mem_product.mp hm).1
    dsimp only
    rw [row_entry le_rfl hl]
    exact h.shift.exit_ok hs hq t

variable {x c : Fin (dimension s) → ℤ} {M : ℕ}

def InClass (M : ℕ) (x c : Fin (dimension s) → ℤ) : Prop :=
  ∀ i, x i ≡ c i [ZMOD (M:ℤ)]

theorem InClass.coordinate (h : InClass M x c) (u : ℕ) :
    extendZero x u ≡ extendZero c u [ZMOD (M:ℤ)] := by
  unfold extendZero
  split
  · exact h _
  · exact Int.ModEq.refl _

theorem InClass.box_mem {n : Fin (dimension s) → ℕ} (h : InClass M x c)
    {y : Fin (dimension s) → ℤ} (hy : y ∈ box M x n) : InClass M y c := by
  intro i
  obtain ⟨a,_,ha⟩ := mem_image.mp (Fintype.mem_piFinset.mp hy i)
  apply Int.ModEq.trans _ (h i)
  rw [← ha]
  exact Int.add_mul_emod_self_left _ _ _

theorem Classes.residues (h : Classes S (2^s) j ρ C) (hs : S.Fits (2^s) j)
    (hz : 5 ≤ cut (2^s) j)
    (hx : InClass (baseModulus S (2^s) j) x (column s ρ C)) :
    ColumnResidues S s j (baseModulus S (2^s) j) prior ρ x := by
  refine ⟨dvd_refl _,h.shift.even,h.shift.matches_old,?_,?_,?_⟩
  · intro y hy q hq hmax ho hd
    exact False.elim (ho ((used_iff hs hz hq).mp hd))
  · intro d hd l hl
    exact (hx.coordinate (6*d+l)).trans (by rw [row_entry hd hl])
  · intro q _ hq hd p hp
    have he := (((hx.coordinate p.1).of_dvd (Int.natCast_dvd_natCast.mpr hd)).add_right p.2)
      |>.add_left (prior q:ℤ)
    exact fun hdiv => h.marks hs ((used_iff hs hz hq).mp hd) p hp (he.dvd_iff.mp hdiv)

/-- Absolute values are used only for coprimality. No sign or size
hypothesis on the chosen lattice point is needed. -/
theorem Classes.label_unit (h : Classes S (2^s) j ρ C) (hs : S.Fits (2^s) j)
    (hz : 5 ≤ cut (2^s) j)
    (hx : InClass (baseModulus S (2^s) j) x (column s ρ C))
    (e : Reuse.Edge) (he : e ∈ (diagram S s).edges) :
    ((diagram S s).H.label (dimension s) (extendZero x) origin e).natAbs.Coprime
      (baseModulus S (2^s) j) := by
  apply Nat.coprime_of_dvd
  intro q hq hd hm
  have hu := (hx.coordinate e.u).add_right e.h
  have hv := (hx.coordinate e.v).add_right e.c
  have hh := (hv.sub hu).of_dvd (Int.natCast_dvd_natCast.mpr hm)
  apply (h.edge hs ((used_iff hs hz hq).mp hm) e he).2
  apply hh.dvd_iff.mp
  rw [← Int.natCast_dvd, Form.label, Edge.delta, eval_origin, eval_origin] at hd
  convert hd using 1
  omega

theorem base_pos (hs : S.Fits b j) (hz : 5 ≤ cut b j) :
    1 < baseModulus S b j := by
  have ho := (free_data hs hz).1
  rw [modulus_eq S (by omega : 2 ≤ cut b j)]
  omega

/-- Set each coordinate in an arbitrary prescribed interval of M
consecutive integers, retaining the given class. -/
theorem lift (hM : 1 < M) (c L : Fin (dimension s) → ℤ) :
    ∃ x, InClass M x c ∧ ∀ i, L i ≤ x i ∧ x i < L i + M := by
  have hp : (0:ℤ) < M := by omega
  refine ⟨fun i => L i + (c i - L i) % (M:ℤ),?_,?_⟩
  · intro i
    dsimp only
    have he : (c i - L i) % (M:ℤ) ≡ c i - L i [ZMOD (M:ℤ)] := Int.emod_emod _ _
    simpa using he.add_left (L i)
  · intro i
    have := Int.emod_nonneg (c i - L i) hp.ne'
    have := Int.emod_lt_of_pos (c i - L i) hp
    dsimp only
    omega

/-- A box base with both the single-column congruences and the reduced
classes needed by a prime-counting input on the entire box. -/
theorem exists_column (hs : S.Fits (2^s) j) (hz : 5 ≤ cut (2^s) j)
    (L : Fin (dimension s) → ℤ) :
    let M := baseModulus S (2^s) j
    ∃ ρ C x, Classes S (2^s) j ρ C ∧ InClass M x (column s ρ C) ∧
      ColumnResidues S s j M prior ρ x ∧ (∀ i, L i ≤ x i ∧ x i < L i + M) ∧
      ∀ n, ∀ y ∈ box M x n, ∀ e ∈ (diagram S s).edges,
        ((diagram S s).H.label (dimension s) (extendZero y) origin e).natAbs.Coprime M := by
  obtain ⟨ρ,C,h⟩ := choose_classes hs hz
  obtain ⟨x,hx,hL⟩ := lift (base_pos hs hz) (column s ρ C) L
  exact ⟨ρ,C,x,h,hx,h.residues hs hz hx,hL,fun _ _ hy => h.label_unit hs hz (hx.box_mem hy)⟩

/-! Ordinary joints on the same classes. -/

def RowClass (S : Segment) (b j : ℕ) (ρ : ℤ) : Row → Prop
  | .free a d => ∀ l, (Row.pick a d l:ℤ) ≡ oddPart S b j [ZMOD (baseModulus S b j:ℤ)]
  | .copied a d => ∀ l, (Row.pick a d l:ℤ) ≡ ρ [ZMOD (baseModulus S b j:ℤ)]

def MidClass (S : Segment) (b j : ℕ) (C : ℕ → ℤ) (w : Row.Slot → ℕ) : Prop :=
  ∀ t, (w t:ℤ) ≡ C (slot t) [ZMOD (baseModulus S b j:ℤ)]

variable {L R : Row} {W : Row.Slot → ℕ}

theorem used_dvd (hq : q ∈ S.used (cut b j)) : (q:ℤ) ∣ (baseModulus S b j:ℤ) :=
  Int.natCast_dvd_natCast.mpr ((show q ∣ Centers.modulus (S.used (cut b j)) from
    dvd_prod_of_mem (fun p => p) hq).trans (Nat.dvd_mul_left _ 4))

theorem free_mod (hs : S.Fits b j) (hq : q ∈ S.used (cut b j)) :
    (oddPart S b j:ℤ) ≡ -(prior q:ℤ) [ZMOD (q:ℤ)] := by
  apply Int.modEq_of_dvd
  rw [show -(prior q:ℤ) - oddPart S b j = -((prior q:ℤ) + oddPart S b j) by omega]
  exact Int.dvd_neg.mpr (common_free hs hq)

theorem choose_odd {a : ℕ} {w : ℤ}
    (hz : 5 ≤ cut b j) (hw : w % 2 = 1) (ha : (a:ℤ) ≡ w [ZMOD (baseModulus S b j:ℤ)]) :
    a % 2 = 1 := by
  have he := ha.of_dvd (used_dvd (small_mem S hz (by decide : Nat.Prime 2) (by decide)))
  change (a:ℤ) % 2 = w % 2 at he
  omega

theorem choose_mult {a : ℕ} {w : ℤ}
    (hz : 5 ≤ cut b j) (hw : (15:ℤ) ∣ w) (ha : (a:ℤ) ≡ w [ZMOD (baseModulus S b j:ℤ)]) :
    15 ∣ a := by
  have hd (p : ℕ) (hp : p.Prime) (h5 : p ≤ 5) (h15 : p ∣ 15) : p ∣ a := by
    apply Int.natCast_dvd_natCast.mp
    apply (ha.of_dvd (used_dvd (small_mem S hz hp h5))).dvd_iff.mpr
    exact (Int.natCast_dvd_natCast.mpr h15).trans hw
  exact (show Nat.Coprime 3 5 by decide).mul_dvd_of_dvd_of_dvd
    (hd 3 (by decide) (by decide) (by decide)) (hd 5 (by decide) (by decide) (by decide))

theorem neighbor_cast {a : ℕ} (ha : a % 2 = 1) (l : Bool) :
    (Obstruction.neighbor a l:ℤ) = a + if l then 1 else -1 := by
  unfold Obstruction.neighbor
  split <;> omega

theorem RowClass.source (h : RowClass S b j ρ L) (hs : S.Fits b j) (hz : 5 ≤ cut b j)
    (hq : q ∈ S.used (cut b j)) (i : Row.Edge) :
    (Row.source S L i:ℤ) ≡ ρ + exits S (slot i.2) [ZMOD (q:ℤ)] ∨
    ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ (Row.source S L i:ℤ) ≡ -(prior q:ℤ) + e [ZMOD (q:ℤ)] := by
  cases L with
  | free a d =>
    have ha := choose_odd hz (show (oddPart S b j:ℤ) % 2 = 1 by
      have := (free_data hs hz).1; omega) (h i.2.1)
    rw [Row.source, neighbor_cast ha]
    refine Or.inr ⟨_,?_,(((h i.2.1).of_dvd (used_dvd hq)).trans (free_mod hs hq)).add_right _⟩
    split <;> simp
  | copied a d =>
    rw [Row.source, Int.natCast_add, exits_slot]
    exact Or.inl (((h i.1).of_dvd (used_dvd hq)).add_right _)

theorem RowClass.target (h : RowClass S b j ρ R) (hs : S.Fits b j)
    (hq : q ∈ S.used (cut b j)) (i : Row.Edge) :
    (Row.target S R i:ℤ) ≡ ρ + entries S (slot i.2) [ZMOD (q:ℤ)] ∨
    (Row.target S R i:ℤ) ≡ -(prior q:ℤ) [ZMOD (q:ℤ)] := by
  cases R with
  | free a d => exact Or.inr (((h i.1).of_dvd (used_dvd hq)).trans (free_mod hs hq))
  | copied a d =>
    rw [Row.target, Int.natCast_add, entries_slot]
    exact Or.inl (((h i.1).of_dvd (used_dvd hq)).add_right _)

private theorem Classes.incoming (h : Classes S b j ρ C) (hs : S.Fits b j)
    (hz : 5 ≤ cut b j) (hL : RowClass S b j ρ L) (i : Row.Edge) {w : ℕ}
    (hw : (w:ℤ) ≡ C (slot i.2) [ZMOD (baseModulus S b j:ℤ)])
    (hq : q ∈ S.used (cut b j)) :
    ¬ q ∣ prior q + Row.source S L i ∧ ¬ (q:ℤ) ∣ (w:ℤ) - Row.source S L i := by
  rw [← Int.natCast_dvd_natCast, Int.natCast_add]
  have hc := hw.of_dvd (used_dvd hq)
  have hh := h.good (slot i.2) q hq
  rcases hL.source hs hz hq i with he | ⟨e,he,ha⟩
  · exact ⟨fun hd => h.shift.exit_ok hs hq _ ((he.add_left _).dvd_iff.mp hd),
      fun hd => hh.first ((hc.sub he).dvd_iff.mp hd)⟩
  · constructor
    · intro hd
      have := (ha.add_left (prior q:ℤ)).dvd_iff.mp hd
      rw [show (prior q:ℤ) + (-(prior q:ℤ) + e) = e by omega] at this
      exact sign_unit (hs.primes q hq) he this
    · intro hd
      apply hh.middle (-e) (by omega)
      convert (hc.sub ha).dvd_iff.mp hd using 1
      omega

private theorem Classes.outgoing (h : Classes S b j ρ C) (hs : S.Fits b j)
    (hz : 5 ≤ cut b j) (hR : RowClass S b j ρ R) (i : Row.Edge) {w : ℕ}
    (hw : (w:ℤ) ≡ C (slot i.2) [ZMOD (baseModulus S b j:ℤ)])
    (hq : q ∈ S.used (cut b j)) :
    ¬ q ∣ prior q + Obstruction.neighbor w i.1 ∧
      ¬ (q:ℤ) ∣ (Row.target S R i:ℤ) - Obstruction.neighbor w i.1 := by
  rw [← Int.natCast_dvd_natCast, Int.natCast_add, neighbor_cast (choose_odd hz (h.parity _) hw)]
  let e : ℤ := if i.1 then 1 else -1
  have he : e = 1 ∨ e = -1 := by unfold e; split <;> simp
  have hc := (hw.of_dvd (used_dvd hq)).add_right e
  have hh := h.good (slot i.2) q hq
  refine ⟨fun hd => hh.middle e he ((hc.add_left _).dvd_iff.mp hd),?_⟩
  intro hd
  rcases hR.target hs hq i with ha | ha
  · exact hh.last e he ((ha.sub hc).dvd_iff.mp hd)
  · apply hh.middle e he
    convert Int.dvd_neg.mpr ((ha.sub hc).dvd_iff.mp hd) using 1
    omega

/-- One slot can be tested independently of every other middle center.
For fixed slot t, take i = (true,t) and i = (false,t). -/
theorem Classes.slot_data (h : Classes S b j ρ C) (hs : S.Fits b j)
    (hz : 5 ≤ cut b j) (hL : RowClass S b j ρ L) (hR : RowClass S b j ρ R)
    (i : Row.Edge) {w : ℕ}
    (hw : (w:ℤ) ≡ C (slot i.2) [ZMOD (baseModulus S b j:ℤ)])
    (hbefore : Row.source S L i < w) (hafter : Obstruction.neighbor w i.1 < Row.target S R i) :
    (w - Row.source S L i).Coprime (baseModulus S b j) ∧
    (Row.target S R i - Obstruction.neighbor w i.1).Coprime (baseModulus S b j) ∧
    ∀ q ∈ S.used (cut b j), ¬ q ∣ prior q + Row.source S L i ∧
      ¬ q ∣ prior q + Obstruction.neighbor w i.1 := by
  refine ⟨?_,?_,fun _ hq => ⟨(h.incoming hs hz hL i hw hq).1,
    (h.outgoing hs hz hR i hw hq).1⟩⟩
  · apply Nat.coprime_of_dvd
    intro q hq hd hm
    rw [← Int.natCast_dvd_natCast, Int.natCast_sub hbefore.le] at hd
    exact (h.incoming hs hz hL i hw ((used_iff hs hz hq).mp hm)).2 hd
  · apply Nat.coprime_of_dvd
    intro q hq hd hm
    rw [← Int.natCast_dvd_natCast, Int.natCast_sub hafter.le] at hd
    exact (h.outgoing hs hz hR i hw ((used_iff hs hz hq).mp hm)).2 hd

/-- This includes free to free and both transitions at a grid boundary. -/
theorem Classes.joint (h : Classes S b j ρ C) (hs : S.Fits b j)
    (hz : 5 ≤ cut b j) (hL : RowClass S b j ρ L) (hR : RowClass S b j ρ R)
    (hw : MidClass S b j C W)
    (hbefore : ∀ i, Row.source S L i < Row.center W i)
    (hafter : ∀ i, Row.middle W i < Row.target S R i) :
    ∀ e ∈ Row.incidences S L R W, e.2.Coprime (baseModulus S b j) ∧
      ∀ q ∈ S.used (cut b j), ¬ q ∣ prior q + e.1 := by
  intro e he
  have ok (i : Row.Edge) := h.slot_data hs hz hL hR i (hw i.2) (hbefore i) (hafter i)
  rcases mem_union.mp he with he | he
  · obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact ⟨(ok i).1,fun q hq => ((ok i).2.2 q hq).1⟩
  · obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact ⟨(ok i).2.1,fun q hq => ((ok i).2.2 q hq).2⟩

/-- Transfer all prescribed classes to the assembled rows and centers.
Both the exterior data and the lattice offset may be chosen independently
within their prescribed classes. -/
theorem rendered_classes {G : GridStep.Grid S s} {k : ℕ} {n : Fin (dimension s) → ℕ}
    {I : Finset ℕ} {X : ℕ → Fin (dimension s) → ℤ} {B : ℕ → ℤ}
    {t : ℕ → Bits → ℕ} {u v : ℕ → ℕ} {r : ℕ → Row} {D D₀ : ℕ → Row.Slot → ℕ}
    (hg : G.Good k) (hm : G.M = baseModulus S (2^s) j)
    (hb : G.W ⊆ box G.M c n) (hc : InClass G.M c (column s ρ C))
    (hx : ∀ a ∈ I, X a ∈ G.C.front (bits s))
    (hB : ∀ a ∈ I, (G.M:ℤ) ∣ B a)
    (hr : Rendered S G.C.weights I t X B u v D₀ r D)
    (hf : ∀ i ∉ windows I t s (2^s+1), RowClass S (2^s) j ρ (Row.free (u i) (v i)))
    (hw : ∀ i ∉ covered I t s, MidClass S (2^s) j C (D₀ i)) :
    (∀ i, RowClass S (2^s) j ρ (r i)) ∧ ∀ i, MidClass S (2^s) j C (D i) := by
  have hv (a : ℕ) (ha : a ∈ I) (ω : Bits) (hω : ω ∈ words (bits s))
      (p : ℕ) (hp : p < dimension s) :
      ((vertices (diagram S s) G.C.weights (extendZero (X a)) (B a) ω p).toNat:ℤ) ≡
        extendZero (column s ρ C) p [ZMOD (baseModulus S (2^s) j:ℤ)] := by
    have hpos := (hr.placed a ha ω hω).1 p hp
    rw [Int.toNat_of_nonneg (by omega), ← hm]
    exact (hg.vertex_mod hb (hx a ha) (hB a ha) ω p hp).trans (hc.coordinate _)
  constructor
  · intro i
    by_cases hi : i ∈ windows I t s (2^s+1)
    · obtain ⟨a,ha,ω,hω,d,hd,rfl⟩ := mem_windows_iff.mp hi
      have hd' := Nat.le_of_lt_succ hd
      rw [(hr.placed a ha ω hω).2.1 d hd', copied, RowClass]
      intro l
      have hl := index_lt l
      rw [pick_pos]
      have he := hv a ha ω hω (6*d+index l) (by unfold dimension; omega)
      rwa [row_entry hd' hl] at he
    · rw [hr.off i hi]
      exact hf i hi
  · intro i
    by_cases hi : i ∈ covered I t s
    · obtain ⟨a,ha,ω,hω,d,hd,rfl⟩ := mem_windows_iff.mp
        (show i ∈ windows I t s (2^s) from hi)
      rw [(hr.placed a ha ω hω).2.2 d hd]
      intro l
      have hl := slot_lt l
      have he := hv a ha ω hω (6*d+2+slot l) (by unfold dimension; omega)
      rw [mid_entry hd hl] at he
      exact he
    · rw [hr.centers i hi]
      exact hw i hi

theorem free_ends {a d : ℕ} (hs : S.Fits b j) (hz : 5 ≤ cut b j)
    (h : RowClass S b j ρ (Row.free a d)) :
    (15 ∣ a ∧ a % 2 = 1) ∧ (15 ∣ d ∧ d % 2 = 1) ∧
      ∀ x ∈ pair a d, ∀ q ∈ S.used (cut b j), ¬ q ∣ prior q + x := by
  obtain ⟨ho,hm⟩ := free_data hs hz
  have ok (l : Bool) : 15 ∣ Row.pick a d l ∧ Row.pick a d l % 2 = 1 :=
    ⟨choose_mult hz (by omega) (h l),choose_odd hz (by omega) (h l)⟩
  refine ⟨ok true,ok false,?_⟩
  intro x hx q hq
  obtain ⟨l,k,rfl⟩ := Row.mem_pair.mp hx
  rw [← Int.natCast_dvd_natCast, Int.natCast_add, neighbor_cast (ok l).2, ← add_assoc]
  have he := ((h l).of_dvd (used_dvd hq)).add_left (prior q:ℤ)
  rw [Int.dvd_add_right (he.dvd_iff.mpr (common_free hs hq))]
  exact sign_unit (hs.primes _ hq) (by split <;> simp)

def reserve (a d : ℕ) : Finset ℤ := (pair a d).image Nat.cast

theorem reserve_card (a d : ℕ) : (reserve a d).card ≤ 4 := by
  apply card_image_le.trans
  unfold pair
  apply (card_insert_le ..).trans
  apply Nat.succ_le_succ
  apply (card_insert_le ..).trans
  apply Nat.succ_le_succ
  apply (card_insert_le ..).trans
  simp

/-- With endpoint centers in the common free class, the simultaneous
sieve need only reserve the four final offsets. -/
theorem Classes.low {P : Layout} (h : Classes S (2^s) j ρ C)
    (hs : S.Fits (2^s) j) (hz : 5 ≤ cut (2^s) j)
    (hp : Translate.Bounds.Protected (2^s) j (baseModulus S (2^s) j) prior P.value
      (reserve P.stop₁ P.stop₂))
    (hstart : RowClass S (2^s) j ρ (.free P.start₁ P.start₂))
    (hstop : RowClass S (2^s) j ρ (.free P.stop₁ P.stop₂))
    (h₁ : 1 < P.start₁) (h₂ : P.start₁ + 2 < P.start₂)
    (h₃ : P.start₂ + 3 < P.stop₁) (h₄ : P.stop₁ + 2 < P.stop₂) :
    P.Low (2^s) (advance j) := by
  have ha := free_ends hs hz hstart
  have hd := free_ends hs hz hstop
  have hr := h.residues hs hz (x := column s ρ C) (fun _ => Int.ModEq.refl _)
  apply hr.low hp hs hz h.shift.mult h₁ h₂ h₃ h₄
  · intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact ha.1
    · exact ha.2.1
    · exact hd.1
    · exact hd.2.1
  · exact fun t ht q _ hq hm => hd.2.2 t ht q ((used_iff hs hz hq).mp hm)
  · exact fun _ ht => mem_image_of_mem _ ht

/-- One progression representative after any lower bound. -/
theorem next_point (hM : 1 < M) (r : ℤ) (L : ℕ) :
    ∃ x : ℕ, L ≤ x ∧ x < L + M ∧ (x:ℤ) ≡ r [ZMOD (M:ℤ)] := by
  have hm : (0:ℤ) < M := by omega
  have hn := Int.emod_nonneg (r - L) hm.ne'
  have hu := Int.emod_lt_of_pos (r - L) hm
  refine ⟨((L:ℤ) + (r-L) % M).toNat, by omega, by omega, ?_⟩
  rw [Int.toNat_of_nonneg (by omega)]
  have he : (r - L) % (M:ℤ) ≡ r - L [ZMOD (M:ℤ)] := Int.emod_emod _ _
  simpa using he.add_left (L:ℤ)

/-- The specified free-center residue can be realized with width
exceeding two in any interval of length twice the base modulus. -/
theorem free_pair (hs : S.Fits b j) (hz : 5 ≤ cut b j) (ρ : ℤ) (L : ℕ) :
    let M := baseModulus S b j
    ∃ a d, L ≤ a ∧ a+2 < d ∧ d < L+2*M ∧ RowClass S b j ρ (.free a d) := by
  have hm := base_pos hs hz
  have hb : 2 < baseModulus S b j := by
    rw [modulus_eq S (by omega : 2 ≤ cut b j)] at hm ⊢
    omega
  obtain ⟨a,hl,hu,ha⟩ := next_point hm (oddPart S b j) L
  refine ⟨a,a+baseModulus S b j,hl,by omega,by omega,?_⟩
  intro l
  cases l
  · change ((a + baseModulus S b j:ℕ):ℤ) ≡ _ [ZMOD _]
    rw [Int.natCast_add]
    apply Int.ModEq.trans _ ha
    rw [Int.modEq_iff_dvd]
    convert Int.dvd_neg.mpr (dvd_refl (baseModulus S b j:ℤ)) using 1
    omega
  · exact ha

/-- Complete the low-prime tests for a single candidate after the
nondivisors of M have been screened. -/
theorem Classes.sifted_slot {value : ℕ → ℕ} {U : Finset ℤ}
    (h : Classes S b j ρ C) (hs : S.Fits b j) (hz : 5 ≤ cut b j)
    (hp : Translate.Bounds.Protected b j (baseModulus S b j) prior value U)
    (hL : RowClass S b j ρ L) (hR : RowClass S b j ρ R)
    (i : Row.Edge) {w : ℕ} (hw : (w:ℤ) ≡ C (slot i.2) [ZMOD (baseModulus S b j:ℤ)])
    (hbefore : Row.source S L i < w) (hafter : Obstruction.neighbor w i.1 < Row.target S R i)
    (hsift : ∀ q ≤ cut b (advance j), q.Prime → ¬q ∣ baseModulus S b j →
      ¬ q ∣ value q + Row.source S L i ∧ ¬ q ∣ value q + Obstruction.neighbor w i.1) :
    ∀ q ≤ cut b (advance j), q.Prime →
      ¬ q ∣ value q + Row.source S L i ∧ ¬ q ∣ value q + Obstruction.neighbor w i.1 := by
  intro q hq hpr
  by_cases hd : q ∣ baseModulus S b j
  · rw [hp.1 q hd]
    exact (h.slot_data hs hz hL hR i hw hbefore hafter).2.2 _ ((used_iff hs hz hpr).mp hd)
  · exact hsift q hq hpr hd

/-- If the last row was chosen after the common residues, it suffices
to test its four offsets on the primes outside the base modulus. No
endpoint needs to be reserved during the earlier grid selection. -/
theorem Classes.low_of_sift {P : Layout} {U : Finset ℤ} (h : Classes S (2^s) j ρ C)
    (hs : S.Fits (2^s) j) (hz : 5 ≤ cut (2^s) j)
    (hp : Translate.Bounds.Protected (2^s) j (baseModulus S (2^s) j) prior P.value U)
    (hstart : RowClass S (2^s) j ρ (.free P.start₁ P.start₂))
    (hstop : RowClass S (2^s) j ρ (.free P.stop₁ P.stop₂))
    (h₁ : 1 < P.start₁) (h₂ : P.start₁ + 2 < P.start₂)
    (h₃ : P.start₂ + 3 < P.stop₁) (h₄ : P.stop₁ + 2 < P.stop₂)
    (hsift : ∀ t ∈ pair P.stop₁ P.stop₂, ∀ q ≤ cut (2^s) (advance j), q.Prime →
      ¬q ∣ baseModulus S (2^s) j → ¬q ∣ P.value q + t) :
    P.Low (2^s) (advance j) := by
  apply h.low hs hz _ hstart hstop h₁ h₂ h₃ h₄
  refine ⟨hp.1,?_⟩
  intro q hq hpr hd
  refine ⟨(hp.2 q hq hpr hd).1,?_⟩
  intro z hz'
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hz'
  rw [← Int.natCast_add,Int.natCast_dvd_natCast]
  exact hsift t ht q hq hpr hd

end
end GN06.ColumnCRT
