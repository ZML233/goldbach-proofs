import Conjectures.Erdos.P931.Equal01

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Erdős 931 task from Xiru An with Claude and OpenAI Codex,
with the proof and finite identity data of Peilin Liu.
https://github.com/dawncx0825/erdos-931-palomar/tree/291365a98bee2671e0d6733ca752fce9498cce63
https://github.com/peilinliu66-dev/number-theory-notes/tree/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/Erdos-931
OpenAI math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1. Mathlib contributors.
Related Vojta work by Alpöge et al., Anthropic, PBC and Luke Sernau with Claude.
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Changes include proofs, certificate computations, coefficients and rearranged dependencies.
Apache License, Version 2.0. The entry file contains the full license and notices.
-/

/- EqBFinDim -/
section
noncomputable section

namespace JSP773.EqB

open Polynomial Finset

def okCols (k q p : ℕ) : List Col :=
  (((List.range 4).flatMap fun r =>
      (List.range k).flatMap fun a => (List.range k).map fun b => (r, a, b))).filter
    fun x => decide (0 < dslack k q p x)

def classCols (k q p u v : ℕ) : List Col :=
  (okCols k q p).filter fun x => decide (cpar k x = (u, v))

def slacksOf (k q p u v : ℕ) : List ℤ := ((classCols k q p u v).map (dslack k q p)).dedup

def pickRep (k q p u v : ℕ) (s : ℤ) : Col :=
  ((classCols k q p u v).find? fun x => decide (dslack k q p x = s)).getD (0, 0, 0)

def repsOfClass (k q p u v : ℕ) : List Col := (slacksOf k q p u v).map (pickRep k q p u v)

def finDimOK (k q : ℕ) : Bool :=
  [(0, 0), (0, 1), (1, 0), (1, 1)].any fun uv =>
    decide (nrep k uv.1 * nrep k uv.2 < (slacksOf k q (q + 1) uv.1 uv.2).length)

def finCases : List (ℕ × ℕ) :=
  (List.range' 7 10).flatMap fun k => (List.range' k (k - 3)).map fun q => (k, q)

def finDimCases : List (ℕ × ℕ) := finCases.filter fun kq => decide (kq ∉ exc)

def finDimCheck : Bool := finDimCases.all fun kq => finDimOK kq.1 kq.2

def finDimCasesK (k : ℕ) : List (ℕ × ℕ) := finDimCases.filter fun kq => decide (kq.1 = k)

set_option maxRecDepth 10000 in

theorem finDimCases_split :
    finDimCases = finDimCasesK 7 ++ finDimCasesK 8 ++ finDimCasesK 9 ++ finDimCasesK 10 ++
      finDimCasesK 11 ++ finDimCasesK 12 ++ finDimCasesK 13 ++ finDimCasesK 14 ++
      finDimCasesK 15 ++ finDimCasesK 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma finDimOK_blk7 : (finDimCasesK 7).all (fun kq => finDimOK kq.1 kq.2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma finDimOK_blk8 : (finDimCasesK 8).all (fun kq => finDimOK kq.1 kq.2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma finDimOK_blk9 : (finDimCasesK 9).all (fun kq => finDimOK kq.1 kq.2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma finDimOK_blk10 : (finDimCasesK 10).all (fun kq => finDimOK kq.1 kq.2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma finDimOK_blk11 : (finDimCasesK 11).all (fun kq => finDimOK kq.1 kq.2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma finDimOK_blk12 : (finDimCasesK 12).all (fun kq => finDimOK kq.1 kq.2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma finDimOK_blk13 : (finDimCasesK 13).all (fun kq => finDimOK kq.1 kq.2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma finDimOK_blk14 : (finDimCasesK 14).all (fun kq => finDimOK kq.1 kq.2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma finDimOK_blk15 : (finDimCasesK 15).all (fun kq => finDimOK kq.1 kq.2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma finDimOK_blk16 : (finDimCasesK 16).all (fun kq => finDimOK kq.1 kq.2) = true := by
  decide +kernel

theorem finDimCheck_true : finDimCheck = true := by
  rw [finDimCheck, finDimCases_split]
  simp only [List.all_append, finDimOK_blk7, finDimOK_blk8, finDimOK_blk9, finDimOK_blk10,
    finDimOK_blk11, finDimOK_blk12, finDimOK_blk13, finDimOK_blk14, finDimOK_blk15,
    finDimOK_blk16, Bool.and_self]

private lemma mem_okCols {k q p : ℕ} {x : Col} (hx : x ∈ okCols k q p) :
    x.1 ≤ 3 ∧ x.2.1 < k ∧ x.2.2 < k ∧ 0 < dslack k q p x := by
  rw [okCols, List.mem_filter] at hx
  obtain ⟨hmem, hpos⟩ := hx
  simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hmem
  obtain ⟨r, hr, a, ha, b, hb, hx⟩ := hmem
  subst hx
  exact ⟨by omega, ha, hb, by simpa using hpos⟩

private lemma mem_classCols {k q p u v : ℕ} {x : Col} (hx : x ∈ classCols k q p u v) :
    x ∈ okCols k q p ∧ cpar k x = (u, v) := by
  rw [classCols, List.mem_filter] at hx
  exact ⟨hx.1, by simpa using hx.2⟩

private lemma pickRep_spec {k q p u v : ℕ} {s : ℤ} (hs : s ∈ slacksOf k q p u v) :
    pickRep k q p u v s ∈ classCols k q p u v ∧ dslack k q p (pickRep k q p u v s) = s := by
  simp only [slacksOf, List.mem_dedup, List.mem_map] at hs
  obtain ⟨y, hy, hys⟩ := hs
  rcases hfind : (classCols k q p u v).find? (fun x => decide (dslack k q p x = s)) with _ | z
  · rw [List.find?_eq_none] at hfind
    exact absurd hys (by simpa using hfind y hy)
  · have h1 := List.mem_of_find?_eq_some hfind
    have h2 := List.find?_some hfind
    have hpk : pickRep k q p u v s = z := by rw [pickRep, hfind]; rfl
    rw [hpk]
    exact ⟨h1, by simpa using h2⟩

theorem colFam_finite {k q p : ℕ} (hk1 : 7 ≤ k) (hk2 : k ≤ 16) (hq1 : k ≤ q) (hq2 : q ≤ 2 * k - 4)
    (hp : p = q + 1) (hne : (k, q) ∉ exc) : Nonempty (ColFam k q p) := by
  subst hp

  have hmemF : (k, q) ∈ finCases := by
    simp only [finCases, List.mem_flatMap, List.mem_map, List.mem_range'_1]
    exact ⟨k, ⟨by omega, by omega⟩, q, ⟨by omega, by omega⟩, rfl⟩
  have hmem : (k, q) ∈ finDimCases := by
    simp only [finDimCases, List.mem_filter]
    exact ⟨hmemF, by simpa using hne⟩
  have hOK : finDimOK k q = true := by
    have := finDimCheck_true
    rw [finDimCheck, List.all_eq_true] at this
    exact this _ hmem

  rw [finDimOK, List.any_eq_true] at hOK
  obtain ⟨uv, huv, hlt⟩ := hOK
  obtain ⟨u, v⟩ := uv
  rw [decide_eq_true_eq] at hlt
  have hu2 : u < 2 ∧ v < 2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at huv
    omega

  set S : List ℤ := slacksOf k q (q + 1) u v with hS
  set R : List Col := repsOfClass k q (q + 1) u v with hR
  have key : ∀ x ∈ R.toFinset, ∃ s ∈ S, x = pickRep k q (q + 1) u v s := by
    intro x hx
    rw [List.mem_toFinset, hR, repsOfClass, List.mem_map] at hx
    obtain ⟨s, hs, hxs⟩ := hx
    exact ⟨s, hs, hxs.symm⟩
  have key' : ∀ x ∈ R.toFinset, x ∈ classCols k q (q + 1) u v := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := key x hx
    exact (pickRep_spec hs).1
  have hok : ∀ x ∈ R.toFinset, x ∈ okCols k q (q + 1) := fun x hx =>
    (mem_classCols (key' x hx)).1
  have hnd : R.Nodup := by
    rw [hR, repsOfClass]
    refine List.Nodup.map_on ?_ (by rw [slacksOf]; exact List.nodup_dedup _)
    intro s₁ h₁ s₂ h₂ h
    rw [← (pickRep_spec h₁).2, ← (pickRep_spec h₂).2, h]
  refine ⟨{ Cols := R.toFinset, u := u, v := v, hu := hu2.1, hv := hu2.2
            hr := fun x hx => (mem_okCols (hok x hx)).1
            ha := fun x hx => (mem_okCols (hok x hx)).2.1
            hb := fun x hx => (mem_okCols (hok x hx)).2.2.1
            hpos := fun x hx => (mem_okCols (hok x hx)).2.2.2
            hparX := ?_, hparY := ?_, hinj := ?_, hcard := ?_ }⟩
  · intro x hx
    have h := (mem_classCols (key' x hx)).2
    rw [cpar, Prod.mk.injEq] at h
    rw [h.1, Nat.mod_eq_of_lt hu2.1]
  · intro x hx
    have h := (mem_classCols (key' x hx)).2
    rw [cpar, Prod.mk.injEq] at h
    rw [h.2, Nat.mod_eq_of_lt hu2.2]
  · intro x hx y hy hxy
    obtain ⟨s₁, h₁, rfl⟩ := key x hx
    obtain ⟨s₂, h₂, rfl⟩ := key y hy
    rw [(pickRep_spec h₁).2, (pickRep_spec h₂).2] at hxy
    rw [hxy]
  · rw [List.toFinset_card_of_nodup hnd, hR, repsOfClass, List.length_map, ← hS]
    exact hlt

end JSP773.EqB
end
end

/- JSP773.Cert.EqBFinRel5 -/
section
noncomputable section

namespace JSP773.EqB

open Polynomial Finset

structure RelData where

  k : ℕ

  q : ℕ

  x₀ : Col

  cs : List (Col × ℤ)
deriving Repr

set_option maxRecDepth 32768 in
def RelData.coef (R : RelData) (x : Col) : ℤ :=
  ((R.cs.find? fun e => decide (e.1 = x)).map Prod.snd).getD 0

set_option maxRecDepth 32768 in
def relOK (R : RelData) : Bool :=
  decide ((R.cs.map Prod.fst).Nodup) &&
  R.cs.all (fun e => decide (e.1.1 ≤ 3) && decide (e.1.2.1 < R.k) && decide (e.1.2.2 < R.k) &&
    decide (cpar R.k e.1 = (0, 0)) && decide (0 < dslack R.k R.q (R.q + 1) e.1)) &&
  (List.range (nrep R.k 0)).all (fun i => (List.range (nrep R.k 0)).all (fun j =>
    decide ((R.cs.map fun e => e.2 * colCZ R.k e.1 i j).sum = 0))) &&
  decide (R.x₀ ∈ R.cs.map Prod.fst) && decide (R.coef R.x₀ ≠ 0) &&
  R.cs.all (fun e => decide (e.1 = R.x₀) || decide (e.2 = 0) ||
    decide (dslack R.k R.q (R.q + 1) R.x₀ < dslack R.k R.q (R.q + 1) e.1))

set_option maxRecDepth 32768 in
def excData : List RelData :=
 [
  { k := 7, q := 7, x₀ := (1, 2, 2),
    cs :=
     [((0, 0, 0), 18306174336),
      ((0, 0, 2), 2584346688),
      ((0, 0, 4), 97971776),
      ((0, 2, 0), -1624241010),
      ((0, 2, 2), -116019015),
      ((0, 4, 0), 32928000),
      ((1, 0, 0), -2061876480),
      ((1, 0, 2), -560044800),
      ((1, 2, 0), -115233034),
      ((1, 4, 0), 41662495),
      ((2, 0, 0), -19108870656),
      ((2, 0, 2), 577158750),
      ((2, 2, 0), -787103744),
      ((3, 0, 0), 2864572800),
      ((3, 0, 2), -74882850),
      ((1, 2, 2), -56543256)] },
  { k := 7, q := 8, x₀ := (1, 4, 0),
    cs :=
     [((0, 0, 0), 3177098880),
      ((0, 0, 2), 629925120),
      ((0, 0, 4), 17561600),
      ((0, 2, 0), -521634450),
      ((0, 2, 2), -28992075),
      ((0, 4, 0), 12553800),
      ((1, 0, 0), -5172231552),
      ((1, 0, 2), -1260144288),
      ((1, 2, 0), 581467190),
      ((2, 0, 0), -3882968448),
      ((2, 0, 2), -48655890),
      ((2, 2, 0), 647997088),
      ((3, 0, 0), 5878101120),
      ((3, 0, 2), -167428050),
      ((3, 2, 0), 138473280),
      ((1, 4, 0), -1123325)] },
  { k := 7, q := 9, x₀ := (1, 4, 0),
    cs :=
     [((0, 0, 0), 3177098880),
      ((0, 0, 2), 629925120),
      ((0, 0, 4), 17561600),
      ((0, 2, 0), -521634450),
      ((0, 2, 2), -28992075),
      ((0, 4, 0), 12553800),
      ((1, 0, 0), -5172231552),
      ((1, 0, 2), -1260144288),
      ((1, 2, 0), 581467190),
      ((2, 0, 0), -3882968448),
      ((2, 0, 2), -48655890),
      ((2, 2, 0), 647997088),
      ((3, 0, 0), 5878101120),
      ((3, 0, 2), -167428050),
      ((3, 2, 0), 138473280),
      ((1, 4, 0), -1123325)] },
  { k := 8, q := 8, x₀ := (1, 3, 2),
    cs :=
     [((0, 0, 1), 1690788316833),
      ((0, 0, 3), 374564181618),
      ((0, 0, 5), 14405675130),
      ((0, 2, 1), -215770139123),
      ((0, 2, 3), -16980481518),
      ((0, 4, 1), 4661832560),
      ((1, 1, 0), -32014742263),
      ((1, 1, 2), -22296005215),
      ((1, 3, 0), -108189180050),
      ((1, 5, 0), 6281808918),
      ((2, 0, 1), -2296210619045),
      ((2, 0, 3), 51563742720),
      ((2, 2, 1), -67733497975),
      ((3, 1, 0), 637437044475),
      ((3, 1, 2), -12139101975),
      ((1, 3, 2), -8368835090)] },
  { k := 9, q := 9, x₀ := (0, 0, 6),
    cs :=
     [((0, 0, 0), -32976118038559528960),
      ((0, 0, 2), -2591247612311186400),
      ((0, 0, 4), -126533593564503840),
      ((0, 2, 0), 3818312174196769536),
      ((0, 2, 2), 245273024213108892),
      ((0, 2, 4), 3389604391203030),
      ((0, 4, 0), -130066592053043520),
      ((0, 4, 2), -3560846111988165),
      ((0, 6, 0), 1235572896317760),
      ((1, 0, 0), -15768906788913100800),
      ((1, 0, 2), 615391319504476800),
      ((1, 0, 4), -285609806531862120),
      ((1, 2, 0), 1228518954436902336),
      ((1, 2, 2), 295974482304028320),
      ((1, 4, 0), -59621478767650800),
      ((2, 0, 0), 34677268414644111360),
      ((2, 0, 2), -898655547182492736),
      ((2, 0, 4), 10836647284973328),
      ((2, 2, 0), -2079583532083886400),
      ((2, 2, 2), -33585700335887700),
      ((2, 4, 0), 83333017450837440),
      ((3, 0, 0), 14067756412828518400),
      ((3, 0, 2), -220918527296603136),
      ((3, 2, 0), 128182770736020000),
      ((0, 0, 6), -1064331175532625)] }]

set_option maxRecDepth 32768 in
def excCheck : Bool :=
  decide (excData.map (fun R => (R.k, R.q)) = exc) &&
  excData.all relOK

set_option maxRecDepth 20000 in

set_option maxRecDepth 32768 in
theorem excCheck_true : excCheck = true := by
  decide +kernel

end JSP773.EqB
end
end

/- EqBFinRel -/
section
noncomputable section

namespace JSP773.EqB

open Polynomial Finset

private lemma find?_key {cs : List (Col × ℤ)} (hnd : (cs.map Prod.fst).Nodup)
    {e : Col × ℤ} (he : e ∈ cs) : cs.find? (fun f => decide (f.1 = e.1)) = some e := by
  induction cs with
  | nil => cases he
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp he with h | h
    · subst h
      exact List.find?_cons_of_pos (by simp)
    · have hne : ¬ (a.1 = e.1) := by
        intro hh
        exact hnd.1 (hh ▸ List.mem_map.mpr ⟨e, h, rfl⟩)
      rw [List.find?_cons_of_neg (by simpa using hne)]
      exact ih hnd.2 h

private lemma coef_of_mem {R : RelData} (hnd : (R.cs.map Prod.fst).Nodup)
    {e : Col × ℤ} (he : e ∈ R.cs) : R.coef e.1 = e.2 := by
  rw [RelData.coef, find?_key hnd he]
  rfl

theorem colRelRep_exceptional {k q p : ℕ} (hp : p = q + 1)
    (hmem : (k, q) ∈ exc) : Nonempty (ColRelRep k q p) := by
  subst hp

  have hchk := excCheck_true
  rw [excCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  obtain ⟨hcov, hall⟩ := hchk
  have hmem' : (k, q) ∈ excData.map (fun R => (R.k, R.q)) := by rw [hcov]; exact hmem
  obtain ⟨R, hRmem, hRkq⟩ := List.mem_map.mp hmem'
  have hk : R.k = k := congrArg Prod.fst hRkq
  have hq : R.q = q := congrArg Prod.snd hRkq
  rw [← hk, ← hq]

  have hrel := hall R hRmem
  rw [relOK] at hrel
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, ne_eq] at hrel
  obtain ⟨⟨⟨⟨⟨hnd, hcols⟩, hvan⟩, hx₀mem⟩, hc₀⟩, hgt⟩ := hrel

  have hkey : ∀ x ∈ (R.cs.map Prod.fst).toFinset, ∃ e ∈ R.cs, e.1 = x := by
    intro x hx
    simpa using List.mem_toFinset.mp hx

  have hsum : ∀ i j : ℕ,
      (∑ x ∈ (R.cs.map Prod.fst).toFinset, R.coef x * colCZ R.k x i j)
        = (R.cs.map fun e => e.2 * colCZ R.k e.1 i j).sum := by
    intro i j
    rw [List.sum_toFinset _ hnd, List.map_map]
    refine congrArg List.sum (List.map_congr_left ?_)
    intro e he
    simp only [Function.comp_apply]
    rw [coef_of_mem hnd he]
  refine ⟨{ Cols := (R.cs.map Prod.fst).toFinset, c := fun x => ((R.coef x : ℤ) : ℚ)
            u := 0, v := 0, hu := by norm_num, hv := by norm_num
            x₀ := R.x₀, hx₀ := List.mem_toFinset.mpr hx₀mem
            hc₀ := Int.cast_ne_zero.mpr hc₀
            hr := ?_, ha := ?_, hb := ?_, hparX := ?_, hparY := ?_
            hvanish := ?_, hpos := ?_, huniq := ?_ }⟩
  · intro x hx
    obtain ⟨e, he, rfl⟩ := hkey x hx
    exact (hcols e he).1.1.1.1
  · intro x hx
    obtain ⟨e, he, rfl⟩ := hkey x hx
    exact (hcols e he).1.1.1.2
  · intro x hx
    obtain ⟨e, he, rfl⟩ := hkey x hx
    exact (hcols e he).1.1.2
  · intro x hx
    obtain ⟨e, he, rfl⟩ := hkey x hx
    have h := (hcols e he).1.2
    rw [cpar, Prod.mk.injEq] at h
    simpa using h.1
  · intro x hx
    obtain ⟨e, he, rfl⟩ := hkey x hx
    have h := (hcols e he).1.2
    rw [cpar, Prod.mk.injEq] at h
    simpa using h.2
  · intro i hi j hj
    have h1 : (R.cs.map fun e => e.2 * colCZ R.k e.1 i j).sum = 0 := hvan i hi j hj
    have h2 : (∑ x ∈ (R.cs.map Prod.fst).toFinset, R.coef x * colCZ R.k x i j) = 0 := by
      rw [hsum i j, h1]
    calc ∑ x ∈ (R.cs.map Prod.fst).toFinset, ((R.coef x : ℤ) : ℚ) * colCQ R.k x i j
        = ((∑ x ∈ (R.cs.map Prod.fst).toFinset, R.coef x * colCZ R.k x i j : ℤ) : ℚ) := by
          rw [Int.cast_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [colCQ_eq_colCZ]
          push_cast
          ring
      _ = 0 := by rw [h2]; exact Int.cast_zero
  · intro x hx _
    obtain ⟨e, he, rfl⟩ := hkey x hx
    exact (hcols e he).2
  · intro x hx hne hc
    obtain ⟨e, he, rfl⟩ := hkey x hx
    have hc' : e.2 ≠ 0 := by
      intro h
      exact hc (by rw [coef_of_mem hnd he, h]; exact Int.cast_zero)
    rcases hgt e he with (h | h) | h
    · exact absurd h hne
    · exact absurd h hc'
    · exact h

end JSP773.EqB
end
end

/- EqBCols -/
section
noncomputable section

namespace JSP773.EqB

open Polynomial Finset

theorem colRel_exists {k q p h : ℕ} (hk : 7 ≤ k) (hh : 1 ≤ h) (hpq : p = q + h)
    (hq : (k - 1) * h < q) (hcop : Nat.Coprime p q) : Nonempty (ColRel k q p) := by
  have hk1 : 1 ≤ k := by omega
  have hrep : Nonempty (ColRelRep k q p) := by
    rcases Nat.lt_or_ge p (2 * k - 2) with hp | hp
    ·
      have hh1 : h = 1 := by
        by_contra hne
        have h2 : 2 ≤ h := by omega
        have : (k - 1) * 2 ≤ (k - 1) * h := Nat.mul_le_mul le_rfl h2
        omega
      subst hh1
      have hq1 : k ≤ q := by omega
      have hq2 : q ≤ 2 * k - 4 := by omega
      have hp1 : p = q + 1 := hpq
      rcases Nat.lt_or_ge k 17 with hk17 | hk17
      · by_cases hmem : (k, q) ∈ exc
        · exact colRelRep_exceptional hp1 hmem
        · obtain ⟨A⟩ := colFam_finite hk (by omega) hq1 hq2 hp1 hmem
          exact colRelRep_of_colFam A
      · rcases Nat.eq_or_lt_of_le hq1 with hqk | hqk
        · obtain ⟨A⟩ := colFam_big_k_eq (q := q) (p := p) hk17 hqk.symm (by omega)
          exact colRelRep_of_colFam A
        · obtain ⟨A⟩ := colFam_big_k_q hk17 hp1 hqk hq2 hcop
          exact colRelRep_of_colFam A
    · obtain ⟨A⟩ := colFam_large_p hk hh hpq hq hcop hp
      exact colRelRep_of_colFam A
  obtain ⟨R⟩ := hrep
  exact colRel_of_colRelRep hk1 R

end JSP773.EqB
end
end

/- EqBArith -/
section
noncomputable section

namespace JSP773.EqB

theorem exists_reduction {k m n : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hmn : m < n)
    (hub : (k - 1) * n < k * m) :
    ∃ s q p h : ℕ, 1 ≤ s ∧ 1 ≤ q ∧ m = s * q ∧ n = s * p ∧ p = q + h ∧ 1 ≤ h ∧
      Nat.Coprime p q ∧ (k - 1) * h < q := by

  have hgcd : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left n hm
  obtain ⟨s, q, p, hs0, hcop, hmq, hnp⟩ := Nat.exists_coprime' hgcd

  have hq1 : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · exact absurd hmq (by simp [h]; omega)
    · exact h

  have hqp : q < p := by
    refine Nat.lt_of_mul_lt_mul_right (a := s) ?_
    rw [← hmq, ← hnp]; exact hmn

  have hdiv : (k - 1) * p < k * q := by
    refine Nat.lt_of_mul_lt_mul_right (a := s) ?_
    calc (k - 1) * p * s = (k - 1) * n := by rw [hnp]; ring
      _ < k * m := hub
      _ = k * q * s := by rw [hmq]; ring
  refine ⟨s, q, p, p - q, hs0, hq1, by rw [hmq]; ring, by rw [hnp]; ring, by omega, by omega,
    hcop.symm, ?_⟩

  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨h, rfl⟩ : ∃ h, p = q + h := ⟨p - q, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.add_sub_cancel_left] at hdiv ⊢
  have hexp : k' * q + k' * h < k' * q + q := by
    calc k' * q + k' * h = k' * (q + h) := by ring
      _ < (k' + 1) * q := hdiv
      _ = k' * q + q := by ring
  exact Nat.lt_of_add_lt_add_left hexp

end JSP773.EqB
end
end

/- EqBAM4 -/
section
noncomputable section

namespace JSP773.EqB

open Polynomial

section Generic

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

private def fib (F : 𝕜[X]) (m i : ℕ) : 𝕜[X] := F + C (i : 𝕜) * X ^ m

private def ram (F : 𝕜[X]) (m : ℕ) : 𝕜[X] := X * derivative F - C (m : 𝕜) * F

private def fpts (F : 𝕜[X]) (m i : ℕ) : Finset 𝕜 := (fib F m i).roots.toFinset

private def fmarks (F : 𝕜[X]) (m k : ℕ) : Finset 𝕜 := (Finset.Icc 1 k).biUnion (fpts F m)

private lemma eval_fib (F : 𝕜[X]) (m i : ℕ) (t : 𝕜) :
    (fib F m i).eval t = F.eval t + (i : 𝕜) * t ^ m := by
  simp [fib]

private lemma eval_fib_zero {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (i : ℕ) :
    (fib F m i).eval 0 = F.eval 0 := by
  rw [eval_fib, zero_pow (by omega), mul_zero, add_zero]

private lemma fib_ne_zero {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (h0 : F.eval 0 ≠ 0) (i : ℕ) :
    fib F m i ≠ 0 := by
  intro h
  exact h0 (by rw [← eval_fib_zero hm i, h, eval_zero])

private lemma natDegree_fib {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (i : ℕ) :
    (fib F m i).natDegree = 2 * m := by
  have hlt : (C (i : 𝕜) * X ^ m).natDegree < F.natDegree := by
    refine lt_of_le_of_lt ((natDegree_C_mul_le _ _).trans_eq (natDegree_X_pow _)) ?_
    omega
  rw [fib, natDegree_add_eq_left_of_natDegree_lt hlt, hF]

private lemma ram_fib (F : 𝕜[X]) {m : ℕ} (hm : 1 ≤ m) (i : ℕ) :
    X * derivative (fib F m i) - C (m : 𝕜) * fib F m i = ram F m := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [fib, ram, derivative_add, derivative_C_mul, derivative_X_pow, Nat.add_sub_cancel]
  ring

private lemma ram_ne_zero {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (h0 : F.eval 0 ≠ 0) :
    ram F m ≠ 0 := by
  have hmne : (m : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  intro h
  have hev : (ram F m).eval 0 = -((m : 𝕜) * F.eval 0) := by
    simp only [ram, eval_sub, eval_mul, eval_X, eval_C, zero_mul, zero_sub]
  rw [h, eval_zero] at hev
  exact mul_ne_zero hmne h0 (neg_eq_zero.1 hev.symm)

private lemma natDegree_ram_le {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) :
    (ram F m).natDegree ≤ 2 * m := by
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · have h1 : (X * derivative F).natDegree ≤ 1 + (derivative F).natDegree := by
      simpa using (natDegree_mul_le (p := (X : 𝕜[X])) (q := derivative F))
    have h2 := natDegree_derivative_le F
    omega
  · exact (natDegree_C_mul_le _ _).trans_eq hF

private lemma mult_le {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (h0 : F.eval 0 ≠ 0) (i : ℕ) {t : 𝕜}
    (ht : (fib F m i).IsRoot t) :
    (fib F m i).rootMultiplicity t ≤ 1 + (ram F m).rootMultiplicity t := by
  set A := fib F m i with hA
  set μ := A.rootMultiplicity t with hμ
  have hAne : A ≠ 0 := fib_ne_zero hm h0 i
  have hμpos : 0 < μ := (rootMultiplicity_pos hAne).2 ht

  have hdvdA : (X - C t) ^ (μ - 1) ∣ A :=
    dvd_trans (pow_dvd_pow _ (by omega)) (pow_rootMultiplicity_dvd A t)

  have hder : (derivative A).rootMultiplicity t = μ - 1 := derivative_rootMultiplicity_of_root ht
  have hdvdA' : (X - C t) ^ (μ - 1) ∣ derivative A := by
    rw [← hder]; exact pow_rootMultiplicity_dvd _ _
  have hdvd : (X - C t) ^ (μ - 1) ∣ ram F m := by
    rw [← ram_fib F hm i]
    exact dvd_sub (Dvd.dvd.mul_left hdvdA' _) (Dvd.dvd.mul_left hdvdA _)
  have := (le_rootMultiplicity_iff (ram_ne_zero hm h0)).2 hdvd
  omega

private lemma fibre_count {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m)
    (h0 : F.eval 0 ≠ 0) (i : ℕ) :
    2 * m ≤ (fpts F m i).card + ∑ t ∈ fpts F m i, (ram F m).rootMultiplicity t := by
  have hAne : fib F m i ≠ 0 := fib_ne_zero hm h0 i
  have hcard : Multiset.card (fib F m i).roots = 2 * m := by
    rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_fib hm hF]
  calc 2 * m = ∑ t ∈ fpts F m i, (fib F m i).roots.count t := by
        rw [← hcard, fpts, Multiset.toFinset_sum_count_eq]
    _ ≤ ∑ t ∈ fpts F m i, (1 + (ram F m).rootMultiplicity t) := by
        refine Finset.sum_le_sum fun t ht => ?_
        rw [count_roots]
        refine mult_le hm h0 i ?_
        exact (mem_roots hAne).1 (Multiset.mem_toFinset.1 ht)
    _ = (fpts F m i).card + ∑ t ∈ fpts F m i, (ram F m).rootMultiplicity t := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]

private lemma zero_notMem_fpts {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (h0 : F.eval 0 ≠ 0) (i : ℕ) :
    (0 : 𝕜) ∉ fpts F m i := by
  intro h
  have := (mem_roots (fib_ne_zero hm h0 i)).1 (Multiset.mem_toFinset.1 h)
  rw [IsRoot, eval_fib_zero hm] at this
  exact h0 this

private lemma fpts_disjoint {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (h0 : F.eval 0 ≠ 0) (S : Finset ℕ) :
    (S : Set ℕ).PairwiseDisjoint (fpts F m) := by
  intro i _ j _ hij
  refine Finset.disjoint_left.mpr fun t h1 h2 => ?_
  have e1 := (mem_roots (fib_ne_zero hm h0 i)).1 (Multiset.mem_toFinset.1 h1)
  have e2 := (mem_roots (fib_ne_zero hm h0 j)).1 (Multiset.mem_toFinset.1 h2)
  rw [IsRoot, eval_fib] at e1 e2
  have hsub : ((i : 𝕜) - (j : 𝕜)) * t ^ m = 0 := by
    have h : (i : 𝕜) * t ^ m = (j : 𝕜) * t ^ m := add_left_cancel (e1.trans e2.symm)
    rw [sub_mul, h, sub_self]
  have hne : ((i : 𝕜) - (j : 𝕜)) ≠ 0 := sub_ne_zero.2 (fun h => hij (Nat.cast_injective h))
  have ht0 : t = 0 := by
    have h := (mul_eq_zero.1 hsub).resolve_left hne
    exact (pow_eq_zero_iff (n := m) (by omega)).1 h
  subst ht0
  exact zero_notMem_fpts hm h0 i h1

private theorem marks_ge {F : 𝕜[X]} {k m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m)
    (h0 : F.eval 0 ≠ 0) :
    2 * m * k ≤ (fmarks F m k).card + 2 * m := by
  have hdisj := fpts_disjoint (F := F) (m := m) hm h0 (Finset.Icc 1 k)
  have h1 : 2 * m * k ≤ (fmarks F m k).card +
      ∑ t ∈ fmarks F m k, (ram F m).rootMultiplicity t := by
    rw [fmarks, Finset.card_biUnion hdisj, Finset.sum_biUnion hdisj, ← Finset.sum_add_distrib]
    calc 2 * m * k = ∑ _i ∈ Finset.Icc 1 k, 2 * m := by
          rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
          simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i _ => fibre_count hm hF h0 i
  have h2 : ∑ t ∈ fmarks F m k, (ram F m).rootMultiplicity t ≤ 2 * m := by
    calc ∑ t ∈ fmarks F m k, (ram F m).rootMultiplicity t
        = ∑ t ∈ fmarks F m k, (ram F m).roots.count t :=
          Finset.sum_congr rfl fun t _ => (count_roots _).symm
      _ ≤ Multiset.card (ram F m).roots := Fibre.sum_count_le _ _
      _ ≤ (ram F m).natDegree := card_roots' _
      _ ≤ 2 * m := natDegree_ram_le hm hF
  omega

private lemma marks_le {G : 𝕜[X]} {ℓ n : ℕ} (hn : 1 ≤ n) (hG : G.natDegree = 2 * n)
    (_h0 : G.eval 0 ≠ 0) :
    (fmarks G n ℓ).card ≤ 2 * n * ℓ := by
  calc (fmarks G n ℓ).card ≤ ∑ j ∈ Finset.Icc 1 ℓ, (fpts G n j).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ Finset.Icc 1 ℓ, 2 * n := by
        refine Finset.sum_le_sum fun j _ => ?_
        calc (fpts G n j).card ≤ Multiset.card (fib G n j).roots := Multiset.toFinset_card_le _
          _ ≤ (fib G n j).natDegree := card_roots' _
          _ = 2 * n := natDegree_fib hn hG j
    _ = 2 * n * ℓ := by
        rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
        simp [mul_comm]

private theorem lower_bound_generic {F G : 𝕜[X]} {k ℓ m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 →
      ((∏ i ∈ Finset.Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 →
        (∏ j ∈ Finset.Icc 1 ℓ, (G.eval τ + (j : 𝕜) * τ ^ n)) = 0)) :
    (k - 1) * m ≤ ℓ * n := by

  have hsub : fmarks F m k ⊆ fmarks G n ℓ := by
    intro t ht
    obtain ⟨i, hi, hti⟩ := Finset.mem_biUnion.1 ht
    have hroot := (mem_roots (fib_ne_zero hm hF0 i)).1 (Multiset.mem_toFinset.1 hti)
    rw [IsRoot, eval_fib] at hroot
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact zero_notMem_fpts hm hF0 i hti
    have hprod : (∏ i ∈ Finset.Icc 1 k, (F.eval t + (i : 𝕜) * t ^ m)) = 0 :=
      Finset.prod_eq_zero hi hroot
    obtain ⟨j, hj, hgj⟩ := Finset.prod_eq_zero_iff.1 (hmatch t ht0 hprod)
    refine Finset.mem_biUnion.2 ⟨j, hj, ?_⟩
    rw [fpts, Multiset.mem_toFinset, mem_roots (fib_ne_zero hn hG0 j), IsRoot, eval_fib]
    exact hgj
  have hchain : 2 * m * k ≤ 2 * n * ℓ + 2 * m :=
    le_trans (marks_ge hm hF hF0)
      (Nat.add_le_add_right ((Finset.card_le_card hsub).trans (marks_le hn hG hG0)) _)

  rcases k with _ | k'
  · simp
  · have hk : 2 * m * (k' + 1) = 2 * m * k' + 2 * m := by ring
    rw [hk] at hchain
    have h2 : 2 * (m * k') ≤ 2 * (n * ℓ) := by
      have : 2 * m * k' ≤ 2 * n * ℓ := by omega
      calc 2 * (m * k') = 2 * m * k' := by ring
        _ ≤ 2 * n * ℓ := this
        _ = 2 * (n * ℓ) := by ring
    have h3 : m * k' ≤ n * ℓ := Nat.le_of_mul_le_mul_left h2 (by omega)
    simpa [Nat.add_sub_cancel, mul_comm] using h3

end Generic

open scoped Classical

open OAI.NumberTheory.Vojta.Unbounded.Four

theorem twoPole_lower_degree_bound {k ℓ : ℕ} (D : TwoPoleData k ℓ) :
    (k - 1) * D.m ≤ ℓ * D.n :=
  lower_bound_generic D.m_pos (D.m_pos.trans D.m_le) D.degF D.degG D.F0 D.G0
    (fun τ hτ => (D.matching τ hτ).mp)

end JSP773.EqB
end
end

/- EqBAM1Cfg -/
section
noncomputable section

namespace JSP773.EqBA1

open Polynomial Finset

variable {ι : Type*}

structure Cfg (ι : Type*) (k m n : ℕ) where

  E : Finset ι

  idx : ι → ℕ

  jdx : ι → ℕ

  qq : ι → ℕ

  r : ι → ℚ
  hk : 3 ≤ k
  hm : 1 ≤ m

  hdeg : (k - 1) * n = k * m
  hq : ∀ t ∈ E, 1 ≤ qq t
  hidx : ∀ t ∈ E, idx t < k
  hjdx : ∀ t ∈ E, jdx t < k

  hlevel : ∀ a < k, (E.filter fun t => idx t = a).card = m

  hglt : ∀ w : ℕ → ℚ, (∀ b < k, 0 < w b) →
      ∑ t ∈ E, w (jdx t) * (qq t : ℚ) < n * ∑ b ∈ range k, w b

  hsq : ∀ a < k, ∑ t ∈ E.filter (fun t => idx t = a), r t ^ 2 ≤ (m : ℚ)

  hconv : ∀ a < k, ((k : ℚ) - 1) * ∑ t ∈ E.filter (fun t => idx t = a), r t ^ 2
      ≤ ((k : ℚ) - 1 - a) * ∑ t ∈ E.filter (fun t => idx t = 0), r t ^ 2
        + a * ∑ t ∈ E.filter (fun t => idx t = k - 1), r t ^ 2

  haff : ∀ a < k, ∑ t ∈ E.filter (fun t => idx t = a), r t
      = ∑ t ∈ E.filter (fun t => idx t = 0), r t
        + a * (∑ t ∈ E.filter (fun t => idx t = 1), r t
          - ∑ t ∈ E.filter (fun t => idx t = 0), r t)

  hone : (E.filter fun t => r t = 1).card ≤ m

  honeg : (E.filter fun t => r t = -1).card ≤ m

  hr : ∀ t ∈ E, r t * ((Strict.dP k (idx t) : ℚ) * (qq t : ℚ)) = (Strict.dP k (jdx t) : ℚ)

namespace Cfg

lemma dP_sq_choose {k x : ℕ} (hx : x < k) :
    (Strict.dP k x : ℚ) ^ 2 * (((k - 1).choose x : ℕ) : ℚ) ^ 2
      = (((k - 1).factorial : ℕ) : ℚ) ^ 2 := by
  have hxle : x ≤ k - 1 := by omega
  have habs := Strict.abs_dP hx
  have hsq : (Strict.dP k x : ℚ) ^ 2 = ((x.factorial : ℚ) * ((k - 1 - x).factorial : ℚ)) ^ 2 := by
    rw [← sq_abs, habs]
  have hch : ((k - 1).choose x) * x.factorial * (k - 1 - x).factorial = (k - 1).factorial :=
    Nat.choose_mul_factorial_mul_factorial hxle
  have hchQ : (((k - 1).choose x : ℕ) : ℚ) * (x.factorial : ℚ) * ((k - 1 - x).factorial : ℚ)
      = (((k - 1).factorial : ℕ) : ℚ) := by exact_mod_cast congrArg (fun z : ℕ => (z : ℚ)) hch
  rw [hsq, ← mul_pow, ← hchQ]
  ring

variable {k m n : ℕ}

lemma rW (C : Cfg ι k m n) {t : ι} (ht : t ∈ C.E) :
    C.r t ^ 2 * ((C.qq t : ℚ) * (((k - 1).choose (C.jdx t) : ℕ) : ℚ)) ^ 2
      = ((((k - 1).choose (C.idx t) : ℕ) : ℚ)) ^ 2 := by
  have hi := C.hidx t ht
  have hj := C.hjdx t ht
  have key : (C.r t * ((Strict.dP k (C.idx t) : ℚ) * (C.qq t : ℚ))) ^ 2
      = (Strict.dP k (C.jdx t) : ℚ) ^ 2 := by rw [C.hr t ht]
  have key' : C.r t ^ 2 * (Strict.dP k (C.idx t) : ℚ) ^ 2 * (C.qq t : ℚ) ^ 2
      = (Strict.dP k (C.jdx t) : ℚ) ^ 2 := by rw [← key]; ring
  have e1 := dP_sq_choose (k := k) (x := C.idx t) hi
  have e2 := dP_sq_choose (k := k) (x := C.jdx t) hj
  have hdi : (Strict.dP k (C.idx t) : ℚ) ^ 2 ≠ 0 := pow_ne_zero _ (Strict.dP_ne_zero hi)
  apply mul_left_cancel₀ hdi
  linear_combination ((((k - 1).choose (C.jdx t) : ℕ) : ℚ)) ^ 2 * key' + e2 - e1

end Cfg

end JSP773.EqBA1
end
end

/- EqBAM1Core -/
section
noncomputable section

namespace JSP773.EqBA1

open Polynomial Finset JSP773.Fibre JSP773.Strict

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

set_option maxRecDepth 32768 in
theorem cfg_of {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {k : ℕ} (hk : 3 ≤ k)
    (hsym : ((JSP773.Strict.marks f k \ JSP773.Strict.marks g k) ∪ (JSP773.Strict.marks g k \ JSP773.Strict.marks f k)).card ≤ 1)
    (hcon : k * f.natDegree ≤ (k - 1) * g.natDegree) :
    Nonempty (Cfg 𝕜 k f.natDegree g.natDegree) := by
  classical
  obtain ⟨t₀, hE⟩ := extremal_of_le hf hg (by omega) hsym hcon
  obtain ⟨c, hc, hid⟩ := gridF_identity hf hg hE
  set m := f.natDegree with hm
  set n := g.natDegree with hn

  let J : 𝕜 → ℕ := fun t =>
    if h : ∃ j, j < k ∧ g.eval t = (j : 𝕜) then Classical.choose h else 0
  let I : 𝕜 → ℕ := fun t =>
    if h : ∃ i, i < k ∧ f.eval t = (i : 𝕜) then Classical.choose h else 0
  have hJ : ∀ t j, j < k → g.eval t = (j : 𝕜) → J t = j := by
    intro t j hj ht
    have h : ∃ j, j < k ∧ g.eval t = (j : 𝕜) := ⟨j, hj, ht⟩
    simp only [J, dif_pos h]
    exact Nat.cast_injective ((Classical.choose_spec h).2.symm.trans ht)
  have hI : ∀ t i, i < k → f.eval t = (i : 𝕜) → I t = i := by
    intro t i hi ht
    have h : ∃ i, i < k ∧ f.eval t = (i : 𝕜) := ⟨i, hi, ht⟩
    simp only [I, dif_pos h]
    exact Nat.cast_injective ((Classical.choose_spec h).2.symm.trans ht)
  set ord : 𝕜 → ℕ := fun t => rootMultiplicity t (derivative g) with hord
  set r : 𝕜 → ℚ := fun t => dP k (J t) / (dP k (I t) * ((ord t : ℚ) + 1)) with hrdef
  set H : 𝕜[X] := C c * (X - C t₀) * derivative f with hH
  have hHdeg : H.natDegree = m := by
    rw [hH, natDegree_mul (mul_ne_zero (C_ne_zero.mpr hc) (X_sub_C_ne_zero _))
      (derivative_ne_zero' hf), natDegree_C_mul hc, natDegree_X_sub_C, natDegree_derivative]
    omega
  have hfib : ∀ i < k, ∀ t, f.eval t = (i : 𝕜) → ∃ j < k, g.eval t = (j : 𝕜) := by
    intro i hi t ht
    have h1 : t ∈ JSP773.Strict.marks f k := (mem_marks hf).mpr ⟨i, hi, ht⟩
    have h2 : t ∈ JSP773.Strict.marks g k := by rw [hE.marks_eq]; exact mem_insert_of_mem h1
    exact (mem_marks hg).mp h2
  have hsimple : ∀ i < k, ∀ t, f.eval t = (i : 𝕜) → rootMultiplicity t (derivative f) = 0 :=
    fun i hi t ht => hE.simple t ((mem_marks hf).mpr ⟨i, hi, ht⟩)

  have hval : ∀ i < k, ∀ t, f.eval t = (i : 𝕜) → H.eval t = ((r t : ℚ) : 𝕜) := by
    intro i hi t ht
    obtain ⟨j, hj, hgt⟩ := hfib i hi t ht
    obtain ⟨u, hu, hnd⟩ :=
      exists_eq_pow_rootMultiplicity_mul_and_not_dvd (g - C (j : 𝕜)) (sub_C_ne_zero hg _) t
    rw [mult_sub_C hg, if_pos hgt] at hu
    have hut : u.eval t ≠ 0 := fun h => hnd (dvd_iff_isRoot.mpr h)
    have hlv := local_value hid hi hj ht hu hut
    have hdk : (dP k i : 𝕜) ≠ 0 := by rw [← dP_cast]; exact_mod_cast dP_ne_zero hi
    have hq : ((rootMultiplicity t (derivative g) : 𝕜) + 1) ≠ 0 := by
      have := (Nat.cast_ne_zero (R := 𝕜)).mpr (Nat.succ_ne_zero (rootMultiplicity t (derivative g)))
      push_cast at this; exact this
    simp only [hrdef, hord, hJ t j hj hgt, hI t i hi ht]
    push_cast
    rw [dP_cast, dP_cast, hlv, eq_div_iff (mul_ne_zero hdk hq)]
    simp only [hH, eval_mul, eval_C, eval_sub, eval_X]
    ring
  have hrne : ∀ i < k, ∀ t, f.eval t = (i : 𝕜) → r t ≠ 0 := by
    intro i hi t ht
    obtain ⟨j, hj, hgt⟩ := hfib i hi t ht
    simp only [hrdef, hJ t j hj hgt, hI t i hi ht]
    exact div_ne_zero (dP_ne_zero hj) (mul_ne_zero (dP_ne_zero hi) (by positivity))

  have habs : ∀ i < k, ∀ t, f.eval t = (i : 𝕜) →
      |r t| = |(dP k (J t) : ℚ)| / (|(dP k i : ℚ)| * ((ord t : ℚ) + 1)) := by
    intro i hi t ht
    simp only [hrdef, hI t i hi ht]
    rw [abs_div, abs_mul, abs_of_pos (show (0 : ℚ) < (ord t : ℚ) + 1 by positivity)]
  have hend : ∀ i, (i = 0 ∨ i = k - 1) → ∀ t, f.eval t = (i : 𝕜) → r t ^ 2 ≤ 1 := by
    intro i hi0 t ht
    have hi : i < k := by omega
    obtain ⟨j, hj, hgt⟩ := hfib i hi t ht
    have hD : (i.factorial * (k - 1 - i).factorial : ℚ) = ((k - 1).factorial : ℚ) := by
      rcases hi0 with rfl | rfl <;> simp
    have hA : (j.factorial * (k - 1 - j).factorial : ℚ) ≤ ((k - 1).factorial : ℚ) := by
      exact_mod_cast fact_mul_le (show j ≤ k - 1 by omega)
    have h1 : |r t| ≤ 1 := by
      rw [habs i hi t ht, hJ t j hj hgt, abs_dP hj, abs_dP hi, hD, div_le_one (by positivity)]
      have h2 : (1 : ℚ) ≤ (ord t : ℚ) + 1 := by
        have := (ord t).cast_nonneg (α := ℚ); linarith
      have h3 : (0 : ℚ) < ((k - 1).factorial : ℚ) := by positivity
      nlinarith [hA, h2, h3]
    nlinarith [abs_nonneg (r t), sq_abs (r t)]

  have hroots : ∀ i < k, ∀ t ∈ (f - C (i : 𝕜)).roots, f.eval t = (i : 𝕜) :=
    fun i _ t ht => eval_of_mem_roots hf ht
  have hcard : ∀ x : 𝕜, Multiset.card (f - C x).roots = m := fun x => (fiber_factor hf x).2
  have hs2end : ∀ i, (i = 0 ∨ i = k - 1) →
      ((f - C (i : 𝕜)).roots.map fun t => r t ^ 2).sum ≤ m := by
    intro i hi0
    have := Multiset.sum_le_card_nsmul ((f - C (i : 𝕜)).roots.map fun t => r t ^ 2) (1 : ℚ)
      (by
        intro x hx
        obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hx
        exact hend i hi0 t (hroots i (by omega) t ht))
    rwa [Multiset.card_map, hcard, nsmul_eq_mul, mul_one] at this
  have hN : 1 ≤ k - 1 := by omega
  have hrN : ∀ i ≤ k - 1, ∀ t ∈ (f - C (i : 𝕜)).roots, H.eval t = r t :=
    fun i hi t ht => hval i (by omega) t (hroots i (by omega) t ht)
  have hconvRoots : ∀ i ≤ k - 1,
      ((k - 1 : ℕ) : ℚ) * ((f - C (i : 𝕜)).roots.map fun t => r t ^ 2).sum ≤
        (((k - 1 : ℕ) : ℚ) - i) * ((f - C ((0 : ℕ) : 𝕜)).roots.map fun t => r t ^ 2).sum +
          i * ((f - C ((k - 1 : ℕ) : 𝕜)).roots.map fun t => r t ^ 2).sum :=
    fun i hi => trace_convex hf hHdeg hN r hrN hi
  have hs2 : ∀ i < k, ((f - C (i : 𝕜)).roots.map fun t => r t ^ 2).sum ≤ m := by
    intro i hi
    have hc' := hconvRoots i (by omega)
    have e0 := hs2end 0 (Or.inl rfl)
    have eN := hs2end (k - 1) (Or.inr rfl)
    have hiN : (i : ℚ) ≤ ((k - 1 : ℕ) : ℚ) := by exact_mod_cast (show i ≤ k - 1 by omega)
    have hNpos : (0 : ℚ) < ((k - 1 : ℕ) : ℚ) := by exact_mod_cast (show 0 < k - 1 by omega)
    have h1 : (((k - 1 : ℕ) : ℚ) - i) * ((f - C ((0 : ℕ) : 𝕜)).roots.map fun t => r t ^ 2).sum ≤
        (((k - 1 : ℕ) : ℚ) - i) * m := mul_le_mul_of_nonneg_left e0 (by linarith)
    have h2 : (i : ℚ) * ((f - C ((k - 1 : ℕ) : 𝕜)).roots.map fun t => r t ^ 2).sum ≤
        (i : ℚ) * m := mul_le_mul_of_nonneg_left eN (by positivity)
    have h3 : ((k - 1 : ℕ) : ℚ) * ((f - C (i : 𝕜)).roots.map fun t => r t ^ 2).sum ≤
        ((k - 1 : ℕ) : ℚ) * m := by nlinarith
    exact le_of_mul_le_mul_left h3 hNpos

  have hfilt : ∀ a, a < k → (JSP773.Strict.marks f k).filter (fun t => I t = a) = pts f ((a : ℕ) : 𝕜) := by
    intro a ha
    ext t
    simp only [mem_filter]
    constructor
    · rintro ⟨htm, hIt⟩
      obtain ⟨i, hi, hfi⟩ := (mem_marks hf).mp htm
      rw [hI t i hi hfi] at hIt
      subst hIt
      exact (mem_pts hf).mpr hfi
    · intro ht
      have hfi := (mem_pts hf).mp ht
      exact ⟨(mem_marks hf).mpr ⟨a, ha, hfi⟩, hI t a ha hfi⟩
  have hsum_filter : ∀ (a : ℕ), a < k → ∀ φ : 𝕜 → ℚ,
      ∑ t ∈ (JSP773.Strict.marks f k).filter (fun t => I t = a), φ t
        = ((f - C ((a : ℕ) : 𝕜)).roots.map φ).sum := by
    intro a ha φ
    rw [hfilt a ha]
    exact sum_pts_roots hf (fun t ht => hsimple a ha t ht) φ
  refine ⟨{
    E := JSP773.Strict.marks f k
    idx := I
    jdx := J
    qq := fun t => ord t + 1
    r := r
    hk := hk
    hm := hf
    hdeg := hE.deg_eq
    hq := fun t _ => Nat.le_add_left 1 (ord t)
    hidx := ?_
    hjdx := ?_
    hlevel := ?_
    hglt := ?_
    hsq := ?_
    hconv := ?_
    haff := ?_
    hone := ?_
    honeg := ?_
    hr := ?_ }⟩
  ·
    intro t ht
    obtain ⟨i, hi, hfi⟩ := (mem_marks hf).mp ht
    rw [hI t i hi hfi]; exact hi
  ·
    intro t ht
    have h2 : t ∈ JSP773.Strict.marks g k := by rw [hE.marks_eq]; exact mem_insert_of_mem ht
    obtain ⟨j, hj, hgj⟩ := (mem_marks hg).mp h2
    rw [hJ t j hj hgj]; exact hj
  ·
    intro a ha
    rw [hfilt a ha]
    have hlc := level_count hf ((a : ℕ) : 𝕜)
    have hz : ∑ t ∈ pts f ((a : ℕ) : 𝕜), (derivative f).rootMultiplicity t = 0 :=
      Finset.sum_eq_zero fun t ht => hsimple a ha t ((mem_pts hf).mp ht)
    omega
  ·
    intro w hw
    have hWg : ∑ t ∈ JSP773.Strict.marks g k, (w (J t) * ((ord t + 1 : ℕ) : ℚ))
        = n * ∑ b ∈ range k, w b := by
      rw [sum_marks hg, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hb' := mem_range.mp hb
      have hcong : ∀ t ∈ pts g ((b : ℕ) : 𝕜),
          w (J t) * ((ord t + 1 : ℕ) : ℚ) = w b * ((ord t + 1 : ℕ) : ℚ) := by
        intro t ht
        simp only [hJ t b hb' ((mem_pts hg).mp ht)]
      rw [Finset.sum_congr rfl hcong, ← Finset.mul_sum, mul_comm]
      congr 1
      have hlc := level_count hg ((b : ℕ) : 𝕜)
      have hnat : ∑ t ∈ pts g ((b : ℕ) : 𝕜), (ord t + 1) = n := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        simp only [hord]
        omega
      rw [← hnat]
      push_cast
      ring
    have hsplit : ∑ t ∈ JSP773.Strict.marks g k, (w (J t) * ((ord t + 1 : ℕ) : ℚ))
        = w (J t₀) * ((ord t₀ + 1 : ℕ) : ℚ)
          + ∑ t ∈ JSP773.Strict.marks f k, (w (J t) * ((ord t + 1 : ℕ) : ℚ)) := by
      rw [hE.marks_eq, Finset.sum_insert hE.not_mem]
    have hpos : 0 < w (J t₀) * ((ord t₀ + 1 : ℕ) : ℚ) := by
      have ht : t₀ ∈ JSP773.Strict.marks g k := by rw [hE.marks_eq]; exact mem_insert_self _ _
      obtain ⟨j, hj, hgt⟩ := (mem_marks hg).mp ht
      rw [hJ t₀ j hj hgt]
      refine mul_pos (hw j hj) ?_
      exact_mod_cast Nat.succ_pos (ord t₀)
    linarith [hWg, hsplit, hpos]
  ·
    intro a ha
    rw [hsum_filter a ha]
    exact hs2 a ha
  ·
    intro a ha
    have hc' := hconvRoots a (by omega)
    rw [hsum_filter a ha, hsum_filter 0 (by omega), hsum_filter (k - 1) (by omega)]
    have hcast : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast] at hc'
    convert hc' using 3
  ·
    obtain ⟨c₀, hc₀⟩ := fsum_affine hf hHdeg
    have hcastval : ∀ a : ℕ, a < k →
        (((∑ t ∈ (JSP773.Strict.marks f k).filter (fun t => I t = a), r t : ℚ)) : 𝕜) = fsum f H ((a : ℕ) : 𝕜) := by
      intro a ha
      rw [hsum_filter a ha, cast_msum, fsum]
      refine congrArg Multiset.sum (Multiset.map_congr rfl fun t ht => ?_)
      exact (hval a ha t (hroots a ha t ht)).symm
    intro a ha
    have e0 := hcastval 0 (by omega)
    have e1 := hcastval 1 (by omega)
    have ea := hcastval a ha
    rw [hc₀] at e0 e1 ea
    have key : (((∑ t ∈ (JSP773.Strict.marks f k).filter (fun t => I t = a), r t)
        - (∑ t ∈ (JSP773.Strict.marks f k).filter (fun t => I t = 0), r t)
        - a * ((∑ t ∈ (JSP773.Strict.marks f k).filter (fun t => I t = 1), r t)
          - (∑ t ∈ (JSP773.Strict.marks f k).filter (fun t => I t = 0), r t)) : ℚ) : 𝕜) = ((0 : ℚ) : 𝕜) := by
      simp only [Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast, Rat.cast_zero]
      rw [ea, e0, e1]
      push_cast
      ring
    have := Rat.cast_injective (α := 𝕜) key
    linarith [this]
  ·
    have hcount : ∀ v : ℚ, ((JSP773.Strict.marks f k).filter fun t => r t = v).card ≤ m := by
      intro v
      have hne : H - C ((v : ℚ) : 𝕜) ≠ 0 := by
        intro h
        have h2 : H = C ((v : ℚ) : 𝕜) := by rwa [sub_eq_zero] at h
        rw [h2, natDegree_C] at hHdeg
        omega
      have hsub : ((JSP773.Strict.marks f k).filter fun t => r t = v)
          ⊆ (H - C ((v : ℚ) : 𝕜)).roots.toFinset := by
        intro t ht
        rcases mem_filter.mp ht with ⟨htm, hrv⟩
        obtain ⟨i, hi, hfi⟩ := (mem_marks hf).mp htm
        have hHt := hval i hi t hfi
        rw [hrv] at hHt
        rw [Multiset.mem_toFinset, mem_roots hne, IsRoot, eval_sub, eval_C, hHt, sub_self]
      calc ((JSP773.Strict.marks f k).filter fun t => r t = v).card
            ≤ (H - C ((v : ℚ) : 𝕜)).roots.toFinset.card := card_le_card hsub
        _ ≤ Multiset.card (H - C ((v : ℚ) : 𝕜)).roots := Multiset.toFinset_card_le _
        _ ≤ (H - C ((v : ℚ) : 𝕜)).natDegree := card_roots' _
        _ = m := by rw [natDegree_sub_C, hHdeg]
    exact hcount 1
  ·
    have hcount : ∀ v : ℚ, ((JSP773.Strict.marks f k).filter fun t => r t = v).card ≤ m := by
      intro v
      have hne : H - C ((v : ℚ) : 𝕜) ≠ 0 := by
        intro h
        have h2 : H = C ((v : ℚ) : 𝕜) := by rwa [sub_eq_zero] at h
        rw [h2, natDegree_C] at hHdeg
        omega
      have hsub : ((JSP773.Strict.marks f k).filter fun t => r t = v)
          ⊆ (H - C ((v : ℚ) : 𝕜)).roots.toFinset := by
        intro t ht
        rcases mem_filter.mp ht with ⟨htm, hrv⟩
        obtain ⟨i, hi, hfi⟩ := (mem_marks hf).mp htm
        have hHt := hval i hi t hfi
        rw [hrv] at hHt
        rw [Multiset.mem_toFinset, mem_roots hne, IsRoot, eval_sub, eval_C, hHt, sub_self]
      calc ((JSP773.Strict.marks f k).filter fun t => r t = v).card
            ≤ (H - C ((v : ℚ) : 𝕜)).roots.toFinset.card := card_le_card hsub
        _ ≤ Multiset.card (H - C ((v : ℚ) : 𝕜)).roots := Multiset.toFinset_card_le _
        _ ≤ (H - C ((v : ℚ) : 𝕜)).natDegree := card_roots' _
        _ = m := by rw [natDegree_sub_C, hHdeg]
    exact hcount (-1)
  ·
    intro t ht
    obtain ⟨i, hi, hfi⟩ := (mem_marks hf).mp ht
    have hdk : (dP k (I t) : ℚ) ≠ 0 := by
      rw [hI t i hi hfi]; exact dP_ne_zero hi
    have hq : ((ord t : ℚ) + 1) ≠ 0 := by positivity
    simp only [hrdef]
    push_cast
    field_simp

end JSP773.EqBA1
end
end
