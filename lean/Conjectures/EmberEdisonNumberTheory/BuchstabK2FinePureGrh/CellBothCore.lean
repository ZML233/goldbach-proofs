import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinSharedTypes.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwCellCheckCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinSharedTypes.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwF1RoundedCore

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs

def checkCellBothFull (inv128 : Nat → Int) (rt : RTable) (k fsiQ : Nat)
    (c : FiniteCellCert) (gMpIds : List Nat) : Bool :=
  if !checkCellBasic c || !checkCellTiling k c || !checkCellGuardsF1 k c ||
     fsiQ % c.stepInv != 0 || rt.fsiR % c.stepInv != 0 then false
  else
    let profs := evalCellProfs inv128 rt c fsiQ
    checkCellFull.goGroups k fsiQ c profs c.switchGroups gMpIds &&
    c.switchGroups.all (checkGroupF1Rounded k fsiQ c profs)

private def checkCellBothSliceGo (inv128 : Nat → Int) (k fsiQ fsiR kStart kEnd : Nat)
    (rtQ rtL : RTable) : List FiniteCellCert → List (List Nat) → Bool
  | [], _ => true
  | c :: rest, m :: ms =>
    let rt := if c.mode == .linear then rtL else rtQ
    decide (profileYBounds c fsiR kStart kEnd) && checkCellBothFull inv128 rt k fsiQ c m &&
      checkCellBothSliceGo inv128 k fsiQ fsiR kStart kEnd rtQ rtL rest ms
  | c :: rest, [] =>
    let rt := if c.mode == .linear then rtL else rtQ
    decide (profileYBounds c fsiR kStart kEnd) && checkCellBothFull inv128 rt k fsiQ c [] &&
      checkCellBothSliceGo inv128 k fsiQ fsiR kStart kEnd rtQ rtL rest []

def checkCellBothSlice (inv128 : Nat → Int) (k fsiQ fsiR : Nat)
    (cs : List FiniteCellCert) (mpIds : List (List Nat)) : Bool :=
  let (minY, maxR) := cs.foldl (fun (my, mr) c =>
    let yr := (c.yBin * fsiR) / c.stepInv
    let kr := ((c.bNum * c.stepInv - c.zBin * c.bDen + c.stepInv) * fsiR) / (2 * c.bDen * c.stepInv) + 8
    (min my yr, max mr kr)) (1000000000, 0)
  let kStart := max 2 (minY - 2)
  let kEnd := maxR + 4
  if ¬(8 * fsiR + 1 ≤ kStart ∧ kStart ≤ 5000 * fsiR + 1 ∧
      kStart ≤ kEnd ∧ kEnd ≤ 10000 * fsiR) then false
  else
    let hasQ := cs.any (fun c => c.mode == .quad)
    let hasL := cs.any (fun c => c.mode == .linear)
    let rtQ := if hasQ then buildRTable inv128 fsiR kStart kEnd false else buildRTable inv128 1 2 2 false
    let rtL := if hasL then buildRTable inv128 fsiR kStart kEnd true  else buildRTable inv128 1 2 2 true
    checkCellBothSliceGo inv128 k fsiQ fsiR kStart kEnd rtQ rtL cs mpIds

private theorem checkCellBothFull_split {inv128 : Nat → Int} {rt : RTable} {k fsiQ : Nat}
    {c : FiniteCellCert} {gMpIds : List Nat}
    (h : checkCellBothFull inv128 rt k fsiQ c gMpIds = true) :
    checkCellGuardsF1 k c = true ∧
    c.stepInv ∣ fsiQ ∧
    c.stepInv ∣ rt.fsiR ∧
    checkCellFull inv128 rt k fsiQ c gMpIds = true ∧
    checkCellF1RoundedFull inv128 rt k fsiQ c = true := by
  unfold checkCellBothFull at h
  dsimp only at h
  have hcond : (!checkCellBasic c || !checkCellTiling k c || !checkCellGuardsF1 k c ||
      fsiQ % c.stepInv != 0 || rt.fsiR % c.stepInv != 0) = false := by
    cases hc : (!checkCellBasic c || !checkCellTiling k c || !checkCellGuardsF1 k c ||
        fsiQ % c.stepInv != 0 || rt.fsiR % c.stepInv != 0)
    · rfl
    · simp only [hc, ↓reduceIte, Bool.false_eq_true] at h
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
  simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hcond
  obtain ⟨⟨⟨⟨hB, hT⟩, hG⟩, hqM⟩, hrM⟩ := hcond
  have hdivQ : c.stepInv ∣ fsiQ := by
    apply Nat.dvd_of_mod_eq_zero
    by_cases hm : fsiQ % c.stepInv = 0
    · exact hm
    · simp [bne, hm] at hqM
  have hdivR : c.stepInv ∣ rt.fsiR := by
    apply Nat.dvd_of_mod_eq_zero
    by_cases hm : rt.fsiR % c.stepInv = 0
    · exact hm
    · simp [bne, hm] at hrM
  have hCC : checkCellFull inv128 rt k fsiQ c gMpIds = true := by
    unfold checkCellFull
    simp only [hB, hT, hqM, hrM, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    exact h.1
  have hF1 : checkCellF1RoundedFull inv128 rt k fsiQ c = true := by
    unfold checkCellF1RoundedFull
    simp only [hG, hqM, hrM, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    exact h.2
  exact ⟨hG, hdivQ, hdivR, hCC, hF1⟩

private theorem checkCellBothSliceGo_mem {inv128 : Nat → Int} {k fsiQ fsiR kStart kEnd : Nat}
    {rtQ rtL : RTable} :
    ∀ (cs : List FiniteCellCert) (mpIds : List (List Nat)),
      checkCellBothSliceGo inv128 k fsiQ fsiR kStart kEnd rtQ rtL cs mpIds = true →
      ∀ c ∈ cs, profileYBounds c fsiR kStart kEnd ∧
        ∃ gMpIds : List Nat,
          checkCellBothFull inv128 (if c.mode == .linear then rtL else rtQ) k fsiQ c gMpIds = true
  | [], _, _, _, hc => nomatch hc
  | c :: rest, [], h, c', hc' => by
    simp only [checkCellBothSliceGo, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hc' with rfl | hm
    · exact ⟨of_decide_eq_true h.1.1, [], h.1.2⟩
    · exact checkCellBothSliceGo_mem rest [] h.2 c' hm
  | c :: rest, m :: ms, h, c', hc' => by
    simp only [checkCellBothSliceGo, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hc' with rfl | hm
    · exact ⟨of_decide_eq_true h.1.1, m, h.1.2⟩
    · exact checkCellBothSliceGo_mem rest ms h.2 c' hm

theorem checkCellBothSlice_mem_valid {inv128 : Nat → Int} {k fsiQ fsiR : Nat}
    {cs : List FiniteCellCert} {mpIds : List (List Nat)}
    (hq : 0 < fsiQ) (hr : 0 < fsiR) (hq128 : fsiQ ∣ 128) (hr128 : fsiR ∣ 128)
    (h : checkCellBothSlice inv128 k fsiQ fsiR cs mpIds = true) :
    ∀ c ∈ cs, CellCheckValid inv128 k c ∧ CellSmoothedF1RoundedValid inv128 k c := by
  unfold checkCellBothSlice at h
  dsimp only at h
  let p := cs.foldl (fun (my, mr) c =>
    let yr := (c.yBin * fsiR) / c.stepInv
    let kr := ((c.bNum * c.stepInv - c.zBin * c.bDen + c.stepInv) * fsiR) / (2 * c.bDen * c.stepInv) + 8
    (min my yr, max mr kr)) (1000000000, 0)
  have hk : 8 * fsiR + 1 ≤ max 2 (p.1 - 2) ∧ max 2 (p.1 - 2) ≤ 5000 * fsiR + 1 ∧
      max 2 (p.1 - 2) ≤ p.2 + 4 ∧ p.2 + 4 ≤ 10000 * fsiR := by
    by_cases hBounds : 8 * fsiR + 1 ≤ max 2 (p.1 - 2) ∧ max 2 (p.1 - 2) ≤ 5000 * fsiR + 1 ∧
        max 2 (p.1 - 2) ≤ p.2 + 4 ∧ p.2 + 4 ≤ 10000 * fsiR
    · exact hBounds
    · simp only [p] at hBounds
      simp only [hBounds, not_false_eq_true, ↓reduceIte, Bool.false_eq_true] at h
  have hgo : checkCellBothSliceGo inv128 k fsiQ fsiR (max 2 (p.1 - 2)) (p.2 + 4)
      (if cs.any (fun c => c.mode == .quad) = true then buildRTable inv128 fsiR (max 2 (p.1 - 2)) (p.2 + 4) false else buildRTable inv128 1 2 2 false)
      (if cs.any (fun c => c.mode == .linear) = true then buildRTable inv128 fsiR (max 2 (p.1 - 2)) (p.2 + 4) true else buildRTable inv128 1 2 2 true)
      cs mpIds = true := by
    have hh := hk
    simp only [p] at hh
    simpa only [p, hh, true_and, not_true_eq_false, ↓reduceIte] using h
  intro c hc
  obtain ⟨hY, gMpIds, hfull0⟩ := checkCellBothSliceGo_mem cs mpIds hgo c hc
  have hfull : checkCellBothFull inv128 (buildRTable inv128 fsiR (max 2 (p.1 - 2)) (p.2 + 4) (c.mode == .linear)) k fsiQ c gMpIds = true := by
    cases hmode : c.mode with
    | quad =>
      have hQ : cs.any (fun x => x.mode == .quad) = true :=
        List.any_eq_true.mpr ⟨c, hc, by simp [hmode]⟩
      have hql : (WeightMode.quad == WeightMode.linear) = false := rfl
      simpa [hmode, hQ, hql] using hfull0
    | linear =>
      have hL : cs.any (fun x => x.mode == .linear) = true :=
        List.any_eq_true.mpr ⟨c, hc, by simp [hmode]⟩
      have hll : (WeightMode.linear == WeightMode.linear) = true := rfl
      simpa [hmode, hL, hll] using hfull0
  obtain ⟨hGuards, hdivQ, hdivR0, hCC, hF1⟩ := checkCellBothFull_split hfull
  have hrf : (buildRTable inv128 fsiR (max 2 (p.1 - 2)) (p.2 + 4) (c.mode == .linear)).fsiR = fsiR := rfl
  have hdivR : c.stepInv ∣ fsiR := hrf ▸ hdivR0
  exact ⟨⟨fsiQ, fsiR, max 2 (p.1 - 2), p.2 + 4, gMpIds, hq, hr, hq128, hr128, hdivQ, hdivR, hk.1, hCC⟩,
         ⟨hGuards, fsiQ, fsiR, max 2 (p.1 - 2), p.2 + 4, hq, hr, hq128, hr128, hdivQ, hdivR, hk.1, hk.2.1, hk.2.2.1, hk.2.2.2, hY, hF1⟩⟩

theorem cellBoth_of_pair {inv128 : Nat → Int} {k : Nat} {cs : List FiniteCellCert}
    (h1 : ∀ c ∈ cs, CellCheckValid inv128 k c)
    (h2 : ∀ c ∈ cs, CellSmoothedF1RoundedValid inv128 k c) :
    ∀ c ∈ cs, CellCheckValid inv128 k c ∧ CellSmoothedF1RoundedValid inv128 k c :=
  fun c hc => ⟨h1 c hc, h2 c hc⟩

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
