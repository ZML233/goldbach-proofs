import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18GrhChecker.BuchstabSwitchingK2.FiniteSlabs.Bins18GrhCheckCore

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Grh

open BuchstabSwitchingK2.FiniteSlabs

/-- Repeat the checker step on its state. -/
def advance {α : Type} (step : α → α) : Nat → α → α
  | 0, state => state
  | n + 1, state => advance step n (step state)

theorem state_eq {a b : Sci36} (hm : a.mant = b.mant) (he : a.exp10 = b.exp10) :
    a = b := by
  cases a with
  | mk am ae =>
    cases b with
    | mk bm be =>
      change am = bm at hm
      change ae = be at he
      cases hm
      cases he
      rfl

/-- Keep the range proof independent of the numerical test for a box. -/
private def run {α : Type} (step : α → α) (test : Nat → α → Bool) : Nat → Nat → α → Bool
  | 0, _, _ => true
  | n + 1, j, state =>
    if test j state then run step test n (j + 1) (step state) else false

private theorem run_append {α : Type} (step : α → α) (test : Nat → α → Bool)
    {front back j : Nat} {state : α}
    (hFront : run step test front j state = true)
    (hBack : run step test back (j + front) (advance step front state) = true) :
    run step test (front + back) j state = true := by
  induction front generalizing j state with
  | zero =>
    simpa only [Nat.zero_add, Nat.add_zero, advance] using hBack
  | succ n ih =>
    have hidx : j + n.succ = (j + 1) + n := calc
      j + n.succ = j + (n + 1) := rfl
      _ = j + (1 + n) := congrArg (fun t => j + t) (Nat.add_comm n 1)
      _ = (j + 1) + n := (Nat.add_assoc j 1 n).symm
    have hBackNext : run step test back ((j + 1) + n) (advance step n (step state)) = true := by
      simpa only [hidx, advance] using hBack
    by_cases hok : test j state = true
    · simp only [run, Nat.succ_add, if_pos hok] at hFront ⊢
      exact ih (j := j + 1) (state := step state) hFront hBackNext
    · simp only [run, if_neg hok, Bool.false_eq_true] at hFront

private theorem advance_pair {α β : Type} (f : α → α) (g : β → β) (n : Nat) (a : α) (b : β) :
    advance (fun s : α × β => (f s.1, g s.2)) n (a, b) = (advance f n a, advance g n b) := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => exact ih (f a) (g b)

private theorem checkGrh18Range_run (stepInv jStart eHi omHi em2Hi em2Lo n j : Nat) (ev em : Sci36) :
    checkGrh18Range stepInv jStart eHi omHi em2Hi em2Lo n j ev em =
      run (fun s : Sci36 × Sci36 => (stepEv36 eHi s.1, stepEm36 em2Hi s.2))
        (fun k s => if Nat.ble jStart k then
          checkGrh18Box stepInv k omHi em2Hi em2Lo (stepEv36 eHi s.1) s.2 (stepEm36 em2Hi s.2)
            (bins18For stepInv k)
          else true) n j (ev, em) := by
  induction n generalizing j ev em with
  | zero => rfl
  | succ n ih =>
    simp only [checkGrh18Range, run, ih]

/-- Join consecutive checks using the propagated endpoint states. -/
theorem check_append {stepInv jStart eHi omHi em2Hi em2Lo front back j : Nat}
    {evPrev emu : Sci36}
    (hFront : checkGrh18Range stepInv jStart eHi omHi em2Hi em2Lo front j evPrev emu = true)
    (hBack : checkGrh18Range stepInv jStart eHi omHi em2Hi em2Lo back (j + front)
      (advance (stepEv36 eHi) front evPrev) (advance (stepEm36 em2Hi) front emu) = true) :
    checkGrh18Range stepInv jStart eHi omHi em2Hi em2Lo (front + back) j evPrev emu = true := by
  rw [checkGrh18Range_run] at hFront hBack ⊢
  refine run_append (front := front) (back := back) _ _ hFront ?_
  rw [advance_pair]
  exact hBack


/-- Before the first tested bin the checker advances the two states at each step. -/
theorem check_prefix {stepInv jStart eHi omHi em2Hi em2Lo rem j : Nat}
    {evPrev emu : Sci36} (hj : j + rem ≤ jStart) :
    checkGrh18Range stepInv jStart eHi omHi em2Hi em2Lo rem j evPrev emu = true := by
  induction rem generalizing j evPrev emu with
  | zero => rfl
  | succ n ih =>
    have hjn : j + n + 1 ≤ jStart := by
      simpa only [Nat.add_succ] using hj
    have hjlt : j < jStart :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right j n)) hjn
    have hskip : Nat.ble jStart j = false := by
      cases h : Nat.ble jStart j with
      | false => rfl
      | true =>
        exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hjlt (Nat.ble_eq.mp h)))
    have hnext : j + 1 + n ≤ jStart := by
      have heq : j + 1 + n = j + n + 1 := calc
        j + 1 + n = j + (1 + n) := Nat.add_assoc j 1 n
        _ = j + (n + 1) := congrArg (fun t => j + t) (Nat.add_comm 1 n)
        _ = j + n + 1 := (Nat.add_assoc j n 1).symm
      simpa only [heq] using hjn
    simpa only [checkGrh18Range, hskip, Bool.false_eq_true, if_false, if_true] using
      (ih (j := j + 1) (evPrev := stepEv36 eHi evPrev) (emu := stepEm36 em2Hi emu) hnext)


end BuchstabSwitchingK2.FiniteSlabs.Bins18Grh

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.Stride8


theorem ev_001_012 :
    advance (stepEv36 E8_HI36) 12 initSci36 = ⟨4481689070338064822602055460119275851, -36⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)

theorem em_001_012 :
    advance (stepEm36 EM2_8_HI36) 12 initSci36 = ⟨4723665527410147071380465509432679163, -37⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)


theorem ev_013_024 :
    advance (stepEv36 E8_HI36) 12 ⟨4481689070338064822602055460119275851, -36⟩ = ⟨2008553692318766774092852965458171818, -35⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)

theorem em_013_024 :
    advance (stepEm36 EM2_8_HI36) 12 ⟨4723665527410147071380465509432679163, -37⟩ = ⟨2231301601484298289332804707640125248, -37⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)


theorem ev_025_036 :
    advance (stepEv36 E8_HI36) 12 ⟨2008553692318766774092852965458171818, -35⟩ = ⟨9001713130052181355011545674557436265, -35⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)

theorem em_025_036 :
    advance (stepEm36 EM2_8_HI36) 12 ⟨2231301601484298289332804707640125248, -37⟩ = ⟨1053992245618643367832176892406981000, -37⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)


theorem ev_037_048 :
    advance (stepEv36 E8_HI36) 12 ⟨9001713130052181355011545674557436265, -35⟩ = ⟨4034287934927351226083871805433882910, -34⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)

theorem em_037_048 :
    advance (stepEm36 EM2_8_HI36) 12 ⟨1053992245618643367832176892406981000, -37⟩ = ⟨4978706836786394297934241565006177831, -38⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)


theorem ev_049_060 :
    advance (stepEv36 E8_HI36) 12 ⟨4034287934927351226083871805433882910, -34⟩ = ⟨1808042414456063206903801482778805515, -33⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)

theorem em_049_060 :
    advance (stepEm36 EM2_8_HI36) 12 ⟨4978706836786394297934241565006177831, -38⟩ = ⟨2351774585600910823615118510043294046, -38⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)


theorem ev_061_072 :
    advance (stepEv36 E8_HI36) 12 ⟨1808042414456063206903801482778805515, -33⟩ = ⟨8103083927575384007709996689432760299, -33⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)

theorem em_061_072 :
    advance (stepEm36 EM2_8_HI36) 12 ⟨2351774585600910823615118510043294046, -38⟩ = ⟨1110899653824230649614313428693052835, -38⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)


theorem ev_073_084 :
    advance (stepEv36 E8_HI36) 12 ⟨8103083927575384007709996689432760299, -33⟩ = ⟨3631550267424663773891202690131661971, -32⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)

theorem em_073_084 :
    advance (stepEm36 EM2_8_HI36) 12 ⟨1110899653824230649614313428693052835, -38⟩ = ⟨5247518399181384276493529341379107120, -39⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)


theorem ev_085_096 :
    advance (stepEv36 E8_HI36) 12 ⟨3631550267424663773891202690131661971, -32⟩ = ⟨1627547914190039208080052048984867920, -31⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)

theorem em_085_096 :
    advance (stepEm36 EM2_8_HI36) 12 ⟨5247518399181384276493529341379107120, -39⟩ = ⟨2478752176666358423045167430816668059, -39⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)


theorem ev_097_108 :
    advance (stepEv36 E8_HI36) 12 ⟨1627547914190039208080052048984867920, -31⟩ = ⟨7294163698477013318610825940363042655, -31⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)

theorem em_097_108 :
    advance (stepEm36 EM2_8_HI36) 12 ⟨2478752176666358423045167430816668059, -39⟩ = ⟨1170879620791174400950220091799273513, -39⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)


theorem ev_109_119 :
    advance (stepEv36 E8_HI36) 11 ⟨7294163698477013318610825940363042655, -31⟩ = ⟨2884897705701870248417791215530560230, -30⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)

theorem em_109_119 :
    advance (stepEm36 EM2_8_HI36) 11 ⟨1170879620791174400950220091799273513, -39⟩ = ⟨5887552473364431944026792533143765627, -40⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)


theorem ev_120_130 :
    advance (stepEv36 E8_HI36) 11 ⟨2884897705701870248417791215530560230, -30⟩ = ⟨1140999176382844453070917849534645462, -29⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)

theorem em_120_130 :
    advance (stepEm36 EM2_8_HI36) 11 ⟨5887552473364431944026792533143765627, -40⟩ = ⟨2960447300568553658829835512835004114, -40⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)


theorem ev_131_141 :
    advance (stepEv36 E8_HI36) 11 ⟨1140999176382844453070917849534645462, -29⟩ = ⟨4512739283383337999291198063093394932, -29⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)

theorem em_131_141 :
    advance (stepEm36 EM2_8_HI36) 11 ⟨2960447300568553658829835512835004114, -40⟩ = ⟨1488606387644698376000191297719821629, -40⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)


theorem ev_142_152 :
    advance (stepEv36 E8_HI36) 11 ⟨4512739283383337999291198063093394932, -29⟩ = ⟨1784823009631872608449100337887227195, -28⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)

theorem em_142_152 :
    advance (stepEm36 EM2_8_HI36) 11 ⟨1488606387644698376000191297719821629, -40⟩ = ⟨7485182988770059147118931935455517438, -41⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)


theorem ev_153_163 :
    advance (stepEv36 E8_HI36) 11 ⟨1784823009631872608449100337887227195, -28⟩ = ⟨7059111939928068379948560400919462453, -28⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)

theorem em_153_163 :
    advance (stepEm36 EM2_8_HI36) 11 ⟨7485182988770059147118931935455517438, -41⟩ = ⟨3763786373644492885890546059828307074, -41⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)


end BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.Stride8

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Grh
/-
GRH tail certificate from Buchstab Switching by Visio-Vanitas.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/FiniteSlabs/OrdMetaShards/Bins18GrhCheck.lean#L129
-/

private theorem grh8_153_163 :
    BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.checkGrh18Range 8 153 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.E8_HI36 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.OM8_HI36 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.EM2_8_HI36 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.EM2_8_LO36 11 153 ⟨1784823009631872608449100337887227195, -28⟩ ⟨7485182988770059147118931935455517438, -41⟩ = true := by
  decide +kernel
/-
GRH tail certificate from Buchstab Switching by Visio-Vanitas.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/FiniteSlabs/OrdMetaShards/Bins18GrhCheck.lean#L129
-/

private theorem grh8_164_174 :
    BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.checkGrh18Range 8 153 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.E8_HI36 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.OM8_HI36 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.EM2_8_HI36 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.EM2_8_LO36 11 164 ⟨7059111939928068379948560400919462453, -28⟩ ⟨3763786373644492885890546059828307074, -41⟩ = true := by
  decide +kernel

section
open Stride8

theorem check_bins18_grh_8 :
    checkGrh18Range 8 153 E8_HI36 OM8_HI36 EM2_8_HI36 EM2_8_LO36 174 1 initSci36 initSci36 = true := by
  refine check_append (j := 1) (front := 12) (back := 162)
    (check_prefix (j := 1) (jStart := 153) (rem := 12) (by decide +kernel)) ?_
  rewrite [ev_001_012, em_001_012]
  refine check_append (j := 13) (front := 12) (back := 150)
    (check_prefix (j := 13) (jStart := 153) (rem := 12) (by decide +kernel)) ?_
  rewrite [ev_013_024, em_013_024]
  refine check_append (j := 25) (front := 12) (back := 138)
    (check_prefix (j := 25) (jStart := 153) (rem := 12) (by decide +kernel)) ?_
  rewrite [ev_025_036, em_025_036]
  refine check_append (j := 37) (front := 12) (back := 126)
    (check_prefix (j := 37) (jStart := 153) (rem := 12) (by decide +kernel)) ?_
  rewrite [ev_037_048, em_037_048]
  refine check_append (j := 49) (front := 12) (back := 114)
    (check_prefix (j := 49) (jStart := 153) (rem := 12) (by decide +kernel)) ?_
  rewrite [ev_049_060, em_049_060]
  refine check_append (j := 61) (front := 12) (back := 102)
    (check_prefix (j := 61) (jStart := 153) (rem := 12) (by decide +kernel)) ?_
  rewrite [ev_061_072, em_061_072]
  refine check_append (j := 73) (front := 12) (back := 90)
    (check_prefix (j := 73) (jStart := 153) (rem := 12) (by decide +kernel)) ?_
  rewrite [ev_073_084, em_073_084]
  refine check_append (j := 85) (front := 12) (back := 78)
    (check_prefix (j := 85) (jStart := 153) (rem := 12) (by decide +kernel)) ?_
  rewrite [ev_085_096, em_085_096]
  refine check_append (j := 97) (front := 12) (back := 66)
    (check_prefix (j := 97) (jStart := 153) (rem := 12) (by decide +kernel)) ?_
  rewrite [ev_097_108, em_097_108]
  refine check_append (j := 109) (front := 11) (back := 55)
    (check_prefix (j := 109) (jStart := 153) (rem := 11) (by decide +kernel)) ?_
  rewrite [ev_109_119, em_109_119]
  refine check_append (j := 120) (front := 11) (back := 44)
    (check_prefix (j := 120) (jStart := 153) (rem := 11) (by decide +kernel)) ?_
  rewrite [ev_120_130, em_120_130]
  refine check_append (j := 131) (front := 11) (back := 33)
    (check_prefix (j := 131) (jStart := 153) (rem := 11) (by decide +kernel)) ?_
  rewrite [ev_131_141, em_131_141]
  refine check_append (j := 142) (front := 11) (back := 22)
    (check_prefix (j := 142) (jStart := 153) (rem := 11) (by decide +kernel)) ?_
  rewrite [ev_142_152, em_142_152]
  refine check_append (j := 153) (front := 11) (back := 11)
    grh8_153_163 ?_
  rewrite [ev_153_163, em_153_163]
  exact grh8_164_174
end
end BuchstabSwitchingK2.FiniteSlabs.Bins18Grh

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.Stride4


theorem ev_001_011 :
    advance (stepEv36 E4_HI36) 11 initSci36 = ⟨1564263188418817161021269804615665897, -35⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)

theorem em_001_011 :
    advance (stepEm36 EM2_4_HI36) 11 initSci36 = ⟨2528395958047464778109874998193252808, -37⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)


theorem ev_012_022 :
    advance (stepEv36 E4_HI36) 11 ⟨1564263188418817161021269804615665897, -35⟩ = ⟨2446919322642203879151889495118393540, -34⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)

theorem em_012_022 :
    advance (stepEm36 EM2_4_HI36) 11 ⟨2528395958047464778109874998193252808, -37⟩ = ⟨6392786120670757270243002555795175089, -38⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)


theorem ev_023_033 :
    advance (stepEv36 E4_HI36) 11 ⟨2446919322642203879151889495118393540, -34⟩ = ⟨3827625821439906227305197741210087379, -33⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)

theorem em_023_033 :
    advance (stepEm36 EM2_4_HI36) 11 ⟨6392786120670757270243002555795175089, -38⟩ = ⟨1616349458816587510560304740823871139, -38⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)


theorem ev_034_044 :
    advance (stepEv36 E4_HI36) 11 ⟨3827625821439906227305197741210087379, -33⟩ = ⟨5987414171519781845532648579225778349, -32⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)

theorem em_034_044 :
    advance (stepEm36 EM2_4_HI36) 11 ⟨1616349458816587510560304740823871139, -38⟩ = ⟨4086771438464066993464702684720768607, -39⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)


theorem ev_045_055 :
    advance (stepEv36 E4_HI36) 11 ⟨5987414171519781845532648579225778349, -32⟩ = ⟨9365891582325544559931857642090005880, -31⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)

theorem em_045_055 :
    advance (stepEm36 EM2_4_HI36) 11 ⟨4086771438464066993464702684720768607, -39⟩ = ⟨1033297638647637041402983828895914583, -39⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)


theorem ev_056_066 :
    advance (stepEv36 E4_HI36) 11 ⟨9365891582325544559931857642090005880, -31⟩ = ⟨1465071942895351691009765773235510479, -29⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)

theorem em_056_066 :
    advance (stepEm36 EM2_4_HI36) 11 ⟨1033297638647637041402983828895914583, -39⟩ = ⟨2612585573016675324874250850694064984, -40⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)


theorem ev_067_076 :
    advance (stepEv36 E4_HI36) 10 ⟨1465071942895351691009765773235510479, -29⟩ = ⟨1784823009631872608449100337887227137, -28⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)

theorem em_067_076 :
    advance (stepEm36 EM2_4_HI36) 10 ⟨2612585573016675324874250850694064984, -40⟩ = ⟨7485182988770059147118931935455517248, -41⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)


theorem ev_077_088 :
    advance (stepEv36 E4_HI36) 12 ⟨1784823009631872608449100337887227137, -28⟩ = ⟨3584912846131591561681159945978420917, -27⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)

theorem em_077_088 :
    advance (stepEm36 EM2_4_HI36) 12 ⟨7485182988770059147118931935455517248, -41⟩ = ⟨1670170079024565931263551736058088070, -41⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)


theorem ev_089_099 :
    advance (stepEv36 E4_HI36) 11 ⟨3584912846131591561681159945978420917, -27⟩ = ⟨5607747198893379904514783302710381973, -26⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)

theorem em_089_099 :
    advance (stepEm36 EM2_4_HI36) 11 ⟨1670170079024565931263551736058088070, -41⟩ = ⟨4222851277057527335517923455062189556, -42⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)


theorem ev_100_110 :
    advance (stepEv36 E4_HI36) 11 ⟨5607747198893379904514783302710381973, -26⟩ = ⟨8771992513187649283096933922784753682, -25⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)

theorem em_100_110 :
    advance (stepEm36 EM2_4_HI36) 11 ⟨4222851277057527335517923455062189556, -42⟩ = ⟨1067704010034782694745456530497899561, -42⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)


theorem ev_111_121 :
    advance (stepEv36 E4_HI36) 11 ⟨8771992513187649283096933922784753682, -25⟩ = ⟨1372170497746490531067620927093655314, -23⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)

theorem em_111_121 :
    advance (stepEm36 EM2_4_HI36) 11 ⟨1067704010034782694745456530497899561, -42⟩ = ⟨2699578503363014338726084839633428367, -43⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)


end BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.Stride4

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Grh
/-
GRH tail certificate from Buchstab Switching by Visio-Vanitas.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/FiniteSlabs/OrdMetaShards/Bins18GrhCheck.lean#L133
-/

private theorem grh4_077_088 :
    BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.checkGrh18Range 4 77 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.E4_HI36 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.OM4_HI36 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.EM2_4_HI36 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.EM2_4_LO36 12 77 ⟨1784823009631872608449100337887227137, -28⟩ ⟨7485182988770059147118931935455517248, -41⟩ = true := by
  decide +kernel
/-
GRH tail certificate from Buchstab Switching by Visio-Vanitas.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/FiniteSlabs/OrdMetaShards/Bins18GrhCheck.lean#L133
-/

private theorem grh4_089_099 :
    BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.checkGrh18Range 4 77 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.E4_HI36 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.OM4_HI36 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.EM2_4_HI36 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.EM2_4_LO36 11 89 ⟨3584912846131591561681159945978420917, -27⟩ ⟨1670170079024565931263551736058088070, -41⟩ = true := by
  decide +kernel
/-
GRH tail certificate from Buchstab Switching by Visio-Vanitas.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/FiniteSlabs/OrdMetaShards/Bins18GrhCheck.lean#L133
-/

private theorem grh4_100_110 :
    BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.checkGrh18Range 4 77 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.E4_HI36 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.OM4_HI36 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.EM2_4_HI36 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.EM2_4_LO36 11 100 ⟨5607747198893379904514783302710381973, -26⟩ ⟨4222851277057527335517923455062189556, -42⟩ = true := by
  decide +kernel
/-
GRH tail certificate from Buchstab Switching by Visio-Vanitas.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/FiniteSlabs/OrdMetaShards/Bins18GrhCheck.lean#L133
-/

private theorem grh4_111_121 :
    BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.checkGrh18Range 4 77 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.E4_HI36 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.OM4_HI36 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.EM2_4_HI36 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.EM2_4_LO36 11 111 ⟨8771992513187649283096933922784753682, -25⟩ ⟨1067704010034782694745456530497899561, -42⟩ = true := by
  decide +kernel
/-
GRH tail certificate from Buchstab Switching by Visio-Vanitas.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/FiniteSlabs/OrdMetaShards/Bins18GrhCheck.lean#L133
-/

private theorem grh4_122_132 :
    BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.checkGrh18Range 4 77 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.E4_HI36 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.OM4_HI36 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.EM2_4_HI36 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.EM2_4_LO36 11 122 ⟨1372170497746490531067620927093655314, -23⟩ ⟨2699578503363014338726084839633428367, -43⟩ = true := by
  decide +kernel

section
open Stride4

theorem check_bins18_grh_4 :
    checkGrh18Range 4 77 E4_HI36 OM4_HI36 EM2_4_HI36 EM2_4_LO36 132 1 initSci36 initSci36 = true := by
  refine check_append (j := 1) (front := 11) (back := 121)
    (check_prefix (j := 1) (jStart := 77) (rem := 11) (by decide +kernel)) ?_
  rewrite [ev_001_011, em_001_011]
  refine check_append (j := 12) (front := 11) (back := 110)
    (check_prefix (j := 12) (jStart := 77) (rem := 11) (by decide +kernel)) ?_
  rewrite [ev_012_022, em_012_022]
  refine check_append (j := 23) (front := 11) (back := 99)
    (check_prefix (j := 23) (jStart := 77) (rem := 11) (by decide +kernel)) ?_
  rewrite [ev_023_033, em_023_033]
  refine check_append (j := 34) (front := 11) (back := 88)
    (check_prefix (j := 34) (jStart := 77) (rem := 11) (by decide +kernel)) ?_
  rewrite [ev_034_044, em_034_044]
  refine check_append (j := 45) (front := 11) (back := 77)
    (check_prefix (j := 45) (jStart := 77) (rem := 11) (by decide +kernel)) ?_
  rewrite [ev_045_055, em_045_055]
  refine check_append (j := 56) (front := 11) (back := 66)
    (check_prefix (j := 56) (jStart := 77) (rem := 11) (by decide +kernel)) ?_
  rewrite [ev_056_066, em_056_066]
  refine check_append (j := 67) (front := 10) (back := 56)
    (check_prefix (j := 67) (jStart := 77) (rem := 10) (by decide +kernel)) ?_
  rewrite [ev_067_076, em_067_076]
  refine check_append (j := 77) (front := 12) (back := 44)
    grh4_077_088 ?_
  rewrite [ev_077_088, em_077_088]
  refine check_append (j := 89) (front := 11) (back := 33)
    grh4_089_099 ?_
  rewrite [ev_089_099, em_089_099]
  refine check_append (j := 100) (front := 11) (back := 22)
    grh4_100_110 ?_
  rewrite [ev_100_110, em_100_110]
  refine check_append (j := 111) (front := 11) (back := 11)
    grh4_111_121 ?_
  rewrite [ev_111_121, em_111_121]
  exact grh4_122_132
end
end BuchstabSwitchingK2.FiniteSlabs.Bins18Grh

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.Stride2


theorem ev_001_010 :
    advance (stepEv36 E2_HI36) 10 initSci36 = ⟨1484131591025766034211155800405522801, -34⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)

theorem em_001_010 :
    advance (stepEm36 EM2_2_HI36) 10 initSci36 = ⟨8208499862389879516952867446715980880, -38⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)


theorem ev_011_020 :
    advance (stepEv36 E2_HI36) 10 ⟨1484131591025766034211155800405522801, -34⟩ = ⟨2202646579480671651695790064528424453, -32⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)

theorem em_011_020 :
    advance (stepEm36 EM2_2_HI36) 10 ⟨8208499862389879516952867446715980880, -38⟩ = ⟨6737946999085467096636048423148424405, -39⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)


theorem ev_021_029 :
    advance (stepEv36 E2_HI36) 9 ⟨2202646579480671651695790064528424453, -32⟩ = ⟨1982759263537568767141762787325637371, -30⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)

theorem em_021_029 :
    advance (stepEm36 EM2_2_HI36) 9 ⟨6737946999085467096636048423148424405, -39⟩ = ⟨7101743888425490635846003705775444324, -40⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)


theorem ev_030_038 :
    advance (stepEv36 E2_HI36) 9 ⟨1982759263537568767141762787325637371, -30⟩ = ⟨1784823009631872608449100337887227064, -28⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)

theorem em_030_038 :
    advance (stepEm36 EM2_2_HI36) 9 ⟨7101743888425490635846003705775444324, -40⟩ = ⟨7485182988770059147118931935455516938, -41⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)


theorem ev_039_050 :
    advance (stepEv36 E2_HI36) 12 ⟨1784823009631872608449100337887227064, -28⟩ = ⟨7200489933738587252416135146612615929, -26⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)

theorem em_039_050 :
    advance (stepEm36 EM2_2_HI36) 12 ⟨7485182988770059147118931935455516938, -41⟩ = ⟨3726653172078670992924851475950426395, -42⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)


theorem ev_051_062 :
    advance (stepEv36 E2_HI36) 12 ⟨7200489933738587252416135146612615929, -26⟩ = ⟨2904884966524742523108568211167982640, -23⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)

theorem em_051_062 :
    advance (stepEm36 EM2_2_HI36) 12 ⟨3726653172078670992924851475950426395, -42⟩ = ⟨1855391362615978240717108647349252218, -43⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)


theorem ev_063_074 :
    advance (stepEv36 E2_HI36) 12 ⟨2904884966524742523108568211167982640, -23⟩ = ⟨1171914237280261130877293979119019487, -20⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)

theorem em_063_074 :
    advance (stepEm36 EM2_2_HI36) 12 ⟨1855391362615978240717108647349252218, -43⟩ = ⟨9237449661970594897883170384597758850, -45⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)


theorem ev_075_086 :
    advance (stepEv36 E2_HI36) 12 ⟨1171914237280261130877293979119019487, -20⟩ = ⟨4727839468229346561474457562744280534, -18⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)

theorem em_075_086 :
    advance (stepEm36 EM2_2_HI36) 12 ⟨9237449661970594897883170384597758850, -45⟩ = ⟨4599055378652316779070592536140742964, -46⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)


theorem ev_087_098 :
    advance (stepEv36 E2_HI36) 12 ⟨4727839468229346561474457562744280534, -18⟩ = ⟨1907346572495099690525099840953848523, -15⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)

theorem em_087_098 :
    advance (stepEm36 EM2_2_HI36) 12 ⟨4599055378652316779070592536140742964, -46⟩ = ⟨2289734845645552894085224694165523673, -47⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)


theorem ev_099_110 :
    advance (stepEv36 E2_HI36) 12 ⟨1907346572495099690525099840953848523, -15⟩ = ⟨7694785265142017138182745590129394337, -13⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)

theorem em_099_110 :
    advance (stepEm36 EM2_2_HI36) 12 ⟨2289734845645552894085224694165523673, -47⟩ = ⟨1139991853044355345317869569640344789, -48⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)


theorem ev_111_122 :
    advance (stepEv36 E2_HI36) 12 ⟨7694785265142017138182745590129394337, -13⟩ = ⟨3104297935701919908707342141107100527, -10⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)

theorem em_111_122 :
    advance (stepEm36 EM2_2_HI36) 12 ⟨1139991853044355345317869569640344789, -48⟩ = ⟨5675685232632722461872788723806652055, -50⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)


theorem ev_123_134 :
    advance (stepEv36 E2_HI36) 12 ⟨3104297935701919908707342141107100527, -10⟩ = ⟨1252363170842213780513521960744365835, -7⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)

theorem em_123_134 :
    advance (stepEm36 EM2_2_HI36) 12 ⟨5675685232632722461872788723806652055, -50⟩ = ⟨2825757287115611210202875487541770206, -51⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)


theorem ev_135_146 :
    advance (stepEv36 E2_HI36) 12 ⟨1252363170842213780513521960744365835, -7⟩ = ⟨5052393630276104194557038332185764944, -5⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)

theorem em_135_146 :
    advance (stepEm36 EM2_2_HI36) 12 ⟨2825757287115611210202875487541770206, -51⟩ = ⟨1406861712446146767248913728229635337, -52⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)


theorem ev_147_158 :
    advance (stepEv36 E2_HI36) 12 ⟨5052393630276104194557038332185764944, -5⟩ = ⟨2038281066512668766832313753717263369, -2⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)

theorem em_147_158 :
    advance (stepEm36 EM2_2_HI36) 12 ⟨1406861712446146767248913728229635337, -52⟩ = ⟨7004352026168645220611120117683623112, -54⟩ := by
  exact state_eq (by decide +kernel) (by decide +kernel)


end BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.Stride2

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Grh
/-
GRH tail certificate from Buchstab Switching by Visio-Vanitas.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/FiniteSlabs/OrdMetaShards/Bins18GrhCheck.lean#L137
-/

private theorem grh2_039_050 :
    BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.checkGrh18Range 2 39 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.E2_HI36 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.OM2_HI36 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.EM2_2_HI36 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.EM2_2_LO36 12 39 ⟨1784823009631872608449100337887227064, -28⟩ ⟨7485182988770059147118931935455516938, -41⟩ = true := by
  decide +kernel
/-
GRH tail certificate from Buchstab Switching by Visio-Vanitas.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/FiniteSlabs/OrdMetaShards/Bins18GrhCheck.lean#L137
-/

private theorem grh2_051_062 :
    BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.checkGrh18Range 2 39 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.E2_HI36 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.OM2_HI36 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.EM2_2_HI36 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.EM2_2_LO36 12 51 ⟨7200489933738587252416135146612615929, -26⟩ ⟨3726653172078670992924851475950426395, -42⟩ = true := by
  decide +kernel
/-
GRH tail certificate from Buchstab Switching by Visio-Vanitas.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/FiniteSlabs/OrdMetaShards/Bins18GrhCheck.lean#L137
-/

private theorem grh2_063_074 :
    BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.checkGrh18Range 2 39 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.E2_HI36 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.OM2_HI36 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.EM2_2_HI36 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.EM2_2_LO36 12 63 ⟨2904884966524742523108568211167982640, -23⟩ ⟨1855391362615978240717108647349252218, -43⟩ = true := by
  decide +kernel
/-
GRH tail certificate from Buchstab Switching by Visio-Vanitas.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/FiniteSlabs/OrdMetaShards/Bins18GrhCheck.lean#L137
-/

private theorem grh2_075_086 :
    BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.checkGrh18Range 2 39 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.E2_HI36 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.OM2_HI36 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.EM2_2_HI36 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.EM2_2_LO36 12 75 ⟨1171914237280261130877293979119019487, -20⟩ ⟨9237449661970594897883170384597758850, -45⟩ = true := by
  decide +kernel
/-
GRH tail certificate from Buchstab Switching by Visio-Vanitas.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/FiniteSlabs/OrdMetaShards/Bins18GrhCheck.lean#L137
-/

private theorem grh2_087_098 :
    BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.checkGrh18Range 2 39 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.E2_HI36 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.OM2_HI36 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.EM2_2_HI36 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.EM2_2_LO36 12 87 ⟨4727839468229346561474457562744280534, -18⟩ ⟨4599055378652316779070592536140742964, -46⟩ = true := by
  decide +kernel
/-
GRH tail certificate from Buchstab Switching by Visio-Vanitas.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/FiniteSlabs/OrdMetaShards/Bins18GrhCheck.lean#L137
-/

private theorem grh2_099_110 :
    BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.checkGrh18Range 2 39 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.E2_HI36 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.OM2_HI36 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.EM2_2_HI36 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.EM2_2_LO36 12 99 ⟨1907346572495099690525099840953848523, -15⟩ ⟨2289734845645552894085224694165523673, -47⟩ = true := by
  decide +kernel
/-
GRH tail certificate from Buchstab Switching by Visio-Vanitas.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/FiniteSlabs/OrdMetaShards/Bins18GrhCheck.lean#L137
-/

private theorem grh2_111_122 :
    BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.checkGrh18Range 2 39 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.E2_HI36 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.OM2_HI36 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.EM2_2_HI36 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.EM2_2_LO36 12 111 ⟨7694785265142017138182745590129394337, -13⟩ ⟨1139991853044355345317869569640344789, -48⟩ = true := by
  decide +kernel
/-
GRH tail certificate from Buchstab Switching by Visio-Vanitas.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/FiniteSlabs/OrdMetaShards/Bins18GrhCheck.lean#L137
-/

private theorem grh2_123_134 :
    BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.checkGrh18Range 2 39 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.E2_HI36 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.OM2_HI36 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.EM2_2_HI36 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.EM2_2_LO36 12 123 ⟨3104297935701919908707342141107100527, -10⟩ ⟨5675685232632722461872788723806652055, -50⟩ = true := by
  decide +kernel
/-
GRH tail certificate from Buchstab Switching by Visio-Vanitas.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/FiniteSlabs/OrdMetaShards/Bins18GrhCheck.lean#L137
-/

private theorem grh2_135_146 :
    BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.checkGrh18Range 2 39 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.E2_HI36 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.OM2_HI36 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.EM2_2_HI36 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.EM2_2_LO36 12 135 ⟨1252363170842213780513521960744365835, -7⟩ ⟨2825757287115611210202875487541770206, -51⟩ = true := by
  decide +kernel
/-
GRH tail certificate from Buchstab Switching by Visio-Vanitas.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/FiniteSlabs/OrdMetaShards/Bins18GrhCheck.lean#L137
-/

private theorem grh2_147_158 :
    BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.checkGrh18Range 2 39 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.E2_HI36 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.OM2_HI36 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.EM2_2_HI36 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.EM2_2_LO36 12 147 ⟨5052393630276104194557038332185764944, -5⟩ ⟨1406861712446146767248913728229635337, -52⟩ = true := by
  decide +kernel
/-
GRH tail certificate from Buchstab Switching by Visio-Vanitas.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/FiniteSlabs/OrdMetaShards/Bins18GrhCheck.lean#L137
-/

private theorem grh2_159_170 :
    BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.checkGrh18Range 2 39 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.E2_HI36 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.OM2_HI36 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.EM2_2_HI36 BuchstabSwitchingK2.FiniteSlabs.Bins18Grh.EM2_2_LO36 12 159 ⟨2038281066512668766832313753717263369, -2⟩ ⟨7004352026168645220611120117683623112, -54⟩ = true := by
  decide +kernel

section
open Stride2

theorem check_bins18_grh_2 :
    checkGrh18Range 2 39 E2_HI36 OM2_HI36 EM2_2_HI36 EM2_2_LO36 170 1 initSci36 initSci36 = true := by
  refine check_append (j := 1) (front := 10) (back := 160)
    (check_prefix (j := 1) (jStart := 39) (rem := 10) (by decide +kernel)) ?_
  rewrite [ev_001_010, em_001_010]
  refine check_append (j := 11) (front := 10) (back := 150)
    (check_prefix (j := 11) (jStart := 39) (rem := 10) (by decide +kernel)) ?_
  rewrite [ev_011_020, em_011_020]
  refine check_append (j := 21) (front := 9) (back := 141)
    (check_prefix (j := 21) (jStart := 39) (rem := 9) (by decide +kernel)) ?_
  rewrite [ev_021_029, em_021_029]
  refine check_append (j := 30) (front := 9) (back := 132)
    (check_prefix (j := 30) (jStart := 39) (rem := 9) (by decide +kernel)) ?_
  rewrite [ev_030_038, em_030_038]
  refine check_append (j := 39) (front := 12) (back := 120)
    grh2_039_050 ?_
  rewrite [ev_039_050, em_039_050]
  refine check_append (j := 51) (front := 12) (back := 108)
    grh2_051_062 ?_
  rewrite [ev_051_062, em_051_062]
  refine check_append (j := 63) (front := 12) (back := 96)
    grh2_063_074 ?_
  rewrite [ev_063_074, em_063_074]
  refine check_append (j := 75) (front := 12) (back := 84)
    grh2_075_086 ?_
  rewrite [ev_075_086, em_075_086]
  refine check_append (j := 87) (front := 12) (back := 72)
    grh2_087_098 ?_
  rewrite [ev_087_098, em_087_098]
  refine check_append (j := 99) (front := 12) (back := 60)
    grh2_099_110 ?_
  rewrite [ev_099_110, em_099_110]
  refine check_append (j := 111) (front := 12) (back := 48)
    grh2_111_122 ?_
  rewrite [ev_111_122, em_111_122]
  refine check_append (j := 123) (front := 12) (back := 36)
    grh2_123_134 ?_
  rewrite [ev_123_134, em_123_134]
  refine check_append (j := 135) (front := 12) (back := 24)
    grh2_135_146 ?_
  rewrite [ev_135_146, em_135_146]
  refine check_append (j := 147) (front := 12) (back := 12)
    grh2_147_158 ?_
  rewrite [ev_147_158, em_147_158]
  exact grh2_159_170
end
end BuchstabSwitchingK2.FiniteSlabs.Bins18Grh

