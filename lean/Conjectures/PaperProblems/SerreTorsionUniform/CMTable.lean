import Mathlib
import Conjectures.PaperProblems.SerreTorsionUniform.CMCert
import Conjectures.PaperProblems.SerreTorsionUniform.CMPeriod
import Conjectures.PaperProblems.SerreTorsionUniform.CMClass

/-
SPDX-License-Identifier: Apache-2.0
This proof uses the Serre uniformity library adapted from lsernau/abc-lean
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Copyright 2026 Anthropic, PBC. Proof by Alpöge et al. with Claude,
rewritten by Luke Sernau with Claude. Additional arguments for the rational
complex multiplication case and the task statement are supplied here.
Licensed under the Apache License, Version 2.0. See the root file
for the full license, notices and Mathlib credits.
-/

noncomputable section
namespace CMJ

def Listed (d : ℕ) : Prop := ∃ (r : ℕ) (j : ℤ), Box.Valid d r j ∧ (j : ℚ) ∈ values

theorem check3 : Listed 3 :=
  ⟨173205080756887729352744634150587236694280525,0,by decide +kernel,by decide +kernel⟩

theorem check4 : Listed 4 :=
  ⟨200000000000000000000000000000000000000000000,1728,by decide +kernel,by decide +kernel⟩

theorem check7 : Listed 7 :=
  ⟨264575131106459059050161575363926042571025918,-3375,by decide +kernel,by decide +kernel⟩

theorem check8 : Listed 8 :=
  ⟨282842712474619009760337744841939615713934375,8000,by decide +kernel,by decide +kernel⟩

theorem check11 : Listed 11 :=
  ⟨331662479035539984911493273667068668392708854,-32768,by decide +kernel,by decide +kernel⟩

theorem check12 : Listed 12 :=
  ⟨346410161513775458705489268301174473388561050,54000,by decide +kernel,by decide +kernel⟩

theorem check16 : Listed 16 :=
  ⟨400000000000000000000000000000000000000000000,287496,by decide +kernel,by decide +kernel⟩

theorem check19 : Listed 19 :=
  ⟨435889894354067355223698198385961565913700392,-884736,by decide +kernel,by decide +kernel⟩

theorem check27 : Listed 27 :=
  ⟨519615242270663188058233902451761710082841576,-12288000,by decide +kernel,by decide +kernel⟩

theorem check28 : Listed 28 :=
  ⟨529150262212918118100323150727852085142051836,16581375,by decide +kernel,by decide +kernel⟩

theorem check43 : Listed 43 :=
  ⟨655743852430200065234410999763600162792696631,-884736000,by decide +kernel,by decide +kernel⟩

theorem check67 : Listed 67 :=
  ⟨818535277187244996995370372473392945888048681,-147197952000,by decide +kernel,by decide +kernel⟩

theorem check163 : Listed 163 :=
  ⟨1276714533480370466171095200978089234738236378,-262537412640768000,by decide +kernel,by decide +kernel⟩

theorem listed {d : ℕ} (hd : d ∈ discriminants) : Listed d := by
  simp only [discriminants,Finset.mem_insert,Finset.mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact check3
  · exact check4
  · exact check7
  · exact check8
  · exact check11
  · exact check12
  · exact check16
  · exact check19
  · exact check27
  · exact check28
  · exact check43
  · exact check67
  · exact check163

end CMJ
