import Mathlib
import Conjectures.PaperProblems.SerreTorsionUniform.S59SerreUniformity
import Conjectures.PaperProblems.SerreTorsionUniform.CMValues

/-
SPDX-License-Identifier: Apache-2.0
Serre uniformity for rational curves with an explicit exceptional set
Adapted from lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
The Serre uniformity argument is due to Alpöge et al. with Claude and
was rewritten by Luke Sernau with Claude. The files S00 through S59
adapt that proof with a revised dependency layout, namespace adjustments,
expanded expressions and explicit proof steps. M117 supplies the shared
portion from the approved Merel port. The additional proof here connects
the rational CM list to the hypothesis of the uniformity theorem.
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Theorems/SerreUniformity.lean
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/NOTICE
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/ATTRIBUTION.md
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/LICENSE

abc, Riemann, Vojta and related theorems, in Lean4
Copyright 2026 Anthropic, PBC

This product is licensed under the Apache License, Version 2.0 (see LICENSE).

This product is a rewriting of the public Lean4 proof in the release of Alpöge et al. (https://math.mit.edu/~drew/alpoge-anon-claude/).
The definitions in src/Definitions and the statements of the stronger forms in src/Theorems are adapted, with
changes, from the statement files of that release, and lakefile.toml is adapted from it. The other Lean4 files were
written with that release's proofs as a guide.
The material from the release is included under Apache 2.0.

This product depends on, but does not include, Lean4 (https://github.com/leanprover/lean4) and Mathlib
(https://github.com/leanprover-community/mathlib4), both under the Apache License, Version 2.0, and Mathlib's
dependencies. The build tool fetches Mathlib and its dependencies from their public repositories at the revisions
pinned in lake-manifest.json: batteries, aesop, Qq, ProofWidgets4, importGraph, LeanSearchClient and plausible
under the Apache License, Version 2.0, and Cli (leanprover/lean4-cli) under the MIT License (Copyright (c) 2021
mhuisi).

Some declarations, or parts of their proofs, adapt definitions, statements and proofs from Mathlib, with changes
(copyright the Mathlib authors, Apache License, Version 2.0).
See ATTRIBUTION.md.


Attribution for material adapted in this archive
# Attribution

## The release
This project is a rewriting of the public Lean4 proof in the release of Alpöge et al. (<https://math.mit.edu/~drew/alpoge-anon-claude/>). The definitions in `src/Definitions` and the statements of the stronger forms in `src/Theorems` are adapted, with changes, from the statement files of that release, and `lakefile.toml` is adapted from it. The other Lean4 files were written with that release's proofs as a guide. The material from the release is included under Apache 2.0.

## Other sources
Comments cite the literature; the citations were supplied by Claude and no person has checked them. Some proofs follow a text closely: the uniformisation theorem (Marshall's notes, Ahlfors), the Morse lemma (Stacks Project, 0CBY), Khovanskii's bound (order of proof after Lotz–Natarajan and Sottile), André–Oort from Zilber–Pink (Daw–Ren). The first outline of Landau's lemma (`Lib.Analysis.Mellin.Laplace`) followed the Lean4 proof of the Generalized Riemann Hypothesis for Dirichlet L-functions (<https://github.com/lsernau/grh-lean>) and Montgomery–Vaughan, Lemma 15.1.

## Mathlib
Each declaration below adapts or closely follows, in whole or in part and with changes, a definition, statement or proof from Mathlib (Apache License, Version 2.0). Names may omit a namespace. Mathlib names and files are those of commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

| file | declaration | Mathlib declaration | Mathlib file |
|---|---|---|---|
| `src/Lib/Elliptic/WeierstrassP.lean` | `PeriodPair.exists_weierstrassP_eq` | `PeriodPair.relation_eq_zero` | `Mathlib/Analysis/SpecialFunctions/Elliptic/Weierstrass.lean` |
| `src/Lib/Group/Translation.lean` | `Matrix.SpecialLinearGroup.translation` | `Matrix.GeneralLinearGroup.upperRightHom` | `Mathlib/LinearAlgebra/Matrix/GeneralLinearGroup/FinTwo.lean` |
| `src/Lib/Modular/Expansions/JInvariant.lean` | `Modular.exists_three_div_four_le_im_smul` | `ModularGroup.exists_one_half_le_im_smul` | `Mathlib/NumberTheory/Modular.lean` |
| `src/Lib/Modular/Expansions/LevelOne.lean` | `Modular.qExpansion_E₄_coeff` | `ModularForm.E₄_qExpansion_coeff_one` | `Mathlib/NumberTheory/ModularForms/LevelOne/DimensionFormula.lean` |
| `src/Lib/Modular/Expansions/LevelOne.lean` | `Modular.qExpansion_E₆_coeff` | `ModularForm.E₆_qExpansion_coeff_one` | `Mathlib/NumberTheory/ModularForms/LevelOne/DimensionFormula.lean` |
| `src/Lib/Modular/Forms/Hecke.lean` | `Modular.slash_coe_eq_iff` | `ModularForm.slash_action_eq'_iff` | `Mathlib/NumberTheory/ModularForms/SlashActions.lean` |
| `src/Lib/Modular/Forms/Hecke.lean` | `Modular.slash_mul` | `ModularForm.slash_mul` | `Mathlib/NumberTheory/ModularForms/SlashActions.lean` |
| `src/Lib/Modular/Functions/Fricke.lean` | `Modular.exists_hasSum_twistedSigma` | `tsum_prod_pow_eq_tsum_sigma` | `Mathlib/NumberTheory/TsumDivisorsAntidiagonal.lean` |
| `src/Lib/Modular/Functions/InvariantDerivative.lean` | `Modular.norm_taylorCoeff_le` | `Derivative.norm_normalizedDerivOfComplex_le` | `Mathlib/NumberTheory/ModularForms/Derivative.lean` |
| `src/Lib/NumberField/Galois/RootsOfUnity.lean` | `IsPrimitiveRoot.coe_autToPow_eq` | `IsPrimitiveRoot.autToPow_eq_modularCyclotomicCharacter` | `Mathlib/NumberTheory/Cyclotomic/CyclotomicCharacter.lean` |
| `src/Lib/NumberField/Galois/RootsOfUnity.lean` | `NumberField.irreducible_cyclotomic_of_coprime_discr` | `IsCyclotomicExtension.Rat.adjoin_singleton_eq_top_aux` | `Mathlib/NumberTheory/NumberField/Cyclotomic/Basic.lean` |

Apache License text, with typographic quotation marks and line breaks
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      “License” shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      “Licensor” shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      “Legal Entity” shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      “control” means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50 %) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      “You” (or “Your”) shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      “Source” form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      “Object” form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      “Work” shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      “Derivative Works” shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, anno-
      tations, el-
      aborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      “Contribution” shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, “submitted”
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as “Not a Contribution.”

      “Contributor” shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, im-
      port, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a “NOTICE” text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an “AS IS” BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets “[]”
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syn-
      tax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same “printed page” as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the “License”);
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an “AS IS” BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/

theorem Conjectures.PaperProblems.SerreTorsionUniform : (by
  classical
  exact
    ∃ C : ℕ,
    let J : Finset ℚ := {0,1728,-3375,8000,-32768,54000,287496,-884736,
      -12288000,16581375,-884736000,-147197952000,-262537412640768000}
    ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ J →
      ∀ p : ℕ, Nat.Prime p → C < p →
        let T := AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ)
        ∀ g : T ≃+ T, ∃ s : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
          ∀ t : T, WeierstrassCurve.Affine.Point.map (W' := E) s.toAlgHom t.val = (g t).val) := by
  classical
  refine ⟨2 ^ 2 ^ 145, ?_⟩
  intro J E inst hj p hp large T g
  have h : ¬ E.HasComplexMultiplication := by
    intro cm
    obtain ⟨τ, eq, nc⟩ := CMJ.analyticCM E cm
    exact hj (CMJ.classify eq nc)
  exact Theorems.serre_uniformity_rat E h hp large g
