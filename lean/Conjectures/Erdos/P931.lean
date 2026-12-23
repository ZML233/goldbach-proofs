import Conjectures.Erdos.P931.Solution01

/-
SPDX-License-Identifier: Apache-2.0
Erdős problem 931, finiteness of the second coordinates.
Modified from Xiru An with Claude and OpenAI Codex, using Peilin Liu's proof and data.
https://github.com/dawncx0825/erdos-931-palomar/tree/291365a98bee2671e0d6733ca752fce9498cce63
https://github.com/dawncx0825/erdos-931-palomar/blob/291365a98bee2671e0d6733ca752fce9498cce63/NOTICE.md
https://github.com/peilinliu66-dev/number-theory-notes/tree/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/Erdos-931

This adaptation uses the community proof of the Vojta input, restores
the additional low-genus lemmas, regroups the argument and proves new
forms of the finite checks with smaller certificates. It verifies a
common cover of the remaining ranges and projects onto the second
coordinate. The compiled proof needs no separate data files.

Sources and notices from the formalization by Xiru An
# Sources and attribution

The [problem statement](JSP773/Statement.lean) and the displayed statement
of `JSP773.erdos_931` in [Solution](JSP773/Solution.lean) reproduce the
main theorem type from [Formal Conjectures, lines 39–42](https://github.com/google-deepmind/formal-conjectures/blob/1888ddd409b7063999cf825847611f92f786f481/FormalConjectures/ErdosProblems/931.lean#L39-L42).
Copyright 2025 The Formal Conjectures Authors. The excerpt is licensed under
the [Apache License, Version 2.0](LICENSE). The namespace,
declaration names, local definitions and proof are changed here. The
variants in that file are outside the scope of this project.

Peilin Liu supplied the strategy and finite data in
[the main note](https://github.com/peilinliu66-dev/number-theory-notes/blob/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/JSP-000773.md)
and [Appendices A–D](https://github.com/peilinliu66-dev/number-theory-notes/tree/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/Erdos-931).
They are mathematical inputs to the present development. The attached
computations use the selected coefficient tables and witnesses. The
kernel checks the properties required from those values.

Xiru An ([@dawncx0825](https://github.com/dawncx0825)) is the author
and submitter of the accompanying manuscript and directed this
formalization. Claude and OpenAI Codex provided substantial assistance
with derivations, writing and debugging Lean4 proofs, certificate
generators, testing and exposition. The formalization uses a reduction
through the pinned [OpenAI Lean4 library](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean)
and Mathlib. Those dependencies retain their own authorship and licenses.
No claim of priority or sole manual authorship is made.

## Lean4.36 port

The port is based on Xiru An's [Lean4.34.1 release](https://github.com/dawncx0825/jsp-000773-erdos-931-lean/tree/ca6f672c0cc866417ea855b7bd82f9da4e2d4237).
All JSP773 files have been adapted to Lean4 modules. Larger files have been
split and some computations now share data and reconstruct witnesses at
el-
aboration time. The new code is distributed under Apache-2.0. Rights in
the cited manuscripts and the underlying materials remain with their authors.

The OAI directory includes the 747 modules used from the
[OpenAI Lean4 library](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean),
under [Apache-2.0](LICENSE). Compatibility edits also draw on
[markprizmic1-source's unofficial Lean4.36 port](https://github.com/markprizmic1-source/openai-math-lean436/tree/0a39fb52b8a2f36603dd3e776b2a05e86658d0e1),
under the same license. The port uses these sources for specific results
and makes no claim about verification of other theorems from those projects.

### Changes from the OpenAI revision

The following files include changes from the community port.

- `OAI/NumberTheory/ABC/Decoder/PacketCartier.lean`
- `OAI/NumberTheory/ABC/Decoder/PacketConstruct.lean`
- `OAI/NumberTheory/ABC/Transport/Matrix.lean`
- `OAI/NumberTheory/ABC/Witt/Basic.lean`
- `OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Envelope/Admissible.lean`
- `OAI/NumberTheory/Transcendence/AGL/Tile.lean`
- `OAI/NumberTheory/Transcendence/Arith/AlgHeight/Roots.lean`
- `OAI/NumberTheory/Transcendence/Arith/Gauge/Exact.lean`
- `OAI/NumberTheory/Transcendence/Arith/Gauge/Minkowski.lean`
- `OAI/NumberTheory/Transcendence/Arith/Geometry/Count.lean`
- `OAI/NumberTheory/Transcendence/Arith/Geometry/Lattice.lean`
- `OAI/NumberTheory/Transcendence/Arith/Local/Adic.lean`
- `OAI/NumberTheory/Transcendence/Arith/Local/Basic.lean`
- `OAI/NumberTheory/Transcendence/Arith/Local/Frob.lean`
- `OAI/NumberTheory/Transcendence/Arith/Place/Defs.lean`
- `OAI/NumberTheory/Transcendence/Arith/Place/Infinity.lean`
- `OAI/NumberTheory/Transcendence/Arith/Place/Residue.lean`
- `OAI/NumberTheory/Transcendence/Arith/Place/Value.lean`
- `OAI/NumberTheory/Transcendence/Exponential/Probe/Primes.lean`
- `OAI/NumberTheory/Transcendence/Geo/Spectral/Basic.lean`
- `OAI/NumberTheory/Transcendence/Groups/Affine/Units.lean`
- `OAI/NumberTheory/Transcendence/Hermite.lean`
- `OAI/NumberTheory/Transcendence/MatrixApprox/Basic.lean`
- `OAI/NumberTheory/Transcendence/MatrixApprox/Coords.lean`
- `OAI/NumberTheory/Transcendence/MatrixApprox/Factor.lean`
- `OAI/NumberTheory/Transcendence/MatrixApprox/PiKronecker.lean`
- `OAI/NumberTheory/Transcendence/MatrixApprox/Tensor.lean`
- `OAI/NumberTheory/Transcendence/Schanuel/Cube/Geodesic.lean`
- `OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Boundary.lean`
- `OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/FiniteGeneration.lean`
- `OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Weights.lean`
- `OAI/NumberTheory/Transcendence/Schanuel/TensorPrice/Basic.lean`
- `OAI/NumberTheory/Transcendence/Schanuel/TensorPrice/Tensor.lean`
- `OAI/NumberTheory/Transcendence/Schanuel/ThermalPrice/Operator.lean`
- `OAI/NumberTheory/Transcendence/Shared/Batcher.lean`
- `OAI/NumberTheory/Transcendence/Shared/Compound.lean`
- `OAI/NumberTheory/Transcendence/Shared/Matrix/BlockUnitriangular.lean`
- `OAI/NumberTheory/Transcendence/Shared/Matrix/UnitriangularGrowth.lean`
- `OAI/NumberTheory/Transcendence/Shared/PolyAction/Basic.lean`
- `OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Kernel.lean`
- `OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Rigidity.lean`
- `OAI/NumberTheory/Transcendence/Tensor/Diagonal/HostCargo.lean`
- `OAI/NumberTheory/Transcendence/Tensor/Tropical/Object.lean`
- `OAI/NumberTheory/Vojta/Geometry/JetCounting/ExponentialMoment.lean`

The following files have additional local edits for Lean4.36 or the local charge lemma.

- `OAI/NumberTheory/ABC/Curve/Hurwitz/PowerSums.lean`
- `OAI/NumberTheory/Transcendence/Shared/SpecCycle.lean`
- `OAI/NumberTheory/Vojta/Unbounded/BelyiPolynomial.lean`
- `OAI/NumberTheory/Vojta/Unbounded/Four/CurveHeight/AdelicCharges.lean`
- `OAI/NumberTheory/Vojta/Unbounded/HigherAbc/CoordinateIndices.lean`
- `OAI/NumberTheory/Vojta/Unbounded/LinearForms/AlgebraicTransport/RowCost.lean`
- `OAI/NumberTheory/Vojta/Unbounded/LinearForms/HorizontalPacket/Frames.lean`
- `OAI/NumberTheory/Vojta/Unbounded/LinearForms/JetCount/ExceptionalPolynomial.lean`


Related work on Vojta by Alpöge et al. with Claude, rewritten by
Luke Sernau with Claude. Reference for the survey and proof search.
lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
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


Apache License text with typographic quotation marks and line breaks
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

theorem Conjectures.Erdos.P931 : (
open scoped Classical in
letI := Classical.propDecidable;
let factors (n k : ℕ) := (∏ i ∈ Finset.Icc 1 k, (n + i)).primeFactors;
∀ k₁ k₂ : ℕ, 3 ≤ k₂ → k₂ ≤ k₁ →
  {n₂ : ℕ | ∃ n₁ : ℕ, n₁ + k₁ ≤ n₂ ∧ factors n₁ k₁ = factors n₂ k₂}.Finite
) := by
  intro factors k l hl hlk
  refine ((JSP773.Sm.all_pairs k l hl hlk).image Prod.snd).subset ?_
  rintro y ⟨x, hdiff, hf⟩
  exact ⟨(x, y), ⟨hdiff, hf⟩, rfl⟩
