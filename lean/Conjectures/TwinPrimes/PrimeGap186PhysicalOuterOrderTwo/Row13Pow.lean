import Conjectures.TwinPrimes.PrimeGap186PhysicalOuterOrderTwo.Row13Inputs

open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse PackedNat

namespace Outer186OrderTwo.Row13
noncomputable section

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
noncomputable def x0 : {l : List Row // l = Swift.shortPowers 0 95639 12 d0.val} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
noncomputable def x1 : {l : List Row // l = Swift.shortPowers 40960 95639 12 d1.val} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
noncomputable def x2 : {l : List Row // l = Swift.shortPowers 27306 95639 12 d2.val} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
noncomputable def x3 : {l : List Row // l = Swift.shortPowers 69632 95639 12 d3.val} := by
  refine ⟨?x, ?_⟩; swap; conv => rhs; reduce

def slimList (a0 a1 a2 a3 : List Row) : List Stored :=
  inputs.map fun a =>
    let value := if a.channel = 0 then a0 else if a.channel = 1 then a1 else if a.channel = 2 then a2 else a3
    restrict a.offset a.length (value.getD a.power zero)

def frozenAtoms (i : ℕ) := (slimList x0.val x1.val x2.val x3.val).getD i Stored.empty

theorem storage_eq : pData.packedAtoms inputs = frozenAtoms := by
  have hlay0 : layout 0 inputs = (0, 95639, 12) := by decide +kernel
  have hlay1 : layout 1 inputs = (40960, 95639, 12) := by decide +kernel
  have hlay2 : layout 2 inputs = (27306, 95639, 12) := by decide +kernel
  have hlay3 : layout 3 inputs = (69632, 95639, 12) := by decide +kernel
  have hlist :
      (let (f₀, k₀, e₀) := layout 0 inputs
       let (f₁, k₁, e₁) := layout 1 inputs
       let (f₂, k₂, e₂) := layout 2 inputs
       let (f₃, k₃, e₃) := layout 3 inputs
       let a₀ := Swift.power pData grid 0 f₀ k₀ e₀
       let a₁ := Swift.power pData grid 1 f₁ k₁ e₁
       let a₂ := Swift.power pData grid 2 f₂ k₂ e₂
       let a₃ := Swift.power pData grid 3 f₃ k₃ e₃
       inputs.map fun a =>
         let value := if a.channel = 0 then a₀ else if a.channel = 1 then a₁ else if a.channel = 2 then a₂ else a₃
         restrict a.offset a.length (value.getD a.power zero)) = slimList x0.val x1.val x2.val x3.val := by
    rw [hlay0, hlay1, hlay2, hlay3]
    dsimp only [slimList, Swift.power]
    rw [x0.property, x1.property, x2.property, x3.property,
        d0.property, d1.property, d2.property, d3.property]
  funext i
  change (let v := pData.fastFields (N + 1)
          let (f₀, k₀, e₀) := layout 0 inputs
          let (f₁, k₁, e₁) := layout 1 inputs
          let (f₂, k₂, e₂) := layout 2 inputs
          let (f₃, k₃, e₃) := layout 3 inputs
          let a₀ := Swift.power pData v 0 f₀ k₀ e₀
          let a₁ := Swift.power pData v 1 f₁ k₁ e₁
          let a₂ := Swift.power pData v 2 f₂ k₂ e₂
          let a₃ := Swift.power pData v 3 f₃ k₃ e₃
          (inputs.map fun (a : RankAtom) =>
            let value := if a.channel = 0 then a₀ else if a.channel = 1 then a₁ else if a.channel = 2 then a₂ else a₃
            restrict a.offset a.length (value.getD a.power zero)).getD i Stored.empty) = _
  rw [grid_eq]
  exact congrArg (fun l : List Stored => l.getD i Stored.empty) hlist

def init := starting m inputs frozenAtoms

end
end Outer186OrderTwo.Row13
