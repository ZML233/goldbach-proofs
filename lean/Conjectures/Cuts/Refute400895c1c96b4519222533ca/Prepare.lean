import Conjectures.Cuts.Refute400895c1c96b4519222533ca.Analysis
import Conjectures.Cuts.Refute400895c1c96b4519222533ca.Assemble
import Conjectures.Cuts.Refute400895c1c96b4519222533ca.Base
import Conjectures.Cuts.Refute400895c1c96b4519222533ca.High
import Conjectures.Cuts.Refute400895c1c96b4519222533ca.Quad
import Conjectures.Cuts.Refute400895c1c96b4519222533ca.SelectBridge
import Conjectures.Cuts.Refute400895c1c96b4519222533ca.Sieve
import Conjectures.Cuts.Refute400895c1c96b4519222533ca.Size
import Conjectures.Cuts.Refute400895c1c96b4519222533ca.Spectrum

namespace E432
open OAI.Ostmann
open scoped SchwartzMap

theorem initial_data {A B : Set ℕ} (h : Candidate A B) :
    ∃ (P0 : PublishedProgressionInput) (C : ℝ) (ψ : 𝓢(ℝ, ℂ)),
      MertensEstimate C ∧ FinishInput P0 C ψ := by
  obtain ⟨P0, ⟨hr⟩, hb, hs, hq, C, CH, hM, hMH⟩ := analysis_inputs
  have sz := sizes_of sharp h (thin_of sharp hM h) (thin_of sharp hM h.symm)
  obtain ⟨a, ha, ht⟩ := tails_of sz
  have quad := quadratic_smallness hb P0 hr hs hq hM h ha ht
  have small := all_character_decorrelation P0 hM h sz ha ht quad
    (4 / 10000) (6 / 10000) (by norm_num) (by norm_num)
  have mass := favorable_tail_prime_mass sharp h sz ha ht C CH hM hMH
  have sel := select_input P0 hM h ha ht small mass
  obtain ⟨ψ, hf⟩ := selectExistsFinish hMH sel
  exact ⟨P0, C, ψ, hM, hf⟩

end E432
