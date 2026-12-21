import Conjectures.YesMetaSetTheory.SharpDevlinLimitDefStageUltrapower.PredicateDefHierarchy

/-! # 截取有界载体上的谓词后保持 Def 历史 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {n m : Nat} (P : UnarySchema n) (ρ : Env M n) (Q : UnarySchema m) (σ : Env M m)

private theoremₛ jpdef_next_congr_l {ω U D : M.Domain}
    (agree : ∀ x, M.mem x U → (P.denote ρ x ↔ Q.denote σ x))
    (next : Jpdef_next_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω U D) : Jpdef_next_d ((kp_pair_l (ZF.modelsKP Z))) Q σ ω U D := by
  obtain_dep ⟨T, cut, hD⟩ := next
  exact ⟨T, fun x => (cut x).trans (and_congr_right (agree x)), hD⟩

/-- 若两个谓词在历史图的全部载体上相符，同一历史图也见证第二个谓词的层值。 -/
theoremₛ jpdef_value_congr_zf_l {ω a X : M.Domain}
    (hX : Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω a X)
    (agree : ∀ b U, M.mem b a → Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω b U →
      ∀ x, M.mem x U → (P.denote ρ x ↔ Q.denote σ x)) :
    Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) Q σ ω a X := by
  obtain ⟨F, hF, value⟩ := hX
  have history (H Y : M.Domain)
      (rows : ∀ b U, M.PairMember ((kp_pair_l (ZF.modelsKP Z))) b U H → M.PairMember ((kp_pair_l (ZF.modelsKP Z))) b U F)
      (hY : (jpdef_history_s (𝒞 := kpair_convention_l) P).denote (ρ.push ω) H Y) :
      (jpdef_history_s (𝒞 := kpair_convention_l) Q).denote (σ.push ω) H Y := by
    apply (jpdef_history_schema_l ((kp_pair_l (ZF.modelsKP Z))) Q Z.1 σ ω H Y).mpr
    intro x
    refine ((jpdef_history_schema_l ((kp_pair_l (ZF.modelsKP Z))) P Z.1 ρ ω H Y).mp hY x).trans ?_
    refine exists_congr fun b => exists_congr fun U => exists_congr fun D => and_congr_right ?_
    intro row
    have inF := rows b U row
    have ba := (hF.1.2.2 b).mpr ⟨U, inF⟩
    have hU : Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω b U := hF.recursionValue_of_pairMember ba inF
    have same := agree b U ba hU
    exact and_congr
      ⟨jpdef_next_congr_l Z P ρ Q σ same, jpdef_next_congr_l Z Q σ P ρ (fun t ht => (same t ht).symm)⟩
      Iff.rfl
  refine ⟨F, ⟨hF.1, ?_⟩, history F X (fun _ _ row => row) value⟩
  intro b ba U row
  obtain ⟨R, restriction, hU⟩ := hF.2 b ba U row
  exact ⟨R, restriction, history R U (fun c V h => ((restriction.2 c V).mp h).2) hU⟩

theoremₛ jpdef_value_congr_l (_wf : WellFounded M.mem) {ω a X : M.Domain}
    (_oa : M.IsOrdinal a) (hX : Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω a X)
    (agree : ∀ b U, M.mem b a → Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω b U →
      ∀ x, M.mem x U → (P.denote ρ x ↔ Q.denote σ x)) :
    Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) Q σ ω a X :=
  jpdef_value_congr_zf_l Z P ρ Q σ hX agree

end YesMetaZFC.SetTheory.InnerModel
