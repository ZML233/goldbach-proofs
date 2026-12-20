import Mathlib
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.Syntax

/- SPDX-License-Identifier: Apache-2.0
Adapted from Evan Sinclair Smith's formalization with OpenAI Codex.
https://github.com/evnsnclr/tarski-exponential/tree/1c54b50c1ae46677805bd24dca0f8018a317d6cc
Changes for v4.36.0 and Goldbach include regrouping modules, imports,
visibility, API updates, and explicit proofs and instances.
See Reduction for attribution and the Apache 2.0 license link.
-/

-- Sequent.lean
section
namespace OMA.TarskiH3
open FirstOrder FirstOrder.Language Encodable

inductive SeqProv : List OForm → List OForm → Prop
  | ax {Γ Δ φ} : φ ∈ Γ → φ ∈ Δ → SeqProv Γ Δ
  | botL {Γ Δ} : OForm.bot ∈ Γ → SeqProv Γ Δ
  | impL {Γ Δ φ ψ} : OForm.imp φ ψ ∈ Γ →
      SeqProv Γ (φ :: Δ) → SeqProv (ψ :: Γ) Δ → SeqProv Γ Δ
  | impR {Γ Δ φ ψ} : OForm.imp φ ψ ∈ Δ →
      SeqProv (φ :: Γ) (ψ :: Δ) → SeqProv Γ Δ
  | allL {Γ Δ k φ t} : OForm.all k φ ∈ Γ → t.noBVar = true →
      SeqProv (φ.substB k t :: Γ) Δ → SeqProv Γ Δ
  | allR {Γ Δ k φ v} : OForm.all k φ ∈ Δ →
      (∀ ψ ∈ Γ, ψ.hasFVar v = false) → (∀ ψ ∈ Δ, ψ.hasFVar v = false) →
      SeqProv Γ (φ.substB k (.fvar v) :: Δ) → SeqProv Γ Δ
  | eqRefl {Γ Δ t} : t.noBVar = true →
      SeqProv (.eq t t :: Γ) Δ → SeqProv Γ Δ
  | eqSymm {Γ Δ t₁ t₂} : OForm.eq t₁ t₂ ∈ Γ →
      SeqProv (.eq t₂ t₁ :: Γ) Δ → SeqProv Γ Δ
  | eqTrans {Γ Δ t₁ t₂ t₃} : OForm.eq t₁ t₂ ∈ Γ → OForm.eq t₂ t₃ ∈ Γ →
      SeqProv (.eq t₁ t₃ :: Γ) Δ → SeqProv Γ Δ
  | congNeg {Γ Δ t₁ t₂} : OForm.eq t₁ t₂ ∈ Γ →
      SeqProv (.eq (.neg t₁) (.neg t₂) :: Γ) Δ → SeqProv Γ Δ
  | congExp {Γ Δ t₁ t₂} : OForm.eq t₁ t₂ ∈ Γ →
      SeqProv (.eq (.exp t₁) (.exp t₂) :: Γ) Δ → SeqProv Γ Δ
  | congAdd {Γ Δ t₁ s₁ t₂ s₂} : OForm.eq t₁ s₁ ∈ Γ → OForm.eq t₂ s₂ ∈ Γ →
      SeqProv (.eq (.add t₁ t₂) (.add s₁ s₂) :: Γ) Δ → SeqProv Γ Δ
  | congMul {Γ Δ t₁ s₁ t₂ s₂} : OForm.eq t₁ s₁ ∈ Γ → OForm.eq t₂ s₂ ∈ Γ →
      SeqProv (.eq (.mul t₁ t₂) (.mul s₁ s₂) :: Γ) Δ → SeqProv Γ Δ
  | congLe {Γ Δ t₁ s₁ t₂ s₂} : OForm.eq t₁ s₁ ∈ Γ → OForm.eq t₂ s₂ ∈ Γ →
      OForm.le t₁ t₂ ∈ Γ → SeqProv (.le s₁ s₂ :: Γ) Δ → SeqProv Γ Δ

lemma SeqProv.sound {Γ Δ : List OForm} (h : SeqProv Γ Δ)
    (M : Type*) [L.Structure M] (ρ σ : ℕ → M)
    (hΓ : ∀ φ ∈ Γ, φ.Realize M ρ σ) : ∃ ψ ∈ Δ, ψ.Realize M ρ σ := by
  induction h generalizing ρ with
  | ax h1 h2 => exact ⟨_, h2, hΓ _ h1⟩
  | botL h1 => exact False.elim (hΓ _ h1)
  | impL h1 _ _ ih1 ih2 =>
    obtain ⟨χ, hχ, hχR⟩ := ih1 ρ hΓ
    rcases List.mem_cons.mp hχ with rfl | hχ'
    · exact ih2 ρ (fun ψ hψ => by
        rcases List.mem_cons.mp hψ with rfl | hψ'
        · exact hΓ _ h1 hχR
        · exact hΓ _ hψ')
    · exact ⟨χ, hχ', hχR⟩
  | @impR Γ Δ φ ψ h1 _ ih =>
    by_cases hφ : φ.Realize M ρ σ
    · obtain ⟨χ, hχ, hχR⟩ := ih ρ (fun ψ hψ => by
        rcases List.mem_cons.mp hψ with rfl | hψ'
        · exact hφ
        · exact hΓ _ hψ')
      rcases List.mem_cons.mp hχ with rfl | hχ'
      · exact ⟨_, h1, fun _ => hχR⟩
      · exact ⟨χ, hχ', hχR⟩
    · exact ⟨_, h1, fun h => False.elim (hφ h)⟩
  | allL h1 ht _ ih =>
    apply ih ρ
    intro ψ hψ
    rcases List.mem_cons.mp hψ with rfl | hψ'
    · exact (OForm.realize_substB ρ σ ht).mpr (hΓ _ h1 _)
    · exact hΓ _ hψ'
  | @allR Γ Δ k φ v h1 hfvΓ hfvΔ _ ih =>
    by_contra hno
    push Not at hno
    have hall : ¬ ∀ x : M, φ.Realize M ρ (Function.update σ k x) := hno _ h1
    push Not at hall
    obtain ⟨x, hx⟩ := hall
    obtain ⟨χ, hχ, hχR⟩ := ih (Function.update ρ v x) (fun ψ hψ =>
      (OForm.realize_update_fvar ρ σ (hfvΓ ψ hψ)).mpr (hΓ ψ hψ))
    rcases List.mem_cons.mp hχ with rfl | hχ'
    · have hsub := (OForm.realize_substB (Function.update ρ v x) σ rfl).mp hχR
      simp only [OTerm.eval, Function.update_self] at hsub
      have hφfv : φ.hasFVar v = false := hfvΔ (.all k φ) h1
      exact hx ((OForm.realize_update_fvar ρ (Function.update σ k x) hφfv).mp hsub)
    · exact hno χ hχ' ((OForm.realize_update_fvar ρ σ (hfvΔ χ hχ')).mp hχR)
  | eqRefl _ _ ih =>
    exact ih ρ (fun ψ hψ => by
      rcases List.mem_cons.mp hψ with rfl | hψ'
      · exact rfl
      · exact hΓ _ hψ')
  | eqSymm h1 _ ih =>
    exact ih ρ (fun ψ hψ => by
      rcases List.mem_cons.mp hψ with rfl | hψ'
      · exact (hΓ _ h1).symm
      · exact hΓ _ hψ')
  | eqTrans h1 h2 _ ih =>
    exact ih ρ (fun ψ hψ => by
      rcases List.mem_cons.mp hψ with rfl | hψ'
      · exact (hΓ _ h1).trans (hΓ _ h2)
      · exact hΓ _ hψ')
  | congNeg h1 _ ih =>
    exact ih ρ (fun ψ hψ => by
      rcases List.mem_cons.mp hψ with rfl | hψ'
      · change Structure.funMap (L := L) fNeg ![_] = Structure.funMap (L := L) fNeg ![_]
        rw [show _ = _ from hΓ _ h1]
      · exact hΓ _ hψ')
  | congExp h1 _ ih =>
    exact ih ρ (fun ψ hψ => by
      rcases List.mem_cons.mp hψ with rfl | hψ'
      · change Structure.funMap (L := L) fExp ![_] = Structure.funMap (L := L) fExp ![_]
        rw [show _ = _ from hΓ _ h1]
      · exact hΓ _ hψ')
  | congAdd h1 h2 _ ih =>
    exact ih ρ (fun ψ hψ => by
      rcases List.mem_cons.mp hψ with rfl | hψ'
      · change Structure.funMap (L := L) fAdd ![_, _] = Structure.funMap (L := L) fAdd ![_, _]
        rw [show _ = _ from hΓ _ h1, show _ = _ from hΓ _ h2]
      · exact hΓ _ hψ')
  | congMul h1 h2 _ ih =>
    exact ih ρ (fun ψ hψ => by
      rcases List.mem_cons.mp hψ with rfl | hψ'
      · change Structure.funMap (L := L) fMul ![_, _] = Structure.funMap (L := L) fMul ![_, _]
        rw [show _ = _ from hΓ _ h1, show _ = _ from hΓ _ h2]
      · exact hΓ _ hψ')
  | congLe h1 h2 h3 _ ih =>
    exact ih ρ (fun ψ hψ => by
      rcases List.mem_cons.mp hψ with rfl | hψ'
      · change Structure.RelMap (L := L) rLe ![_, _]
        rw [← show _ = _ from hΓ _ h1, ← show _ = _ from hΓ _ h2]
        exact hΓ _ h3
      · exact hΓ _ hψ')

def encT : OTerm → ℕ
  | .fvar v => Nat.pair 0 v + 1
  | .bvar k => Nat.pair 1 k + 1
  | .zero => Nat.pair 2 0 + 1
  | .one => Nat.pair 3 0 + 1
  | .neg t => Nat.pair 4 (encT t) + 1
  | .exp t => Nat.pair 5 (encT t) + 1
  | .add t₁ t₂ => Nat.pair 6 (Nat.pair (encT t₁) (encT t₂)) + 1
  | .mul t₁ t₂ => Nat.pair 7 (Nat.pair (encT t₁) (encT t₂)) + 1

def encF : OForm → ℕ
  | .bot => Nat.pair 0 0 + 1
  | .eq t₁ t₂ => Nat.pair 1 (Nat.pair (encT t₁) (encT t₂)) + 1
  | .le t₁ t₂ => Nat.pair 2 (Nat.pair (encT t₁) (encT t₂)) + 1
  | .imp φ ψ => Nat.pair 3 (Nat.pair (encF φ) (encF ψ)) + 1
  | .all k φ => Nat.pair 4 (Nat.pair k (encF φ)) + 1

lemma encT_pos (t : OTerm) : 0 < encT t := by
  cases t <;> exact Nat.succ_pos _

lemma encF_pos (φ : OForm) : 0 < encF φ := by
  cases φ <;> exact Nat.succ_pos _

lemma pair_add_ge (a b : ℕ) : a + b ≤ Nat.pair a b := by
  unfold Nat.pair
  split_ifs with h
  · nlinarith
  · nlinarith

lemma encF_ge_size (φ : OForm) : φ.size ≤ encF φ := by
  induction φ with
  | bot => simp [OForm.size, encF]
  | eq _ _ => simp [OForm.size, encF]
  | le _ _ => simp [OForm.size, encF]
  | imp φ ψ ih₁ ih₂ =>
    simp only [OForm.size, encF]
    have h1 := pair_add_ge 3 (Nat.pair (encF φ) (encF ψ))
    have h2 := pair_add_ge (encF φ) (encF ψ)
    omega
  | all k φ ih =>
    simp only [OForm.size, encF]
    have h1 := pair_add_ge 4 (Nat.pair k (encF φ))
    have h2 := pair_add_ge k (encF φ)
    omega

def decT (n : ℕ) : Option OTerm :=
  if h : n = 0 then none
  else
    let p := (n - 1).unpair
    have hp2 : p.2 < n := by
      have : p.2 ≤ n - 1 := Nat.unpair_right_le (n - 1)
      omega
    match p.1 with
    | 0 => some (.fvar p.2)
    | 1 => some (.bvar p.2)
    | 2 => if p.2 = 0 then some .zero else none
    | 3 => if p.2 = 0 then some .one else none
    | 4 => (decT p.2).map .neg
    | 5 => (decT p.2).map .exp
    | 6 =>
      have ha : p.2.unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le p.2) hp2
      have hb : p.2.unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le p.2) hp2
      match decT p.2.unpair.1, decT p.2.unpair.2 with
      | some t₁, some t₂ => some (.add t₁ t₂)
      | _, _ => none
    | 7 =>
      have ha : p.2.unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le p.2) hp2
      have hb : p.2.unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le p.2) hp2
      match decT p.2.unpair.1, decT p.2.unpair.2 with
      | some t₁, some t₂ => some (.mul t₁ t₂)
      | _, _ => none
    | _ => none
termination_by n

lemma decT_encT (t : OTerm) : decT (encT t) = some t := by
  induction t with
  | fvar v => rw [encT, decT]; simp
  | bvar k => rw [encT, decT]; simp
  | zero => rw [encT, decT]; simp
  | one => rw [encT, decT]; simp
  | neg t ih => rw [encT, decT]; simp [ih]
  | exp t ih => rw [encT, decT]; simp [ih]
  | add t₁ t₂ ih₁ ih₂ => rw [encT, decT]; simp [ih₁, ih₂]
  | mul t₁ t₂ ih₁ ih₂ => rw [encT, decT]; simp [ih₁, ih₂]

lemma encT_injective : Function.Injective encT := fun a b h => by
  have := congrArg decT h
  rw [decT_encT, decT_encT] at this
  exact Option.some.inj this

lemma encT_decT {n : ℕ} {t : OTerm} (h : decT n = some t) : encT t = n := by
  induction n using Nat.strong_induction_on generalizing t with
  | ind n ih =>
    rw [decT] at h
    by_cases hn : n = 0
    · simp [hn] at h
    · simp only [dite_eq_right hn] at h
      set p := (n - 1).unpair with hp
      have hp2 : p.2 < n := lt_of_le_of_lt (Nat.unpair_right_le (n - 1)) (by omega)
      have hpair : Nat.pair p.1 p.2 + 1 = n := by
        rw [hp, Nat.pair_unpair]; omega
      rcases h1 : p.1 with _ | _ | _ | _ | _ | _ | _ | _ | k
      · simp [h1] at h; subst h; simpa [encT, h1] using hpair
      · simp [h1] at h; subst h; simpa [encT, h1] using hpair
      · simp [h1] at h; rcases h with ⟨h0, rfl⟩; simpa [encT, h1, h0] using hpair
      · simp [h1] at h; rcases h with ⟨h0, rfl⟩; simpa [encT, h1, h0] using hpair
      · simp [h1] at h; rcases h with ⟨u, hu, rfl⟩
        rw [encT, ih p.2 hp2 hu]; simpa [h1] using hpair
      · simp [h1] at h; rcases h with ⟨u, hu, rfl⟩
        rw [encT, ih p.2 hp2 hu]; simpa [h1] using hpair
      · simp only [h1] at h
        have ha : p.2.unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le p.2) hp2
        have hb : p.2.unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le p.2) hp2
        cases hA : decT p.2.unpair.1 with
        | none => simp [hA] at h
        | some t₁ =>
          cases hB : decT p.2.unpair.2 with
          | none => simp [hA, hB] at h
          | some t₂ =>
            simp [hA, hB] at h; subst h
            rw [encT, ih _ ha hA, ih _ hb hB, Nat.pair_unpair]
            simpa [h1] using hpair
      · simp only [h1] at h
        have ha : p.2.unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le p.2) hp2
        have hb : p.2.unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le p.2) hp2
        cases hA : decT p.2.unpair.1 with
        | none => simp [hA] at h
        | some t₁ =>
          cases hB : decT p.2.unpair.2 with
          | none => simp [hA, hB] at h
          | some t₂ =>
            simp [hA, hB] at h; subst h
            rw [encT, ih _ ha hA, ih _ hb hB, Nat.pair_unpair]
            simpa [h1] using hpair
      · simp [h1] at h

def decF (n : ℕ) : Option OForm :=
  if h : n = 0 then none
  else
    let p := (n - 1).unpair
    have hp2 : p.2 < n := by
      have : p.2 ≤ n - 1 := Nat.unpair_right_le (n - 1)
      omega
    match p.1 with
    | 0 => if p.2 = 0 then some .bot else none
    | 1 =>
      match decT p.2.unpair.1, decT p.2.unpair.2 with
      | some t₁, some t₂ => some (.eq t₁ t₂)
      | _, _ => none
    | 2 =>
      match decT p.2.unpair.1, decT p.2.unpair.2 with
      | some t₁, some t₂ => some (.le t₁ t₂)
      | _, _ => none
    | 3 =>
      have ha : p.2.unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le p.2) hp2
      have hb : p.2.unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le p.2) hp2
      match decF p.2.unpair.1, decF p.2.unpair.2 with
      | some φ, some ψ => some (.imp φ ψ)
      | _, _ => none
    | 4 =>
      have hb : p.2.unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le p.2) hp2
      (decF p.2.unpair.2).map (.all p.2.unpair.1)
    | _ => none
termination_by n

lemma decF_encF (φ : OForm) : decF (encF φ) = some φ := by
  induction φ with
  | bot => rw [encF, decF]; simp
  | eq t₁ t₂ => rw [encF, decF]; simp [decT_encT]
  | le t₁ t₂ => rw [encF, decF]; simp [decT_encT]
  | imp φ ψ ih₁ ih₂ => rw [encF, decF]; simp [ih₁, ih₂]
  | all k φ ih => rw [encF, decF]; simp [ih]

lemma encF_injective : Function.Injective encF := fun a b h => by
  have := congrArg decF h
  rw [decF_encF, decF_encF] at this
  exact Option.some.inj this

lemma encF_decF {n : ℕ} {φ : OForm} (h : decF n = some φ) : encF φ = n := by
  induction n using Nat.strong_induction_on generalizing φ with
  | ind n ih =>
    rw [decF] at h
    by_cases hn : n = 0
    · simp [hn] at h
    · simp only [dite_eq_right hn] at h
      set p := (n - 1).unpair with hp
      have hp2 : p.2 < n := lt_of_le_of_lt (Nat.unpair_right_le (n - 1)) (by omega)
      have hpair : Nat.pair p.1 p.2 + 1 = n := by
        rw [hp, Nat.pair_unpair]; omega
      rcases h1 : p.1 with _ | _ | _ | _ | _ | k
      · simp [h1] at h; rcases h with ⟨h0, rfl⟩; simpa [encF, h1, h0] using hpair
      · simp only [h1] at h
        cases hA : decT p.2.unpair.1 with
        | none => simp [hA] at h
        | some t₁ =>
          cases hB : decT p.2.unpair.2 with
          | none => simp [hA, hB] at h
          | some t₂ =>
            simp [hA, hB] at h; subst h
            rw [encF, encT_decT hA, encT_decT hB, Nat.pair_unpair]
            simpa [h1] using hpair
      · simp only [h1] at h
        cases hA : decT p.2.unpair.1 with
        | none => simp [hA] at h
        | some t₁ =>
          cases hB : decT p.2.unpair.2 with
          | none => simp [hA, hB] at h
          | some t₂ =>
            simp [hA, hB] at h; subst h
            rw [encF, encT_decT hA, encT_decT hB, Nat.pair_unpair]
            simpa [h1] using hpair
      · simp only [h1] at h
        have ha : p.2.unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le p.2) hp2
        have hb : p.2.unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le p.2) hp2
        cases hA : decF p.2.unpair.1 with
        | none => simp [hA] at h
        | some φ₁ =>
          cases hB : decF p.2.unpair.2 with
          | none => simp [hA, hB] at h
          | some φ₂ =>
            simp [hA, hB] at h; subst h
            rw [encF, ih _ ha hA, ih _ hb hB, Nat.pair_unpair]
            simpa [h1] using hpair
      · simp only [h1] at h
        have hb : p.2.unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le p.2) hp2
        simp at h; rcases h with ⟨ψ, hψ, rfl⟩
        rw [encF, ih _ hb hψ, Nat.pair_unpair]
        simpa [h1] using hpair
      · simp [h1] at h

inductive HStep : Type
  | noop : HStep
  | impL (φ ψ : OForm) : HStep
  | impR (φ ψ : OForm) : HStep
  | allL (k : ℕ) (φ : OForm) (t : OTerm) : HStep
  | allR (k : ℕ) (φ : OForm) : HStep
  | eqRefl (t : OTerm) : HStep
  | eqSymm (t₁ t₂ : OTerm) : HStep
  | eqTrans (t₁ t₂ t₃ : OTerm) : HStep
  | congNeg (t₁ t₂ : OTerm) : HStep
  | congExp (t₁ t₂ : OTerm) : HStep
  | congAdd (t₁ s₁ t₂ s₂ : OTerm) : HStep
  | congMul (t₁ s₁ t₂ s₂ : OTerm) : HStep
  | congLe (t₁ s₁ t₂ s₂ : OTerm) : HStep

def enumStep (n : ℕ) : HStep :=
  let p := n.unpair
  let tag := p.1
  let b := p.2
  match tag with
  | 0 => match decF b.unpair.1, decF b.unpair.2 with
         | some φ, some ψ => .impL φ ψ | _, _ => .noop
  | 1 => match decF b.unpair.1, decF b.unpair.2 with
         | some φ, some ψ => .impR φ ψ | _, _ => .noop
  | 2 => match decF b.unpair.2.unpair.1, decT b.unpair.2.unpair.2 with
         | some φ, some t => .allL b.unpair.1 φ t | _, _ => .noop
  | 3 => match decF b.unpair.2 with
         | some φ => .allR b.unpair.1 φ | _ => .noop
  | 4 => match decT b with
         | some t => .eqRefl t | _ => .noop
  | 5 => match decT b.unpair.1, decT b.unpair.2 with
         | some t₁, some t₂ => .eqSymm t₁ t₂ | _, _ => .noop
  | 6 => match decT b.unpair.1, decT b.unpair.2.unpair.1, decT b.unpair.2.unpair.2 with
         | some t₁, some t₂, some t₃ => .eqTrans t₁ t₂ t₃ | _, _, _ => .noop
  | 7 => match decT b.unpair.1, decT b.unpair.2 with
         | some t₁, some t₂ => .congNeg t₁ t₂ | _, _ => .noop
  | 8 => match decT b.unpair.1, decT b.unpair.2 with
         | some t₁, some t₂ => .congExp t₁ t₂ | _, _ => .noop
  | 9 => match decT b.unpair.1.unpair.1, decT b.unpair.1.unpair.2,
               decT b.unpair.2.unpair.1, decT b.unpair.2.unpair.2 with
         | some t₁, some s₁, some t₂, some s₂ => .congAdd t₁ s₁ t₂ s₂ | _, _, _, _ => .noop
  | 10 => match decT b.unpair.1.unpair.1, decT b.unpair.1.unpair.2,
                decT b.unpair.2.unpair.1, decT b.unpair.2.unpair.2 with
          | some t₁, some s₁, some t₂, some s₂ => .congMul t₁ s₁ t₂ s₂ | _, _, _, _ => .noop
  | 11 => match decT b.unpair.1.unpair.1, decT b.unpair.1.unpair.2,
                decT b.unpair.2.unpair.1, decT b.unpair.2.unpair.2 with
          | some t₁, some s₁, some t₂, some s₂ => .congLe t₁ s₁ t₂ s₂ | _, _, _, _ => .noop
  | _ => .noop

lemma enumStep_surj (s : HStep) : ∃ m : ℕ, enumStep m = s := by
  cases s with
  | noop => exact ⟨Nat.pair 12 0, by simp [enumStep]⟩
  | impL φ ψ => exact ⟨Nat.pair 0 (Nat.pair (encF φ) (encF ψ)), by simp [enumStep, decF_encF]⟩
  | impR φ ψ => exact ⟨Nat.pair 1 (Nat.pair (encF φ) (encF ψ)), by simp [enumStep, decF_encF]⟩
  | allL k φ t =>
    exact ⟨Nat.pair 2 (Nat.pair k (Nat.pair (encF φ) (encT t))),
      by simp [enumStep, decF_encF, decT_encT]⟩
  | allR k φ => exact ⟨Nat.pair 3 (Nat.pair k (encF φ)), by simp [enumStep, decF_encF]⟩
  | eqRefl t => exact ⟨Nat.pair 4 (encT t), by simp [enumStep, decT_encT]⟩
  | eqSymm t₁ t₂ =>
    exact ⟨Nat.pair 5 (Nat.pair (encT t₁) (encT t₂)), by simp [enumStep, decT_encT]⟩
  | eqTrans t₁ t₂ t₃ =>
    exact ⟨Nat.pair 6 (Nat.pair (encT t₁) (Nat.pair (encT t₂) (encT t₃))),
      by simp [enumStep, decT_encT]⟩
  | congNeg t₁ t₂ =>
    exact ⟨Nat.pair 7 (Nat.pair (encT t₁) (encT t₂)), by simp [enumStep, decT_encT]⟩
  | congExp t₁ t₂ =>
    exact ⟨Nat.pair 8 (Nat.pair (encT t₁) (encT t₂)), by simp [enumStep, decT_encT]⟩
  | congAdd t₁ s₁ t₂ s₂ =>
    exact ⟨Nat.pair 9 (Nat.pair (Nat.pair (encT t₁) (encT s₁)) (Nat.pair (encT t₂) (encT s₂))),
      by simp [enumStep, decT_encT]⟩
  | congMul t₁ s₁ t₂ s₂ =>
    exact ⟨Nat.pair 10 (Nat.pair (Nat.pair (encT t₁) (encT s₁)) (Nat.pair (encT t₂) (encT s₂))),
      by simp [enumStep, decT_encT]⟩
  | congLe t₁ s₁ t₂ s₂ =>
    exact ⟨Nat.pair 11 (Nat.pair (Nat.pair (encT t₁) (encT s₁)) (Nat.pair (encT t₂) (encT s₂))),
      by simp [enumStep, decT_encT]⟩

lemma exists_step_ge (s : HStep) (N : ℕ) : ∃ n ≥ N, enumStep n.unpair.1 = s := by
  obtain ⟨m, hm⟩ := enumStep_surj s
  refine ⟨Nat.pair m N, Nat.right_le_pair m N, ?_⟩
  simp [hm]

def freshVar (Γ Δ : List OForm) : ℕ :=
  (Γ ++ Δ).foldl (fun acc φ => max acc φ.maxFVar) 0

lemma freshVar_spec (Γ Δ : List OForm) :
    (∀ φ ∈ Γ, φ.hasFVar (freshVar Γ Δ) = false) ∧
    (∀ φ ∈ Δ, φ.hasFVar (freshVar Γ Δ) = false) := by
  have hfold : ∀ (l : List OForm) (init : ℕ),
      init ≤ l.foldl (fun acc φ => max acc φ.maxFVar) init ∧
      ∀ φ ∈ l, φ.maxFVar ≤ l.foldl (fun acc φ => max acc φ.maxFVar) init := by
    intro l
    induction l with
    | nil => intro init; exact ⟨le_rfl, fun _ h => by simp at h⟩
    | cons a l ih =>
      intro init
      obtain ⟨h1, h2⟩ := ih (max init a.maxFVar)
      refine ⟨le_trans (le_max_left _ _) h1, fun φ hφ => ?_⟩
      rcases List.mem_cons.mp hφ with rfl | hφ'
      · exact le_trans (le_max_right _ _) h1
      · exact h2 φ hφ'
  have hall := (hfold (Γ ++ Δ) 0).2
  constructor
  · intro φ hφ
    exact φ.hasFVar_eq_false_of_le (hall φ (List.mem_append_left Δ hφ))
  · intro φ hφ
    exact φ.hasFVar_eq_false_of_le (hall φ (List.mem_append_right Γ hφ))

open scoped Classical in
noncomputable def satStep (s : HStep) (st : List OForm × List OForm) :
    List OForm × List OForm :=
  let Γ := st.1
  let Δ := st.2
  match s with
  | .noop => (Γ, Δ)
  | .impL φ ψ =>
    if OForm.imp φ ψ ∈ Γ then
      if ¬ SeqProv Γ (φ :: Δ) then (Γ, φ :: Δ) else (ψ :: Γ, Δ)
    else (Γ, Δ)
  | .impR φ ψ =>
    if OForm.imp φ ψ ∈ Δ then (φ :: Γ, ψ :: Δ) else (Γ, Δ)
  | .allL k φ t =>
    if OForm.all k φ ∈ Γ ∧ t.noBVar = true then (φ.substB k t :: Γ, Δ) else (Γ, Δ)
  | .allR k φ =>
    if OForm.all k φ ∈ Δ then (Γ, φ.substB k (.fvar (freshVar Γ Δ)) :: Δ) else (Γ, Δ)
  | .eqRefl t =>
    if t.noBVar = true then (.eq t t :: Γ, Δ) else (Γ, Δ)
  | .eqSymm t₁ t₂ =>
    if OForm.eq t₁ t₂ ∈ Γ then (.eq t₂ t₁ :: Γ, Δ) else (Γ, Δ)
  | .eqTrans t₁ t₂ t₃ =>
    if OForm.eq t₁ t₂ ∈ Γ ∧ OForm.eq t₂ t₃ ∈ Γ then (.eq t₁ t₃ :: Γ, Δ) else (Γ, Δ)
  | .congNeg t₁ t₂ =>
    if OForm.eq t₁ t₂ ∈ Γ then (.eq (.neg t₁) (.neg t₂) :: Γ, Δ) else (Γ, Δ)
  | .congExp t₁ t₂ =>
    if OForm.eq t₁ t₂ ∈ Γ then (.eq (.exp t₁) (.exp t₂) :: Γ, Δ) else (Γ, Δ)
  | .congAdd t₁ s₁ t₂ s₂ =>
    if OForm.eq t₁ s₁ ∈ Γ ∧ OForm.eq t₂ s₂ ∈ Γ then
      (.eq (.add t₁ t₂) (.add s₁ s₂) :: Γ, Δ)
    else (Γ, Δ)
  | .congMul t₁ s₁ t₂ s₂ =>
    if OForm.eq t₁ s₁ ∈ Γ ∧ OForm.eq t₂ s₂ ∈ Γ then
      (.eq (.mul t₁ t₂) (.mul s₁ s₂) :: Γ, Δ)
    else (Γ, Δ)
  | .congLe t₁ s₁ t₂ s₂ =>
    if OForm.eq t₁ s₁ ∈ Γ ∧ OForm.eq t₂ s₂ ∈ Γ ∧ OForm.le t₁ t₂ ∈ Γ then
      (.le s₁ s₂ :: Γ, Δ)
    else (Γ, Δ)

open scoped Classical in
lemma satStep_preserves (s : HStep) (st : List OForm × List OForm)
    (hnp : ¬ SeqProv st.1 st.2) :
    ¬ SeqProv (satStep s st).1 (satStep s st).2 := by
  rcases st with ⟨Γ, Δ⟩
  cases s with
  | noop => exact hnp
  | impL φ ψ =>
    simp only [satStep]
    by_cases h1 : OForm.imp φ ψ ∈ Γ
    · by_cases h2 : ¬ SeqProv Γ (φ :: Δ)
      · simp [h1, h2]
      · simp only [h1, h2, ↓reduceIte]
        push Not at h2
        intro h3
        exact hnp (SeqProv.impL h1 h2 h3)
    · simp [h1, hnp]
  | impR φ ψ =>
    simp only [satStep]
    split_ifs with h1
    · intro h2; exact hnp (SeqProv.impR h1 h2)
    · exact hnp
  | allL k φ t =>
    simp only [satStep]
    split_ifs with h1
    · intro h2; exact hnp (SeqProv.allL h1.1 h1.2 h2)
    · exact hnp
  | allR k φ =>
    simp only [satStep]
    split_ifs with h1
    · intro h2
      obtain ⟨hf1, hf2⟩ := freshVar_spec Γ Δ
      exact hnp (SeqProv.allR h1 hf1 hf2 h2)
    · exact hnp
  | eqRefl t =>
    simp only [satStep]
    split_ifs with h1
    · intro h2; exact hnp (SeqProv.eqRefl h1 h2)
    · exact hnp
  | eqSymm t₁ t₂ =>
    simp only [satStep]
    split_ifs with h1
    · intro h2; exact hnp (SeqProv.eqSymm h1 h2)
    · exact hnp
  | eqTrans t₁ t₂ t₃ =>
    simp only [satStep]
    split_ifs with h1
    · intro h2; exact hnp (SeqProv.eqTrans h1.1 h1.2 h2)
    · exact hnp
  | congNeg t₁ t₂ =>
    simp only [satStep]
    split_ifs with h1
    · intro h2; exact hnp (SeqProv.congNeg h1 h2)
    · exact hnp
  | congExp t₁ t₂ =>
    simp only [satStep]
    split_ifs with h1
    · intro h2; exact hnp (SeqProv.congExp h1 h2)
    · exact hnp
  | congAdd t₁ s₁ t₂ s₂ =>
    simp only [satStep]
    split_ifs with h1
    · intro h2; exact hnp (SeqProv.congAdd h1.1 h1.2 h2)
    · exact hnp
  | congMul t₁ s₁ t₂ s₂ =>
    simp only [satStep]
    split_ifs with h1
    · intro h2; exact hnp (SeqProv.congMul h1.1 h1.2 h2)
    · exact hnp
  | congLe t₁ s₁ t₂ s₂ =>
    simp only [satStep]
    split_ifs with h1
    · intro h2; exact hnp (SeqProv.congLe h1.1 h1.2.1 h1.2.2 h2)
    · exact hnp

open scoped Classical in
lemma satStep_mono (s : HStep) (st : List OForm × List OForm) :
    (∀ φ ∈ st.1, φ ∈ (satStep s st).1) ∧ (∀ φ ∈ st.2, φ ∈ (satStep s st).2) := by
  rcases st with ⟨Γ, Δ⟩
  cases s <;> simp only [satStep] <;> repeat split_ifs
  all_goals exact ⟨fun _ h => by simp [h], fun _ h => by simp [h]⟩

open scoped Classical in
lemma satStep_closed (s : HStep) (st : List OForm × List OForm)
    (hc1 : ∀ φ ∈ st.1, φ.closedAt []) (hc2 : ∀ φ ∈ st.2, φ.closedAt []) :
    (∀ φ ∈ (satStep s st).1, φ.closedAt []) ∧ (∀ φ ∈ (satStep s st).2, φ.closedAt []) := by
  rcases st with ⟨Γ, Δ⟩
  dsimp only at hc1 hc2 ⊢
  cases s with
  | noop => exact ⟨hc1, hc2⟩
  | impL φ ψ =>
    simp only [satStep]
    by_cases h1 : OForm.imp φ ψ ∈ Γ
    · by_cases h2 : ¬ SeqProv Γ (φ :: Δ)
      · simp only [h1, h2, ↓reduceIte]
        refine ⟨hc1, fun χ hχ => ?_⟩
        rcases List.mem_cons.mp hχ with rfl | hχ'
        · exact (hc1 _ h1).1
        · exact hc2 _ hχ'
      · simp only [h1, h2, ↓reduceIte]
        refine ⟨fun χ hχ => ?_, hc2⟩
        rcases List.mem_cons.mp hχ with rfl | hχ'
        · exact (hc1 _ h1).2
        · exact hc1 _ hχ'
    · simp only [h1, ↓reduceIte]; exact ⟨hc1, hc2⟩
  | impR φ ψ =>
    simp only [satStep]
    split_ifs with h1
    · refine ⟨fun χ hχ => ?_, fun χ hχ => ?_⟩
      · rcases List.mem_cons.mp hχ with rfl | hχ'
        · exact (hc2 _ h1).1
        · exact hc1 _ hχ'
      · rcases List.mem_cons.mp hχ with rfl | hχ'
        · exact (hc2 _ h1).2
        · exact hc2 _ hχ'
    · exact ⟨hc1, hc2⟩
  | allL k φ t =>
    simp only [satStep]
    split_ifs with h1
    · refine ⟨fun χ hχ => ?_, hc2⟩
      rcases List.mem_cons.mp hχ with rfl | hχ'
      · exact OForm.closedAt_substB (hc1 _ h1.1) h1.2
      · exact hc1 _ hχ'
    · exact ⟨hc1, hc2⟩
  | allR k φ =>
    simp only [satStep]
    split_ifs with h1
    · refine ⟨hc1, fun χ hχ => ?_⟩
      rcases List.mem_cons.mp hχ with rfl | hχ'
      · exact OForm.closedAt_substB (hc2 _ h1) rfl
      · exact hc2 _ hχ'
    · exact ⟨hc1, hc2⟩
  | eqRefl t =>
    simp only [satStep]
    split_ifs with h1
    · refine ⟨fun χ hχ => ?_, hc2⟩
      rcases List.mem_cons.mp hχ with rfl | hχ'
      · have ht := (OTerm.bvarsSub_nil_iff t).mpr h1
        exact ⟨ht, ht⟩
      · exact hc1 _ hχ'
    · exact ⟨hc1, hc2⟩
  | eqSymm t₁ t₂ =>
    simp only [satStep]
    split_ifs with h1
    · refine ⟨fun χ hχ => ?_, hc2⟩
      rcases List.mem_cons.mp hχ with rfl | hχ'
      · exact ⟨(hc1 _ h1).2, (hc1 _ h1).1⟩
      · exact hc1 _ hχ'
    · exact ⟨hc1, hc2⟩
  | eqTrans t₁ t₂ t₃ =>
    simp only [satStep]
    split_ifs with h1
    · refine ⟨fun χ hχ => ?_, hc2⟩
      rcases List.mem_cons.mp hχ with rfl | hχ'
      · exact ⟨(hc1 _ h1.1).1, (hc1 _ h1.2).2⟩
      · exact hc1 _ hχ'
    · exact ⟨hc1, hc2⟩
  | congNeg t₁ t₂ =>
    simp only [satStep]
    split_ifs with h1
    · refine ⟨fun χ hχ => ?_, hc2⟩
      rcases List.mem_cons.mp hχ with rfl | hχ'
      · exact ⟨(hc1 _ h1).1, (hc1 _ h1).2⟩
      · exact hc1 _ hχ'
    · exact ⟨hc1, hc2⟩
  | congExp t₁ t₂ =>
    simp only [satStep]
    split_ifs with h1
    · refine ⟨fun χ hχ => ?_, hc2⟩
      rcases List.mem_cons.mp hχ with rfl | hχ'
      · exact ⟨(hc1 _ h1).1, (hc1 _ h1).2⟩
      · exact hc1 _ hχ'
    · exact ⟨hc1, hc2⟩
  | congAdd t₁ s₁ t₂ s₂ =>
    simp only [satStep]
    split_ifs with h1
    · refine ⟨fun χ hχ => ?_, hc2⟩
      rcases List.mem_cons.mp hχ with rfl | hχ'
      · exact ⟨⟨(hc1 _ h1.1).1, (hc1 _ h1.2).1⟩, ⟨(hc1 _ h1.1).2, (hc1 _ h1.2).2⟩⟩
      · exact hc1 _ hχ'
    · exact ⟨hc1, hc2⟩
  | congMul t₁ s₁ t₂ s₂ =>
    simp only [satStep]
    split_ifs with h1
    · refine ⟨fun χ hχ => ?_, hc2⟩
      rcases List.mem_cons.mp hχ with rfl | hχ'
      · exact ⟨⟨(hc1 _ h1.1).1, (hc1 _ h1.2).1⟩, ⟨(hc1 _ h1.1).2, (hc1 _ h1.2).2⟩⟩
      · exact hc1 _ hχ'
    · exact ⟨hc1, hc2⟩
  | congLe t₁ s₁ t₂ s₂ =>
    simp only [satStep]
    split_ifs with h1
    · refine ⟨fun χ hχ => ?_, hc2⟩
      rcases List.mem_cons.mp hχ with rfl | hχ'
      · exact ⟨(hc1 _ h1.1).2, (hc1 _ h1.2.1).2⟩
      · exact hc1 _ hχ'
    · exact ⟨hc1, hc2⟩

noncomputable def satChain (Γ₀ Δ₀ : List OForm) : ℕ → List OForm × List OForm
  | 0 => (Γ₀, Δ₀)
  | n + 1 => satStep (enumStep n.unpair.1) (satChain Γ₀ Δ₀ n)

lemma satChain_mono (Γ₀ Δ₀ : List OForm) {i j : ℕ} (hij : i ≤ j) :
    (∀ φ ∈ (satChain Γ₀ Δ₀ i).1, φ ∈ (satChain Γ₀ Δ₀ j).1) ∧
    (∀ φ ∈ (satChain Γ₀ Δ₀ i).2, φ ∈ (satChain Γ₀ Δ₀ j).2) := by
  induction hij with
  | refl => exact ⟨fun _ h => h, fun _ h => h⟩
  | @step m _ ih =>
    obtain ⟨h1, h2⟩ := satStep_mono (enumStep m.unpair.1) (satChain Γ₀ Δ₀ m)
    exact ⟨fun φ h => h1 φ (ih.1 φ h), fun φ h => h2 φ (ih.2 φ h)⟩

lemma satChain_not_prov {Γ₀ Δ₀ : List OForm} (hnp : ¬ SeqProv Γ₀ Δ₀) (n : ℕ) :
    ¬ SeqProv (satChain Γ₀ Δ₀ n).1 (satChain Γ₀ Δ₀ n).2 := by
  induction n with
  | zero => exact hnp
  | succ n ih => exact satStep_preserves _ _ ih

lemma satChain_closed {Γ₀ Δ₀ : List OForm}
    (hc1 : ∀ φ ∈ Γ₀, φ.closedAt []) (hc2 : ∀ φ ∈ Δ₀, φ.closedAt []) (n : ℕ) :
    (∀ φ ∈ (satChain Γ₀ Δ₀ n).1, φ.closedAt []) ∧
    (∀ φ ∈ (satChain Γ₀ Δ₀ n).2, φ.closedAt []) := by
  induction n with
  | zero => exact ⟨hc1, hc2⟩
  | succ n ih => exact satStep_closed _ _ ih.1 ih.2

abbrev ClosedTerm := {t : OTerm // t.noBVar = true}

open scoped Classical in
theorem SeqProv.complete {Γ₀ Δ₀ : List OForm}
    (hc1 : ∀ φ ∈ Γ₀, φ.closedAt []) (hc2 : ∀ φ ∈ Δ₀, φ.closedAt [])
    (hnp : ¬ SeqProv Γ₀ Δ₀) :
    ∃ (M : Type) (_ : Nonempty M) (_ : L.Structure M) (ρ σ : ℕ → M),
      (∀ φ ∈ Γ₀, φ.Realize M ρ σ) ∧ (∀ ψ ∈ Δ₀, ¬ ψ.Realize M ρ σ) := by
  let Γinf : Set OForm := {φ | ∃ n, φ ∈ (satChain Γ₀ Δ₀ n).1}
  let Δinf : Set OForm := {φ | ∃ n, φ ∈ (satChain Γ₀ Δ₀ n).2}
  have hdisj : ∀ φ, φ ∈ Γinf → φ ∈ Δinf → False := by
    rintro φ ⟨i, hi⟩ ⟨j, hj⟩
    exact satChain_not_prov hnp (max i j)
      (SeqProv.ax ((satChain_mono Γ₀ Δ₀ (le_max_left i j)).1 φ hi)
                  ((satChain_mono Γ₀ Δ₀ (le_max_right i j)).2 φ hj))
  have hbot : OForm.bot ∉ Γinf := by
    rintro ⟨i, hi⟩
    exact satChain_not_prov hnp i (SeqProv.botL hi)
  have hrefl : ∀ t : ClosedTerm, OForm.eq t.1 t.1 ∈ Γinf := by
    intro t
    obtain ⟨n, -, hn⟩ := exists_step_ge (.eqRefl t.1) 0
    refine ⟨n + 1, ?_⟩
    simp [satChain, hn, satStep, t.2]
  have hsymm : ∀ t₁ t₂ : OTerm, OForm.eq t₁ t₂ ∈ Γinf → OForm.eq t₂ t₁ ∈ Γinf := by
    rintro t₁ t₂ ⟨i, hi⟩
    obtain ⟨n, hni, hn⟩ := exists_step_ge (.eqSymm t₁ t₂) i
    refine ⟨n + 1, ?_⟩
    have hm := (satChain_mono Γ₀ Δ₀ hni).1 _ hi
    simp [satChain, hn, satStep, hm]
  have htrans : ∀ t₁ t₂ t₃ : OTerm, OForm.eq t₁ t₂ ∈ Γinf → OForm.eq t₂ t₃ ∈ Γinf →
      OForm.eq t₁ t₃ ∈ Γinf := by
    rintro t₁ t₂ t₃ ⟨i, hi⟩ ⟨j, hj⟩
    obtain ⟨n, hni, hn⟩ := exists_step_ge (.eqTrans t₁ t₂ t₃) (max i j)
    refine ⟨n + 1, ?_⟩
    have hm1 := (satChain_mono Γ₀ Δ₀ (le_trans (le_max_left i j) hni)).1 _ hi
    have hm2 := (satChain_mono Γ₀ Δ₀ (le_trans (le_max_right i j) hni)).1 _ hj
    simp [satChain, hn, satStep, hm1, hm2]
  have hcongNeg : ∀ t₁ t₂ : OTerm, OForm.eq t₁ t₂ ∈ Γinf →
      OForm.eq (.neg t₁) (.neg t₂) ∈ Γinf := by
    rintro t₁ t₂ ⟨i, hi⟩
    obtain ⟨n, hni, hn⟩ := exists_step_ge (.congNeg t₁ t₂) i
    refine ⟨n + 1, ?_⟩
    have hm := (satChain_mono Γ₀ Δ₀ hni).1 _ hi
    simp [satChain, hn, satStep, hm]
  have hcongExp : ∀ t₁ t₂ : OTerm, OForm.eq t₁ t₂ ∈ Γinf →
      OForm.eq (.exp t₁) (.exp t₂) ∈ Γinf := by
    rintro t₁ t₂ ⟨i, hi⟩
    obtain ⟨n, hni, hn⟩ := exists_step_ge (.congExp t₁ t₂) i
    refine ⟨n + 1, ?_⟩
    have hm := (satChain_mono Γ₀ Δ₀ hni).1 _ hi
    simp [satChain, hn, satStep, hm]
  have hcongAdd : ∀ t₁ s₁ t₂ s₂ : OTerm, OForm.eq t₁ s₁ ∈ Γinf → OForm.eq t₂ s₂ ∈ Γinf →
      OForm.eq (.add t₁ t₂) (.add s₁ s₂) ∈ Γinf := by
    rintro t₁ s₁ t₂ s₂ ⟨i, hi⟩ ⟨j, hj⟩
    obtain ⟨n, hni, hn⟩ := exists_step_ge (.congAdd t₁ s₁ t₂ s₂) (max i j)
    refine ⟨n + 1, ?_⟩
    have hm1 := (satChain_mono Γ₀ Δ₀ (le_trans (le_max_left i j) hni)).1 _ hi
    have hm2 := (satChain_mono Γ₀ Δ₀ (le_trans (le_max_right i j) hni)).1 _ hj
    simp [satChain, hn, satStep, hm1, hm2]
  have hcongMul : ∀ t₁ s₁ t₂ s₂ : OTerm, OForm.eq t₁ s₁ ∈ Γinf → OForm.eq t₂ s₂ ∈ Γinf →
      OForm.eq (.mul t₁ t₂) (.mul s₁ s₂) ∈ Γinf := by
    rintro t₁ s₁ t₂ s₂ ⟨i, hi⟩ ⟨j, hj⟩
    obtain ⟨n, hni, hn⟩ := exists_step_ge (.congMul t₁ s₁ t₂ s₂) (max i j)
    refine ⟨n + 1, ?_⟩
    have hm1 := (satChain_mono Γ₀ Δ₀ (le_trans (le_max_left i j) hni)).1 _ hi
    have hm2 := (satChain_mono Γ₀ Δ₀ (le_trans (le_max_right i j) hni)).1 _ hj
    simp [satChain, hn, satStep, hm1, hm2]
  have hcongLe : ∀ t₁ s₁ t₂ s₂ : OTerm, OForm.eq t₁ s₁ ∈ Γinf → OForm.eq t₂ s₂ ∈ Γinf →
      OForm.le t₁ t₂ ∈ Γinf → OForm.le s₁ s₂ ∈ Γinf := by
    rintro t₁ s₁ t₂ s₂ ⟨i, hi⟩ ⟨j, hj⟩ ⟨l, hl⟩
    obtain ⟨n, hni, hn⟩ := exists_step_ge (.congLe t₁ s₁ t₂ s₂) (max (max i j) l)
    refine ⟨n + 1, ?_⟩
    have hm1 := (satChain_mono Γ₀ Δ₀ (le_trans (le_trans (le_max_left i j) (le_max_left _ l)) hni)).1 _ hi
    have hm2 := (satChain_mono Γ₀ Δ₀ (le_trans (le_trans (le_max_right i j) (le_max_left _ l)) hni)).1 _ hj
    have hm3 := (satChain_mono Γ₀ Δ₀ (le_trans (le_max_right _ l) hni)).1 _ hl
    simp [satChain, hn, satStep, hm1, hm2, hm3]
  let setoid : Setoid ClosedTerm :=
    { r := fun a b => OForm.eq a.1 b.1 ∈ Γinf
      iseqv :=
        { refl := hrefl
          symm := fun h => hsymm _ _ h
          trans := fun h1 h2 => htrans _ _ _ h1 h2 } }
  let : Setoid ClosedTerm := setoid
  let M : Type := Quotient setoid
  let : Nonempty M := ⟨⟦⟨.zero, rfl⟩⟧⟩
  let strM : L.Structure M :=
    { funMap := fun {n} f v =>
        match n, f with
        | _, Sum.inl ringFunc.zero => ⟦⟨.zero, rfl⟩⟧
        | _, Sum.inl ringFunc.one => ⟦⟨.one, rfl⟩⟧
        | _, Sum.inl ringFunc.neg =>
          Quotient.lift (fun t : ClosedTerm => (⟦⟨.neg t.1, t.2⟩⟧ : M))
            (fun a b hab => Quotient.sound (hcongNeg a.1 b.1 hab)) (v 0)
        | _, Sum.inr (Sum.inl expFunc.exp) =>
          Quotient.lift (fun t : ClosedTerm => (⟦⟨.exp t.1, t.2⟩⟧ : M))
            (fun a b hab => Quotient.sound (hcongExp a.1 b.1 hab)) (v 0)
        | _, Sum.inl ringFunc.add =>
          Quotient.lift₂ (fun a b : ClosedTerm =>
            (⟦⟨.add a.1 b.1, Bool.and_eq_true _ _ |>.mpr ⟨a.2, b.2⟩⟩⟧ : M))
            (fun a₁ b₁ a₂ b₂ ha hb => Quotient.sound (hcongAdd a₁.1 a₂.1 b₁.1 b₂.1 ha hb))
            (v 0) (v 1)
        | _, Sum.inl ringFunc.mul =>
          Quotient.lift₂ (fun a b : ClosedTerm =>
            (⟦⟨.mul a.1 b.1, Bool.and_eq_true _ _ |>.mpr ⟨a.2, b.2⟩⟩⟧ : M))
            (fun a₁ b₁ a₂ b₂ ha hb => Quotient.sound (hcongMul a₁.1 a₂.1 b₁.1 b₂.1 ha hb))
            (v 0) (v 1)
        | _, Sum.inr (Sum.inr r) => Empty.elim r
      RelMap := fun {n} r v =>
        match n, r with
        | _, Sum.inl r => Empty.elim r
        | _, Sum.inr (Sum.inl r) => Empty.elim r
        | _, Sum.inr (Sum.inr r) =>
          match r with
          | orderRel.le =>
            Quotient.lift₂ (fun a b : ClosedTerm => OForm.le a.1 b.1 ∈ Γinf)
              (fun a₁ b₁ a₂ b₂ ha hb => propext
                ⟨fun h => hcongLe a₁.1 a₂.1 b₁.1 b₂.1 ha hb h,
                 fun h => hcongLe a₂.1 a₁.1 b₂.1 b₁.1 (hsymm _ _ ha) (hsymm _ _ hb) h⟩)
              (v 0) (v 1) }
  let ρ : ℕ → M := fun v => ⟦⟨.fvar v, rfl⟩⟧
  let σ : ℕ → M := fun _ => ⟦⟨.zero, rfl⟩⟧
  have heval : ∀ (t : ClosedTerm), t.1.eval M ρ σ = ⟦t⟧ := by
    rintro ⟨t, ht⟩
    induction t with
    | fvar v => rfl
    | bvar _ => simp [OTerm.noBVar] at ht
    | zero => rfl
    | one => rfl
    | neg t ih =>
      change Structure.funMap (L := L) fNeg ![t.eval M ρ σ] = ⟦⟨.neg t, ht⟩⟧
      rw [ih ht]; rfl
    | exp t ih =>
      change Structure.funMap (L := L) fExp ![t.eval M ρ σ] = ⟦⟨.exp t, ht⟩⟧
      rw [ih ht]; rfl
    | add t₁ t₂ ih₁ ih₂ =>
      simp only [OTerm.noBVar, Bool.and_eq_true] at ht
      change Structure.funMap (L := L) fAdd ![t₁.eval M ρ σ, t₂.eval M ρ σ] = _
      rw [ih₁ ht.1, ih₂ ht.2]; rfl
    | mul t₁ t₂ ih₁ ih₂ =>
      simp only [OTerm.noBVar, Bool.and_eq_true] at ht
      change Structure.funMap (L := L) fMul ![t₁.eval M ρ σ, t₂.eval M ρ σ] = _
      rw [ih₁ ht.1, ih₂ ht.2]; rfl
  have himpL : ∀ φ ψ, OForm.imp φ ψ ∈ Γinf → φ ∈ Δinf ∨ ψ ∈ Γinf := by
    rintro φ ψ ⟨i, hi⟩
    obtain ⟨n, hni, hn⟩ := exists_step_ge (.impL φ ψ) i
    have hm := (satChain_mono Γ₀ Δ₀ hni).1 _ hi
    by_cases hbr : ¬ SeqProv (satChain Γ₀ Δ₀ n).1 (φ :: (satChain Γ₀ Δ₀ n).2)
    · left; refine ⟨n + 1, ?_⟩
      change φ ∈ (satStep (enumStep n.unpair.1) (satChain Γ₀ Δ₀ n)).2
      rw [hn]; simp [satStep, hm, hbr]
    · right; refine ⟨n + 1, ?_⟩
      change ψ ∈ (satStep (enumStep n.unpair.1) (satChain Γ₀ Δ₀ n)).1
      rw [hn]; simp [satStep, hm, hbr]
  have himpR : ∀ φ ψ, OForm.imp φ ψ ∈ Δinf → φ ∈ Γinf ∧ ψ ∈ Δinf := by
    rintro φ ψ ⟨i, hi⟩
    obtain ⟨n, hni, hn⟩ := exists_step_ge (.impR φ ψ) i
    have hm := (satChain_mono Γ₀ Δ₀ hni).2 _ hi
    exact ⟨⟨n + 1, by simp [satChain, hn, satStep, hm]⟩,
           ⟨n + 1, by simp [satChain, hn, satStep, hm]⟩⟩
  have hallL : ∀ k φ (t : ClosedTerm), OForm.all k φ ∈ Γinf → φ.substB k t.1 ∈ Γinf := by
    rintro k φ t ⟨i, hi⟩
    obtain ⟨n, hni, hn⟩ := exists_step_ge (.allL k φ t.1) i
    have hm := (satChain_mono Γ₀ Δ₀ hni).1 _ hi
    exact ⟨n + 1, by simp [satChain, hn, satStep, hm, t.2]⟩
  have hallR : ∀ k φ, OForm.all k φ ∈ Δinf → ∃ v : ℕ, φ.substB k (.fvar v) ∈ Δinf := by
    rintro k φ ⟨i, hi⟩
    obtain ⟨n, hni, hn⟩ := exists_step_ge (.allR k φ) i
    have hm := (satChain_mono Γ₀ Δ₀ hni).2 _ hi
    exact ⟨freshVar (satChain Γ₀ Δ₀ n).1 (satChain Γ₀ Δ₀ n).2,
      ⟨n + 1, by simp [satChain, hn, satStep, hm]⟩⟩
  have htruth : ∀ (sz : ℕ) (φ : OForm), φ.size = sz → φ.closedAt [] →
      (φ ∈ Γinf → φ.Realize M ρ σ) ∧ (φ ∈ Δinf → ¬ φ.Realize M ρ σ) := by
    intro sz
    induction sz using Nat.strong_induction_on with
    | ind sz ih =>
      intro φ hsz hcl
      cases φ with
      | bot =>
        exact ⟨fun h => False.elim (hbot h), fun _ h => h⟩
      | eq t₁ t₂ =>
        have ht₁ : t₁.noBVar = true := (OTerm.bvarsSub_nil_iff t₁).mp hcl.1
        have ht₂ : t₂.noBVar = true := (OTerm.bvarsSub_nil_iff t₂).mp hcl.2
        constructor
        · intro h
          simp only [OForm.Realize, heval ⟨t₁, ht₁⟩, heval ⟨t₂, ht₂⟩]
          exact Quotient.sound h
        · intro h heq
          simp only [OForm.Realize, heval ⟨t₁, ht₁⟩, heval ⟨t₂, ht₂⟩] at heq
          exact hdisj _ (Quotient.exact heq) h
      | le t₁ t₂ =>
        have ht₁ : t₁.noBVar = true := (OTerm.bvarsSub_nil_iff t₁).mp hcl.1
        have ht₂ : t₂.noBVar = true := (OTerm.bvarsSub_nil_iff t₂).mp hcl.2
        constructor
        · intro h
          change Structure.RelMap (L := L) rLe ![t₁.eval M ρ σ, t₂.eval M ρ σ]
          rw [heval ⟨t₁, ht₁⟩, heval ⟨t₂, ht₂⟩]
          exact h
        · intro h hle
          change Structure.RelMap (L := L) rLe ![t₁.eval M ρ σ, t₂.eval M ρ σ] at hle
          rw [heval ⟨t₁, ht₁⟩, heval ⟨t₂, ht₂⟩] at hle
          exact hdisj _ hle h
      | imp φ₁ φ₂ =>
        have h1 := ih φ₁.size (by simp [OForm.size] at hsz; omega) φ₁ rfl hcl.1
        have h2 := ih φ₂.size (by simp [OForm.size] at hsz; omega) φ₂ rfl hcl.2
        constructor
        · intro h hφ₁
          rcases himpL φ₁ φ₂ h with hL | hR
          · exact False.elim (h1.2 hL hφ₁)
          · exact h2.1 hR
        · intro h himp
          obtain ⟨hL, hR⟩ := himpR φ₁ φ₂ h
          exact h2.2 hR (himp (h1.1 hL))
      | all k φ₁ =>
        constructor
        · intro h x
          refine Quotient.inductionOn x fun t => ?_
          have hsub := hallL k φ₁ t h
          have hsz' : (φ₁.substB k t.1).size < sz := by
            rw [OForm.size_substB]; simp [OForm.size] at hsz; omega
          have hcl' : (φ₁.substB k t.1).closedAt [] := OForm.closedAt_substB hcl t.2
          have hR := (ih _ hsz' _ rfl hcl').1 hsub
          have hR' := (OForm.realize_substB ρ σ t.2).mp hR
          rwa [heval t] at hR'
        · intro h hall
          obtain ⟨v, hv⟩ := hallR k φ₁ h
          have hsz' : (φ₁.substB k (.fvar v)).size < sz := by
            rw [OForm.size_substB]; simp [OForm.size] at hsz; omega
          have hcl' : (φ₁.substB k (.fvar v)).closedAt [] := OForm.closedAt_substB hcl rfl
          have hR := (ih _ hsz' _ rfl hcl').2 hv
          apply hR
          exact (OForm.realize_substB ρ σ rfl).mpr (hall ⟦⟨.fvar v, rfl⟩⟧)
  refine ⟨M, inferInstance, strM, ρ, σ, ?_, ?_⟩
  · intro φ hφ
    exact (htruth φ.size φ rfl (hc1 φ hφ)).1 ⟨0, hφ⟩
  · intro ψ hψ
    exact (htruth ψ.size ψ rfl (hc2 ψ hψ)).2 ⟨0, hψ⟩

lemma models_iff_exists_seqProv (T : L.Theory) (φ : L.Sentence) :
    T ⊨ᵇ φ ↔ ∃ Γ : List L.Sentence, (∀ ψ ∈ Γ, ψ ∈ T) ∧ SeqProv (Γ.map fromBF) [fromBF φ] := by
  classical
  constructor
  · intro hmod
    rw [Theory.models_iff_not_satisfiable, Theory.isSatisfiable_iff_isFinitelySatisfiable] at hmod
    unfold Theory.IsFinitelySatisfiable at hmod
    push Not at hmod
    obtain ⟨T0, hT0sub, hunsat⟩ := hmod
    set Γ : List L.Sentence := (T0.erase φ.not).toList
    have hΓT : ∀ ψ ∈ Γ, ψ ∈ T := by
      intro ψ hψ
      have h1 := Finset.mem_erase.mp (Finset.mem_toList.mp hψ)
      have h2 := hT0sub h1.2
      rcases h2 with hT | hneg
      · exact hT
      · exact False.elim (h1.1 (Set.mem_singleton_iff.mp hneg))
    refine ⟨Γ, hΓT, ?_⟩
    by_contra hnp
    have hc1 : ∀ χ ∈ Γ.map fromBF, χ.closedAt [] := by
      intro χ hχ
      obtain ⟨ψ, -, rfl⟩ := List.mem_map.mp hχ
      exact OForm.closedAt_range_of_isBounded (fromBF_isBounded ψ)
    have hc2 : ∀ χ ∈ [fromBF φ], χ.closedAt [] := by
      intro χ hχ
      rcases List.mem_singleton.mp hχ with rfl
      exact OForm.closedAt_range_of_isBounded (fromBF_isBounded φ)
    obtain ⟨M, _, _, ρ, σ, hMΓ, hMφ⟩ := SeqProv.complete hc1 hc2 hnp
    have hMT0 : M ⊨ (T0 : L.Theory) := by
      refine ⟨fun ψ hψ => ?_⟩
      by_cases heq : ψ = φ.not
      · subst heq
        rw [Sentence.realize_not]
        intro hφM
        exact hMφ (fromBF φ) (List.mem_singleton_self _) ((fromSent_realize ρ σ φ).mpr hφM)
      · have hψΓ : ψ ∈ Γ := Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨heq, hψ⟩)
        exact (fromSent_realize ρ σ ψ).mp (hMΓ (fromBF ψ) (List.mem_map_of_mem hψΓ))
    exact hunsat (Theory.Model.isSatisfiable M)
  · rintro ⟨Γ, hΓT, hprov⟩
    rw [Theory.models_sentence_iff]
    intro M
    let ρ : ℕ → M := fun _ => Classical.arbitrary M
    let σ : ℕ → M := fun _ => Classical.arbitrary M
    have hMΓ : ∀ χ ∈ Γ.map fromBF, χ.Realize M ρ σ := by
      intro χ hχ
      obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hχ
      exact (fromSent_realize ρ σ ψ).mpr (Theory.realize_sentence_of_mem T (hΓT ψ hψ))
    obtain ⟨χ, hχ, hχR⟩ := hprov.sound M ρ σ hMΓ
    rcases List.mem_singleton.mp hχ with rfl
    exact (fromSent_realize ρ σ φ).mp hχR

end OMA.TarskiH3
end
