import Mathlib

/- Extend a family with distinct binary sums. A collision after adjoining x
would express x as the difference of two old sums. -/
namespace SignedBasis
open Finset
variable {X T I : Type} [Fintype I] (φ : X → T → ℤ) (v : I → X)

def encode (a : I → Bool) (t : T) := ∑ i, if a i then φ (v i) t else 0

def covers (x : X) : Prop := ∃ c : I → ℤ, (∀ i, |c i| ≤ 1) ∧
    ∀ t, φ x t = ∑ i, φ (v i) t * c i

lemma diff (x : X) (a b : I → Bool)
    (h : ∀ t, φ x t + encode φ v a t = encode φ v b t) : covers φ v x := by
  refine ⟨fun i => (if b i then 1 else 0) - (if a i then 1 else 0),
    fun i => by dsimp only; split_ifs <;> norm_num,fun t => ?_⟩
  rw [eq_sub_of_add_eq (h t)]
  unfold encode
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  dsimp only
  split_ifs <;> ring

lemma extend (inj : Function.Injective (encode φ v)) (x : X) (bad : ¬ covers φ v x) :
    Function.Injective (encode φ (fun i : Option I => i.elim x v)) := by
  intro a b e
  have eq (t) : (if a none then φ x t else 0) + encode φ v (a ∘ some) t =
      (if b none then φ x t else 0) + encode φ v (b ∘ some) t := by
    simpa only [encode,Fintype.sum_option,Option.elim_none,Option.elim_some,
      Function.comp_apply] using congrFun e t
  have en : a none = b none := by
    cases h : a none <;> cases k : b none
    · rfl
    · exact (bad (diff φ v x (b ∘ some) (a ∘ some) (fun t => by simpa [h,k] using (eq t).symm))).elim
    · exact (bad (diff φ v x (a ∘ some) (b ∘ some) (fun t => by simpa [h,k] using eq t))).elim
    · rfl
  have eu : a ∘ some = b ∘ some := inj (funext fun t => by
    have l := eq t
    rw [en] at l
    exact add_left_cancel l)
  funext u
  cases u with
  | none => exact en
  | some i => exact congrFun eu i

end SignedBasis

open SignedBasis Finset in
theorem Conjectures.Bsd.ClosureSignedFamilyAddspan : (by classical exact ∀ {X T : Type} [Fintype X] [Fintype T] (φ : X → T → ℤ) {b d : ℕ}, (∀ x t, |φ x t| ≤ 2^b) → (b+d+2) * Fintype.card T ≤ 2^d → ∃ (I : Type) (_ : Fintype I) (rep : I → X), Fintype.card I ≤ 2^d ∧ ∀ x, ∃ c : I → ℤ, (∀ i, |c i| ≤ 1) ∧ ∀ t, φ x t = Finset.univ.sum (fun i => φ (rep i) t * c i)) := by
  intro X T _ _ φ b d size small
  classical
  by_contra bad
  have fam (n : ℕ) (hn : n ≤ 2^d) : ∃ (I : Type) (_ : Fintype I) (r : I → X),
      Fintype.card I = n ∧ Function.Injective (encode φ r) := by
    induction n with
    | zero =>
      exact ⟨Empty,inferInstance,Empty.elim,by simp,fun _ _ _ => Subsingleton.elim _ _⟩
    | succ m ih =>
      obtain ⟨I,hi,v,l,h⟩ := ih (by omega)
      have ex : ∃ x, ¬covers φ v x := by
        by_contra! e
        exact bad ⟨I,hi,v,by omega,e⟩
      obtain ⟨x,hx⟩ := ex
      exact ⟨Option I,inferInstance,fun o => o.elim x v,
        by rw [Fintype.card_option,l],extend φ v h x hx⟩
  obtain ⟨I,hi,v,l,h⟩ := fam _ le_rfl
  let M : ℤ := 2^(b+d)
  let W := Icc (-M) M
  have bound (u : I → Bool) (t : T) : encode φ v u t ∈ W := by
    rw [show W = Icc (-M) M from rfl,mem_Icc,← abs_le]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i : I, (2:ℤ)^b := by
        apply sum_le_sum
        intro i _
        split
        · exact size _ _
        · simp
      _ = M := by
        rw [sum_const,card_univ,l,nsmul_eq_mul]
        dsimp [M]
        push_cast
        ring
  let g : (I → Bool) → T → W := fun u t => ⟨_,bound u t⟩
  have gi : Function.Injective g := fun a c e => h (funext fun t =>
    congrArg Subtype.val (congrFun e t))
  have dim := Fintype.card_le_of_injective g gi
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_bool,l,Fintype.card_coe] at dim
  have strict : W.card < 2^(b+d+2) := by
    have pos : 0 < (2:ℤ)^(b+d) := by positivity
    simp only [W,M,Int.card_Icc]
    rw [Int.toNat_lt (by omega)]
    push_cast
    rw [pow_add _ (b+d) 2]
    linarith [show (1:ℤ) ≤ 2^(b+d) by exact one_le_pow₀ (by decide)]
  by_cases e : Fintype.card T = 0
  · rw [e,pow_zero] at dim
    exact (not_lt.mpr dim) (one_lt_pow₀ (by decide) (by positivity))
  exact (not_lt.mpr dim) ((Nat.pow_lt_pow_left strict e).trans_le (by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) small))
