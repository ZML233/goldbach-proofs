import Mathlib
namespace PencilDescent
open Module Finset
variable {X : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
variable {m : ℕ}

def H (U : Submodule ℝ X) (f : X →ₗ[ℝ] X) : Submodule ℝ U :=
  U.comap (f.comp U.subtype)

lemma heq (U : Submodule ℝ X) (f : X →ₗ[ℝ] X) (v : U) :
    v ∈ H U f ↔ f v ∈ U := Iff.rfl

noncomputable def loss (U : Submodule ℝ X) (f : X →ₗ[ℝ] X) : ℝ :=
  let R := LinearMap.range (f.comp U.subtype)
  (finrank ℝ R : ℝ) - finrank ℝ (R ⊓ U : Submodule ℝ X)

lemma loss_eq (U : Submodule ℝ X) (f : X →ₗ[ℝ] X) :
    loss U f = (finrank ℝ U : ℝ) - finrank ℝ (H U f) := by
  let g := f.comp U.subtype
  have hs : LinearMap.ker g ≤ U.comap g := by
    intro x hx
    rw [Submodule.mem_comap, LinearMap.mem_ker.mp hx]
    exact U.zero_mem
  have h₁ := g.finrank_range_add_finrank_ker
  have h₂ := (g.domRestrict (U.comap g)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, Submodule.map_comap_eq, LinearMap.ker_domRestrict,
    (Submodule.comapSubtypeEquivOfLe hs).finrank_eq] at h₂
  change (finrank ℝ (LinearMap.range g) : ℝ) -
    finrank ℝ (LinearMap.range g ⊓ U : Submodule ℝ X) = _ - (finrank ℝ (U.comap g) : ℝ)
  have e₁ := congrArg (Nat.cast : ℕ → ℝ) h₁
  have e₂ := congrArg (Nat.cast : ℕ → ℝ) h₂
  push_cast at e₁ e₂
  linarith

end PencilDescent

namespace PencilDescent
open Module Finset
variable {X : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
variable {m : ℕ}

noncomputable def D (c : Fin m → ℝ) (z : Module.End ℝ X) (i : Fin m) : Module.End ℝ X :=
  (c i) • LinearMap.id - z

lemma applyD (c : Fin m → ℝ) (z : Module.End ℝ X) (i : Fin m) (x : X) :
    D c z i x = c i • x - z x := rfl

lemma separate (c : Fin m → ℝ) (hc : Function.Injective c) (z : Module.End ℝ X)
    (s : Finset (Fin m)) (v : Fin m → X)
    (h : ∀ j : ℕ, j < s.card → ∑ i ∈ s, (D c z i ^ j) (v i) = 0) :
    ∀ i ∈ s, v i = 0 := by
  induction s using Finset.induction_on generalizing v with
  | empty => simp
  | @insert t s ht ih =>
    have sep : ∀ i ∈ s, (c i - c t) • v i = 0 := by
      apply ih (fun i => (c i - c t) • v i)
      intro j hj
      have hj' : j+1 < (insert t s).card := by rw [card_insert_of_notMem ht]; omega
      have e : (∑ i ∈ insert t s, (D c z i ^ j) ((c i - c t) • v i)) =
          (∑ i ∈ insert t s, (D c z i ^ (j+1)) (v i)) -
            D c z t (∑ i ∈ insert t s, (D c z i ^ j) (v i)) := by
        rw [map_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [map_smul, pow_succ', Module.End.mul_apply, applyD, applyD, sub_smul]
        abel
      rw [h _ hj', h _ (by omega), map_zero, sub_zero, sum_insert ht,
        sub_self, zero_smul, map_zero, zero_add] at e
      exact e
    have other : ∀ i ∈ s, v i = 0 := by
      intro i hi
      exact (smul_eq_zero.mp (sep i hi)).resolve_left
        (sub_ne_zero.mpr (hc.ne (fun he => ht (he ▸ hi))))
    have e := h 0 (card_pos.mpr ⟨t, mem_insert_self _ _⟩)
    simp only [sum_insert ht, pow_zero, Module.End.one_apply, sum_eq_zero other, add_zero] at e
    intro i hi
    rcases mem_insert.mp hi with rfl | his
    · exact e
    · exact other i his
end PencilDescent

namespace PencilDescent
open Module Finset
variable {X : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
variable {m : ℕ}

lemma comm {a b z : Module.End ℝ X} {q : ℝ} (x : X)
    (h : z.comp (a + q • b) = (a + q • b).comp z) :
    z (a x) + q • z (b x) = a (z x) + q • b (z x) := by
  have h' := LinearMap.congr_fun h x
  simpa only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
    map_add, map_smul] using h'

lemma canc (c : Fin (m+2) → ℝ) (hc : Function.Injective c)
    (a b z : Module.End ℝ X) (h : ∀ i, z.comp (a + c i • b) = (a + c i • b).comp z) (x : X) :
    z (b x) = b (z x) := by
  have h₀ := comm x (h 0)
  have h₁ := comm x (h 1)
  have he : (c 0 - c 1) • (z (b x) - b (z x)) = 0 := by
    rw [sub_smul, smul_sub, smul_sub]
    linear_combination (norm := abel) h₀ - h₁
  exact sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (hc.ne (by intro e; have he' := congrArg Fin.val e; simp at he'))))

lemma stay (c : Fin m → ℝ) (z : Module.End ℝ X) (U : Submodule ℝ X)
    (hz : ∀ x ∈ U, z x ∈ U) (g : Fin m → Module.End ℝ X)
    (hg : ∀ i, z.comp (g i) = (g i).comp z)
    (i : Fin m) (v : X) (hv : v ∈ U) (hw : g i v ∈ U) (j : ℕ) :
    (D c z i ^ j) v ∈ U ∧ g i ((D c z i ^ j) v) ∈ U := by
  induction j with
  | zero => simpa using And.intro hv hw
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, applyD, map_sub, map_smul,
      ← LinearMap.comp_apply (g i) z, ← hg, LinearMap.comp_apply]
    exact ⟨U.sub_mem (U.smul_mem _ ih.1) (hz _ ih.1),
      U.sub_mem (U.smul_mem _ ih.2) (hz _ ih.2)⟩

lemma descend (c : Fin m → ℝ) (z b a : Module.End ℝ X) (U : Submodule ℝ X)
    (g : Fin m → Module.End ℝ X)
    (hg : ∀ i, g i = a + c i • b)
    (hb : ∀ x, z (b x) = b (z x)) (v : Fin m → X) (hv : ∀ i, g i (v i) ∈ U)
    (hd : ∑ i, D c z i (v i) = 0) :
    (a + z.comp b) (∑ i, v i) ∈ U := by
  have h : (a + z.comp b) (∑ i, v i) + b (∑ i, D c z i (v i)) =
      ∑ i, g i (v i) := by
    rw [map_sum, map_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [hg i, LinearMap.add_apply, LinearMap.add_apply, LinearMap.comp_apply, applyD,
      LinearMap.smul_apply, map_sub, map_smul, hb]
    abel
  rw [hd, map_zero, add_zero] at h
  rw [h]
  exact U.sum_mem fun i _ => hv i
end PencilDescent

namespace PencilDescent
open Module Finset
variable {X : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
variable {m : ℕ}

lemma backward {E W : Type} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (K : Submodule ℝ W) (M : ℕ → E →ₗ[ℝ] W)
    (sep : ∀ v, (∀ j ≤ m, M j v = 0) → v = 0)
    (step : ∀ v j, M (j+1) v = 0 → M j v ∈ K) :
    finrank ℝ E ≤ finrank ℝ W + m * finrank ℝ K := by
  obtain ⟨Q, hQ⟩ := K.exists_isCompl
  let P := K.projectionOnto Q hQ
  let Φ : E →ₗ[ℝ] W × (Fin m → K) :=
    (M m).prod (LinearMap.pi fun j => P.comp (M j.val))
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have last : M m v = 0 := congrArg Prod.fst hv
    have pre (j : ℕ) (hj : j < m) : P (M j v) = 0 :=
      congrFun (congrArg Prod.snd hv) ⟨j, hj⟩
    apply sep
    intro j hj
    induction hj using Nat.decreasingInduction with
    | self => exact last
    | of_succ j hj ih =>
      have hmem := step v j ih
      have h : P (M j v) = (⟨M j v, hmem⟩ : K) :=
        Submodule.projectionOnto_apply_left hQ (⟨M j v, hmem⟩ : K)
      rw [pre j hj] at h
      exact congrArg Subtype.val h.symm
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  simpa only [finrank_prod, finrank_pi_fintype, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul] using h

lemma dimension (U : Submodule ℝ X) (c : Fin (m+1) → ℝ) (hc : Function.Injective c)
    (z b a : Module.End ℝ X) (hz : ∀ x ∈ U, z x ∈ U)
    (g : Fin (m+1) → Module.End ℝ X) (hg : ∀ i, g i = a + c i • b)
    (hcomm : ∀ i, z.comp (g i) = (g i).comp z)
    (hb : ∀ x, z (b x) = b (z x)) :
    (∑ i, finrank ℝ (H U (g i))) ≤ finrank ℝ U + m * finrank ℝ (H U (a + z.comp b)) := by
  let E := (i : Fin (m+1)) → H U (g i)
  let val (v : E) (i : Fin (m+1)) : X := (v i).val.val
  have inv (v : E) (i : Fin (m+1)) (j : ℕ) :=
    stay c z U hz g hcomm i (val v i) (v i).val.property (v i).property j
  let M (j : ℕ) : E →ₗ[ℝ] U :=
    { toFun := fun v => ⟨∑ i, (D c z i ^ j) (val v i), U.sum_mem fun i _ => (inv v i j).1⟩
      map_add' := by
        intro v w
        apply Subtype.ext
        change ∑ i, (D c z i ^ j) (val v i + val w i) =
          (∑ i, (D c z i ^ j) (val v i)) + ∑ i, (D c z i ^ j) (val w i)
        simp only [map_add, sum_add_distrib]
      map_smul' := by
        intro r v
        apply Subtype.ext
        change ∑ i, (D c z i ^ j) (r • val v i) = r • ∑ i, (D c z i ^ j) (val v i)
        simp only [map_smul, smul_sum] }
  have mv (v : E) (j : ℕ) (h : M j v = 0) : ∑ i, (D c z i ^ j) (val v i) = 0 :=
    congrArg Subtype.val h
  rw [← finrank_pi_fintype]
  apply backward (m := m) _ M
  · intro v hv
    have a' := separate c hc z univ (val v) (by
      intro j hj
      rw [card_univ, Fintype.card_fin] at hj
      exact mv v j (hv _ (by omega)))
    funext i
    exact Subtype.ext (Subtype.ext (a' i (mem_univ i)))
  · intro v j hj
    apply descend c z b a U g hg hb (fun i => (D c z i ^ j) (val v i))
      (fun i => (inv v i j).2)
    simpa only [pow_succ', Module.End.mul_apply] using mv v _ hj
end PencilDescent

namespace PencilDescent
open Module Finset
variable {X : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
variable {m : ℕ}

lemma average (hm : 0 < m) (U : Submodule ℝ X) (c : Fin m → ℝ)
    (hc : Function.Injective c) (z b a : Module.End ℝ X) (hz : ∀ x ∈ U, z x ∈ U)
    (g : Fin m → Module.End ℝ X) (hg : ∀ i, g i = a + c i • b)
    (hcomm : ∀ i, z.comp (g i) = (g i).comp z) :
    ((m : ℝ) - 1) * loss U (a + z.comp b) ≤ ∑ i, loss U (g i) := by
  match m with
  | 0 => omega
  | 1 =>
    simp only [Nat.cast_one, sub_self, zero_mul]
    refine sum_nonneg fun i _ => ?_
    rw [loss_eq, sub_nonneg]
    exact_mod_cast (H U (g i)).finrank_le
  | m+2 =>
    have hb := canc c hc a b z (fun i => by simpa only [hg i] using hcomm i)
    have h := dimension U c hc z b a hz g hg hcomm hb
    have h' := (Nat.cast_le (α := ℝ)).mpr h
    simp only [loss_eq, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast at h' ⊢
    linarith only [h']
end PencilDescent

open PencilDescent Finset

theorem Conjectures.Bsd.ClosurePolarPencilDescent : (by
  classical
  exact
    ∀ (X : Type) [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X],
          let loss : Submodule ℝ X → (X →ₗ[ℝ] X) → ℝ := fun U f =>
            let A : Submodule ℝ X := LinearMap.range (f.comp U.subtype);
            let B : Submodule ℝ X := A ⊓ U;
            (Module.finrank ℝ A : ℝ) - (Module.finrank ℝ B : ℝ)
          (∀ (m : ℕ), 0 < m → ∀ (U : Submodule ℝ X) (f : X →ₗ[ℝ] X)
              (child : Fin m → (X →ₗ[ℝ] X)) (c : Fin m → ℝ), Function.Injective c →
              (∃ a b z : X →ₗ[ℝ] X, (∀ u ∈ U, z u ∈ U) ∧ f = a + z.comp b ∧
                ∀ i : Fin m, child i = a + (c i) • b ∧
                  z.comp (child i) = (child i).comp z) →
              ∃ i : Fin m, ((m : ℝ) - 1) * loss U f ≤ (m : ℝ) * loss U (child i)) ∧
          (∀ (k : ℕ) (S : Type) (ok : ℕ → S → Prop) (op : S → (X →ₗ[ℝ] X))
              (next : ℕ → S → Fin (4 * k + 4) → S) (U : Submodule ℝ X),
            (∀ x, ok 0 x → ∀ u ∈ U, op x u ∈ U) →
            (∀ j x, j < k → ok (j + 1) x →
              (∀ i : Fin (4 * k + 4), ok j (next j x i)) ∧
              (∃ a b z : X →ₗ[ℝ] X, (∀ u ∈ U, z u ∈ U) ∧ op x = a + z.comp b ∧
                ∀ i : Fin (4 * k + 4),
                  op (next j x i) = a + ((((i : ℕ) : ℝ))) • b ∧
                  z.comp (op (next j x i)) = (op (next j x i)).comp z)) →
            ∀ (x : S), ok k x → ∀ u ∈ U, op x u ∈ U)) := by
  intro X _ _ _ ℓ
  constructor
  · intro m hm U f g c hc h
    obtain ⟨a, b, z, hz, rfl, hg⟩ := h
    have ha := average hm U c hc z b a hz g (fun i => (hg i).1) (fun i => (hg i).2)
    have hne : (univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, mem_univ _⟩
    obtain ⟨i, _, hi⟩ := exists_max_image univ (fun i => loss U (g i)) hne
    refine ⟨i, ha.trans ?_⟩
    change ∑ j, loss U (g j) ≤ (m : ℝ) * loss U (g i)
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using
      (sum_le_sum hi)
  · intro k S ok op next U base step x hx
    suffices inv : ∀ j ≤ k, ∀ y, ok j y → ∀ u ∈ U, op y u ∈ U from inv k le_rfl x hx
    intro j hj
    induction j with
    | zero => exact base
    | succ j ih =>
      intro y hy u hu
      obtain ⟨hc, a, b, z, hz, e, hg⟩ := step j y hj hy
      have pre (i : Fin (4*k+4)) := ih (Nat.le_of_succ_le hj) _ (hc i) u hu
      let i : Fin (4*k+4) := ⟨0, by omega⟩
      let r : Fin (4*k+4) := ⟨1, by omega⟩
      have ha : a u ∈ U := by
        simpa only [(hg i).1, LinearMap.add_apply, LinearMap.smul_apply, i, Nat.cast_zero,
          zero_smul, add_zero] using pre i
      have hab : a u + b u ∈ U := by
        simpa only [(hg r).1, LinearMap.add_apply, LinearMap.smul_apply, r, Nat.cast_one,
          one_smul] using pre r
      have hb : b u ∈ U := by simpa only [add_sub_cancel_left] using U.sub_mem hab ha
      rw [e, LinearMap.add_apply, LinearMap.comp_apply]
      exact U.add_mem ha (hz _ hb)
