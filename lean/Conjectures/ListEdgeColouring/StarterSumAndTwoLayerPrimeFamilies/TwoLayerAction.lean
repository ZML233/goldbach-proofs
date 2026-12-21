import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.TwoLayerAxis
import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.WeightedBurnside
import Mathlib.GroupTheory.Perm.Cycle.Basic

open Finset
open scoped BigOperators Classical
namespace StarterTwoLayer

theorem translate_zero {p : ℕ} (x : Vert p) : translate (0 : Shift p) x = x := by
  cases x with | mk b y => cases b <;> simp [translate,offset]

theorem translate_add {p : ℕ} (t u : Shift p) (x : Vert p) :
    translate (t + u) x = translate t (translate u x) := by
  cases x with | mk b y => cases b <;> simp [translate,offset,add_comm,add_left_comm]

theorem edgeTranslate_zero {p : ℕ} (e : Edge p) : edgeTranslate (0 : Shift p) e = e := by
  apply Subtype.ext
  change e.val.map (translate (0 : Shift p)) = e.val
  rw [show (translate (0 : Shift p) : Vert p → Vert p) = id from funext translate_zero,Sym2.map_id]
  rfl

theorem edgeTranslate_add {p : ℕ} (t u : Shift p) (e : Edge p) :
    edgeTranslate (t + u) e = edgeTranslate t (edgeTranslate u e) := by
  apply Subtype.ext
  change e.val.map (translate (t+u)) = (e.val.map (translate u)).map (translate t)
  rw [Sym2.map_map]
  exact congrArg (fun f : Vert p → Vert p => e.val.map f) (funext (translate_add t u))

noncomputable def matchImage {p : ℕ} (t : Shift p) : Equiv.Perm (Finset (Edge p)) :=
  (edgeTranslate t).finsetCongr

theorem matchImage_zero {p : ℕ} (M : Finset (Edge p)) : matchImage (0 : Shift p) M = M := by
  change M.map (edgeTranslate (0 : Shift p)).toEmbedding = M
  have he : (edgeTranslate (0 : Shift p)).toEmbedding = Function.Embedding.refl _ := by
    ext e : 1
    exact edgeTranslate_zero e
  rw [he,Finset.map_refl]

theorem matchImage_add {p : ℕ} (t u : Shift p) (M : Finset (Edge p)) :
    matchImage (t+u) M = matchImage t (matchImage u M) := by
  change M.map (edgeTranslate (t+u)).toEmbedding = (M.map (edgeTranslate u).toEmbedding).map (edgeTranslate t).toEmbedding
  rw [Finset.map_map]
  congr 1
  ext e : 1
  exact edgeTranslate_add t u e

noncomputable def familyImage {p : ℕ} (t : Shift p) : Equiv.Perm (Finset (Finset (Edge p))) :=
  (matchImage t).finsetCongr

theorem familyImage_zero {p : ℕ} (F : Finset (Finset (Edge p))) : familyImage (0 : Shift p) F = F := by
  change F.map (matchImage (0 : Shift p)).toEmbedding = F
  have he : (matchImage (0 : Shift p)).toEmbedding = Function.Embedding.refl _ := by
    ext M : 1
    exact matchImage_zero M
  rw [he,Finset.map_refl]

theorem familyImage_add {p : ℕ} (t u : Shift p) (F : Finset (Finset (Edge p))) :
    familyImage (t+u) F = familyImage t (familyImage u F) := by
  change F.map (matchImage (t+u)).toEmbedding = (F.map (matchImage u).toEmbedding).map (matchImage t).toEmbedding
  rw [Finset.map_map]
  congr 1
  ext M : 1
  exact matchImage_add t u M

noncomputable instance familyTranslation (p : ℕ) : AddAction (Shift p) (Finset (Finset (Edge p))) :=
  @AddAction.mk _ _ _ (@AddSemigroupAction.mk _ _ _ ⟨fun t F => familyImage t F⟩ familyImage_add)
    familyImage_zero

theorem matchImage_pow {p : ℕ} (t : Shift p) (n : ℕ) :
    matchImage t ^ n = matchImage (n • t) := by
  induction n with
  | zero =>
    ext M : 1
    simpa only [pow_zero,Equiv.Perm.one_apply,zero_nsmul] using (matchImage_zero M).symm
  | succ n ih =>
    rw [pow_succ,ih,succ_nsmul]
    ext M : 1
    exact (matchImage_add (n • t) t M).symm

theorem no_axis_fixed_family {p : ℕ} [Fact (Nat.Prime p)] (hp : Odd p)
    (b : Bool) (a : ZMod p) (ha : a ≠ 0) {F : Finset (Finset (Edge p))}
    (hpm : ∀ M ∈ F, perfect M) (hc : ¬p ∣ F.card) :
    familyImage (axis b a) F ≠ F := by
  intro hFix
  let t := axis b a
  let P := matchImage t
  change F.map P.toEmbedding = F at hFix
  have hF' : ∀ M, P M ∈ F ↔ M ∈ F := by
    intro M
    constructor
    · intro h
      have h' : P M ∈ F.map P.toEmbedding := by rw [hFix]; exact h
      obtain ⟨N,hN,hEq⟩ := mem_map.mp h'
      exact P.injective hEq ▸ hN
    · intro h
      have h' : P M ∈ F.map P.toEmbedding := mem_map.mpr ⟨M,h,rfl⟩
      rw [hFix] at h'; exact h'
  have hpow : P^p = 1 := by
    have ht : p • t = 0 := by
      apply Prod.ext <;> simp [nsmul_eq_mul]
    change matchImage t ^ p = 1
    rw [matchImage_pow,ht]
    ext M : 1
    exact matchImage_zero M
  let T : Equiv.Perm F := P.subtypePerm hF'
  have hT : T^p=1 := by
    ext M : 1
    apply Subtype.ext
    rw [Equiv.Perm.subtypePerm_apply_pow_of_mem hF' M.2,hpow]
    rfl
  have hc' : ¬ p ∣ Fintype.card F := by simpa only [Fintype.card_coe] using hc
  obtain ⟨M,hM⟩ := permutation_fixed_if_prime_not_dvd T hT hc'
  exact no_axis_fixed_perfect hp b a ha (hpm M M.2) (congrArg Subtype.val hM)

theorem translated_fixed_family_trace_zero {p : ℕ} [Fact (Nat.Prime p)] (hp : Odd p)
    (b : Bool) (a : ZMod p) (ha : a ≠ 0)
    (Q : Finset (Finset (Finset (Edge p))))
    (hc : ∀ F ∈ Q, ¬p ∣ F.card) (hpm : ∀ F ∈ Q, ∀ M ∈ F, perfect M)
    (w : Finset (Finset (Edge p)) → ZMod (p^2)) :
    ∑ F ∈ Q, (if familyImage (axis b a) F = F then w F else 0) = 0 := by
  refine Finset.sum_eq_zero (fun F hF => ?_)
  have h := no_axis_fixed_family hp b a ha (hpm F hF) (hc F hF)
  exact ite_eq_right h

end StarterTwoLayer
