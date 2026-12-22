import Conjectures.Goldbach.DswStepRamanujanRoughCoeff
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

section
-- SharedSupport4
open Polynomial
noncomputable section
namespace Score4DSW
variable {K : Type} [Field K] [DecidableEq K]




theorem residue_support (M C P W U R L k y b : K[X]) {h : ℕ}
   (hM : M ≠ 0) (hP : P ≠ 0) (hW : W.natDegree < M.natDegree)
   (hR : R = 0 ∨ R.natDegree < P.natDegree)
   (hb : b.natDegree=0) (hy : C*y=W+M*L)
   (hcut : (X^h*(W*P+M*R+(M*P)*(L+U-k*C)) + b*(M*C*P)).natDegree
       < M.natDegree+C.natDegree+P.natDegree) : (L+U-k*C=0 ∨ h+(L+U-k*C).natDegree ≤ C.natDegree) ∧
     C ∣ W+M*((L+U-k*C)-U) := by
  constructor
  · by_contra! hf
    obtain ⟨hs, hhi⟩ := hf
    have hmP := natDegree_mul hM hP
    have hlead : ((M*P)*(L+U-k*C)).natDegree = M.natDegree+P.natDegree+(L+U-k*C).natDegree := by
      rw [natDegree_mul (mul_ne_zero hM hP) hs, hmP]
    have hW' : (W*P).natDegree < M.natDegree + P.natDegree := lt_of_le_of_lt natDegree_mul_le (by omega)
    have hR' : (M*R).natDegree < M.natDegree + P.natDegree := by
      rcases hR with rfl|hr
      · simp; omega
      · exact lt_of_le_of_lt natDegree_mul_le (by omega)
    have hl : (W*P+M*R).natDegree < ((M*P)*(L+U-k*C)).natDegree :=
      (natDegree_add_le _ _).trans_lt (max_lt (by omega) (by omega))
    have htotal : (W*P+M*R+(M*P)*(L+U-k*C)).natDegree = ((M*P)*(L+U-k*C)).natDegree :=
      natDegree_add_eq_right_of_natDegree_lt hl
    have hpnon : W*P+M*R+(M*P)*(L+U-k*C) ≠ 0 := by
      intro hz; rw [hz,natDegree_zero] at htotal; omega
    have ht : (X^h*(W*P+M*R+(M*P)*(L+U-k*C))).natDegree =
      h+M.natDegree+P.natDegree+(L+U-k*C).natDegree := by
      rw [natDegree_X_pow_mul h hpnon,htotal,hlead]; omega
    have hsmall : (b*(M*C*P)).natDegree ≤ M.natDegree+C.natDegree+P.natDegree := by
      have := natDegree_mul_le (p:=M) (q:=C)
      have := natDegree_mul_le (p:=M*C) (q:=P)
      have := natDegree_mul_le (p:=b) (q:=M*C*P)
      omega
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega), ht] at hcut; omega
  · refine ⟨y-M*k, ?_⟩
    linear_combination -hy

theorem long_support (M C P W U R L k y b : K[X]) {h : ℕ}
   (hM : M ≠ 0) (hP : P ≠ 0) (hW : W.natDegree < M.natDegree)
   (hR : R = 0 ∨ R.natDegree < P.natDegree) (hc : C.natDegree < h)
   (hb : b.natDegree=0) (hy : C*y=W+M*L)
   (hcut : (X^h*(W*P+M*R+(M*P)*(L+U-k*C)) + b*(M*C*P)).natDegree
       < M.natDegree+C.natDegree+P.natDegree) : C ∣ W-M*U := by
  obtain ⟨hh, hv⟩ := residue_support M C P W U R L k y b hM hP hW hR hb hy hcut
  have hs : L+U-k*C=0 := hh.resolve_right (by omega)
  simpa [hs,sub_eq_add_neg] using hv
end Score4DSW
end
end
section
-- SharedNorm4

open Finset

namespace Score4DSW


def avg {α : Type*} (s : Finset α) (w f : α → ℝ) : ℝ := ∑ x ∈ s, w x * f x

theorem wcs {α : Type*} (s : Finset α) (w f g h : α → ℝ)
    (hw : ∀ x ∈ s, 0 ≤ w x) (hf : ∀ x ∈ s, 0 ≤ f x) (hg : ∀ x ∈ s, 0 ≤ g x)
    (hh : ∀ x ∈ s, h x ^ 2 ≤ f x * g x) :
    avg s w h ^ 2 ≤ avg s w f * avg s w g := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
  · exact fun x hx => mul_nonneg (hw x hx) (hf x hx)
  · exact fun x hx => mul_nonneg (hw x hx) (hg x hx)
  · intro x hx
    calc (w x * h x) ^ 2 = w x ^ 2 * h x ^ 2 := by ring
         _ ≤ w x ^ 2 * (f x * g x) := mul_le_mul_of_nonneg_left (hh x hx) (sq_nonneg _)
         _ = (w x * f x) * (w x * g x) := by ring


theorem four_row {α β : Type*} (s : Finset α) (p : Finset β) (w : α → ℝ)
    (l r : α → β → ℂ) (u v : α → ℂ) (hw : ∀ x ∈ s, 0 ≤ w x) :
    let X := fun x => ∑ i ∈ p, ‖l x i‖ * ‖r x i‖
    let A := fun x => ∑ i ∈ p, ‖l x i‖ ^ 2
    let B := fun x => ∑ i ∈ p, ‖r x i‖ ^ 2
    (avg s w (fun x => X x * (‖u x‖ * ‖v x‖))) ^ 4 ≤
      (avg s w (fun x => A x ^ 2) * avg s w (fun x => B x ^ 2)) *
      (avg s w (fun x => ‖u x‖ ^ 4) * avg s w (fun x => ‖v x‖ ^ 4)) := by
  intro X A B
  let UV := fun x => ‖u x‖ * ‖v x‖
  have hX (x : α) : X x ^ 2 ≤ A x * B x :=
    Finset.sum_mul_sq_le_sq_mul_sq p _ _
  have h1 := wcs s w (fun x => X x^2) (fun x => UV x^2) (fun x => X x*UV x) hw
    (fun x _ => sq_nonneg _) (fun x _ => sq_nonneg _) (fun x _ => (mul_pow ..).le)
  have h2 := wcs s w (fun x => A x^2) (fun x => B x^2) (fun x => X x^2) hw
    (fun x _ => sq_nonneg _) (fun x _ => sq_nonneg _) (by
      intro x hx
      calc (X x ^ 2)^2 ≤ (A x * B x)^2 := by gcongr; exact hX x
           _ = A x ^ 2 * B x ^ 2 := by ring)
  have h3 := wcs s w (fun x => ‖u x‖^4) (fun x => ‖v x‖^4) (fun x => UV x^2) hw
    (fun x _ => by positivity) (fun x _ => by positivity) (by intro x hx; dsimp [UV]; ring_nf; rfl)
  calc _ = ((avg s w (fun x => X x * UV x))^2)^2 := by ring
       _ ≤ (avg s w (fun x => X x^2) * avg s w (fun x => UV x^2)) ^ 2 := by gcongr
       _ = (avg s w (fun x => X x^2))^2 * (avg s w (fun x => UV x^2))^2 := by ring
       _ ≤ _ := mul_le_mul h2 h3 (sq_nonneg _) (le_trans (sq_nonneg _) h2)

theorem large_mark_sup_mean {α : Type*} (s : Finset α) (w S : α → ℝ) {U V : ℝ}
    (hw : ∀ x ∈ s, 0 ≤ w x) (hU : 0 ≤ U)
    (hs : ∀ x ∈ s, 0 ≤ S x ∧ S x ≤ U) (hm : avg s w S ≤ V) :
    avg s w (fun x => S x ^ 2) ≤ U * V := by
  calc _ ≤ ∑ x ∈ s, U * (w x * S x) := by
         apply Finset.sum_le_sum
         intro x hx
         have hh := mul_le_mul_of_nonneg_right (hs x hx).2 (hs x hx).1
         calc w x * S x ^ 2 ≤ w x * (U * S x) := mul_le_mul_of_nonneg_left (by simpa [sq] using hh) (hw x hx)
              _ = _ := by ring
       _ = U * avg s w S := by simp [avg, Finset.mul_sum]
       _ ≤ _ := mul_le_mul_of_nonneg_left hm hU

theorem short_mark_card {α β : Type*} (s : Finset α) (p : Finset β) (w : α → ℝ)
    (z : α → β → ℂ) (hw : ∀ x ∈ s, 0 ≤ w x) :
    avg s w (fun x => (∑ i ∈ p, ‖z x i‖ ^ 2)^2) ≤
      p.card * avg s w (fun x => ∑ i ∈ p, ‖z x i‖ ^ 4) := by
  unfold avg
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x hx
  have h := Finset.sum_mul_sq_le_sq_mul_sq p (fun _ => (1:ℝ)) (fun i => ‖z x i‖^2)
  have hi : (∑ i ∈ p, ‖z x i‖ ^ 2)^2 ≤ (p.card : ℝ) * ∑ i ∈ p, ‖z x i‖ ^ 4 := by
    simpa [← pow_mul] using h
  calc _ ≤ w x * ((p.card : ℝ) * ∑ i ∈ p, ‖z x i‖ ^ 4) := mul_le_mul_of_nonneg_left hi (hw x hx)
       _ = _ := by ring

def tau (a H r j : ℝ) : ℝ := min (4*H) (min (2*(a+H)-r) (max 0 (r+H-a+j)))

theorem short_den_savings (a H r j d : ℝ) (hd : 0 ≤ d) :
    tau a H r j - 2*d ≤ tau (a-d) H r j ∧
    tau a H r j - 4*d ≤ tau (a-d) (H-d) r j := by
  unfold tau
  constructor <;> apply le_min
  · have h := min_le_left (4*H) (min (2*(a+H)-r) (max 0 (r+H-a+j))); linarith
  · apply le_min
    · have h := (min_le_right (4*H) (min (2*(a+H)-r) (max 0 (r+H-a+j)))).trans (min_le_left _ _); linarith
    · have h := (min_le_right (4*H) (min (2*(a+H)-r) (max 0 (r+H-a+j)))).trans (min_le_right _ _)
      have h' : max 0 (r+H-a+j) ≤ max 0 (r+H-(a-d)+j) := by apply max_le_max_left; linarith
      linarith
  · have h := min_le_left (4*H) (min (2*(a+H)-r) (max 0 (r+H-a+j))); linarith
  · apply le_min
    · have h := (min_le_right (4*H) (min (2*(a+H)-r) (max 0 (r+H-a+j)))).trans (min_le_left _ _); linarith
    · have h := (min_le_right (4*H) (min (2*(a+H)-r) (max 0 (r+H-a+j)))).trans (min_le_right _ _)
      have he : r+(H-d)-(a-d)+j = r+H-a+j := by ring
      rw [he]; linarith

end Score4DSW
end
section
-- FiberSlim4

open Polynomial

theorem Score4Replay.shared_fiber_count : (by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K] (b H j : ℕ) (U V : Polynomial K),
    b < H → U.Monic → V.Monic → U.natDegree = b → V.natDegree = b → IsCoprime U V →
    let W := fun (k : ℕ) (P : Polynomial K) => P = 0 ∨ P.natDegree < k
    let m := H + b - j
    let S := {p : Polynomial K × Polynomial K | W H p.1 ∧ W H p.2 ∧
      p.1 * V - p.2 * U ≠ 0 ∧ W m (p.1 * V - p.2 * U)}
    S.Finite ∧ S.ncard = Fintype.card K ^ (H - b) * (Fintype.card K ^ m - 1)) := by
  classical
  intro K _ _ b H j U V hb hU hV du dv hc W m S
  let D (n : ℕ) := {p : K[X] | W n p}
  have he (n : ℕ) : D n = ↑(degreeLT K n) := by
    ext p
    change (p = 0 ∨ p.natDegree < n) ↔ p ∈ degreeLT K n
    rw [mem_degreeLT]
    by_cases hp : p = 0
    · simp [hp]
    simp [degree_eq_natDegree hp, hp]
  have hf (n : ℕ) : (D n).Finite := by
    rw [he]
    exact Finite.of_injective _ (degreeLTEquiv K n).injective
  have hn (n : ℕ) : (D n).ncard = Fintype.card K ^ n := by
    rw [he, ← Nat.card_coe_set_eq]
    change Nat.card (degreeLT K n) = _
    rw [Nat.card_congr (degreeLTEquiv K n).toEquiv, Nat.card_fun]
    simp [Nat.card_eq_fintype_card]
  let f (p : K[X] × K[X]) := (p.1 /ₘ U, p.1 * V - p.2 * U)
  have hi : Function.Injective f := by
    intro p q hp
    have heq : p.1 * V - p.2 * U = q.1 * V - q.2 * U := congrArg Prod.snd hp
    have hd : U ∣ (p.1 - q.1) * V := by
      refine ⟨p.2 - q.2, ?_⟩
      linear_combination heq
    obtain ⟨z, hz⟩ := hc.dvd_of_dvd_mul_right hd
    have hq : p.1 /ₘ U = q.1 /ₘ U := congrArg Prod.fst hp
    rw [← sub_eq_zero, ← sub_divByMonic, hz, mul_divByMonic_cancel_left _ hU] at hq
    rw [hq, mul_zero, sub_eq_zero] at hz
    rw [hz] at heq
    exact Prod.ext hz (mul_right_cancel₀ hU.ne_zero (by linear_combination -heq))
  have hdeg {p : K[X]} (hp : W H p) : p.natDegree < H := by
    rcases hp with rfl|h
    · rw [natDegree_zero]; omega
    exact h
  have im : f '' (D H ×ˢ D H) = D (H-b) ×ˢ D (H+b) := by
    apply Set.eq_of_subset_of_ncard_le _ _ ((hf _).prod (hf _))
    · rintro _ ⟨⟨p,q⟩, ⟨hp,hq⟩, rfl⟩
      have hp' : p.natDegree < H := hdeg hp
      have hq' : q.natDegree < H := hdeg hq
      constructor
      · right
        change (p /ₘ U).natDegree < _
        rw [natDegree_divByMonic _ hU]
        omega
      · right
        apply lt_of_le_of_lt (natDegree_sub_le (p * V) (q * U))
        exact max_lt (natDegree_mul_le.trans_lt (by omega))
          (natDegree_mul_le.trans_lt (by omega))
    · rw [(hi.injOn).ncard_image, Set.ncard_prod, Set.ncard_prod, hn, hn, hn,
        ← pow_add, ← pow_add, show H-b+(H+b) = H+H by omega]
  have hs : S ⊆ D H ×ˢ D H := fun _ hp => ⟨hp.1,hp.2.1⟩
  refine ⟨((hf H).prod (hf H)).subset hs, ?_⟩
  have im' : f '' S = D (H-b) ×ˢ (D m \ {0}) := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact ⟨(show f q ∈ D (H-b) ×ˢ D (H+b) from im ▸ Set.mem_image_of_mem f (hs hq)).1,
        hq.2.2.2, hq.2.2.1⟩
    · rintro ⟨hp,hp',hnz⟩
      have hm : p.2 ∈ D (H+b) := Or.imp_right (fun h => lt_of_lt_of_le h
        (Nat.sub_le _ _)) hp'
      obtain ⟨q,hq,rfl⟩ := (show p ∈ f '' (D H ×ˢ D H) from im.symm ▸ ⟨hp,hm⟩)
      exact ⟨q,⟨hq.1,hq.2,hnz,hp'⟩,rfl⟩
  rw [← (hi.injOn (s := S)).ncard_image, im', Set.ncard_prod, Set.ncard_sdiff
    (Set.singleton_subset_iff.mpr (show (0 : K[X]) ∈ D m from Or.inl rfl)), hn, hn,
    Set.ncard_singleton]
end
section
-- ShortShared4
open Polynomial
namespace Score4DSW
noncomputable section
variable {K : Type} [Field K] [DecidableEq K]


theorem short_quotient_phase (ψ : K → ℂ) (P C u t : K[X]) {a H d : ℕ}
    (hP : P.Monic) (hC : C.Monic) (hp : P.natDegree = d) (hc : C.natDegree = a-d)
    (hd : 0 < d) (hH : 0 < H) (ha : H+d ≤ a) (ht : t.natDegree < H) :
    Mi.E ψ (P*C) (X^(a-H)*u*t) =
      Mi.E ψ C (X^(a-d-H)*((X^d*u)/P)*t) := by
  let Y : K[X] := X^d*u
  let Q := Y/P
  let R := Y % P
  let L : K[X] := X^(a-d-H)*R*t
  have hr : R.natDegree < d := by
    rw [← hp]; apply Polynomial.natDegree_mod_lt; omega
  have hg : (P*C).natDegree = a := by rw [natDegree_mul hP.ne_zero hC.ne_zero,hp,hc]; omega
  have hb : L.natDegree < a-1 := by
    have h1 := natDegree_mul_le (p := (X : K[X])^(a-d-H)*R) (q := t)
    have h2 := natDegree_mul_le (p := (X : K[X])^(a-d-H)) (q := R)
    rw [natDegree_X_pow] at h2
    dsimp only [L]; omega
  have hm : L % (P*C) = L := by
    by_cases h : L=0
    · simp [h]
    · apply (Polynomial.mod_eq_self_iff (mul_ne_zero hP.ne_zero hC.ne_zero)).mpr
      rw [degree_eq_natDegree h,degree_eq_natDegree (mul_ne_zero hP.ne_zero hC.ne_zero),hg]
      exact_mod_cast (show L.natDegree < a by omega)
  have hy : P*Q+R = Y := EuclideanDomain.div_add_mod Y P
  have harg : X^(a-H)*u*t = P*(X^(a-d-H)*Q*t)+L := by
    calc X^(a-H)*u*t = X^(a-d-H)*Y*t := by
           dsimp [Y]; rw [← mul_assoc,← pow_add,show a-d-H+d = a-H by omega]
         _ = _ := by rw [←hy]; dsimp [L]; ring
  rw [harg]
  calc Mi.E ψ (P*C) (P*(X^(a-d-H)*Q*t)+L) = Mi.E ψ (P*C) (P*(X^(a-d-H)*Q*t)) := by
         unfold Mi.E; rw [Polynomial.add_mod,hm,coeff_add, hg,coeff_eq_zero_of_natDegree_lt hb,add_zero]
       _ = _ := Mi.liftE ψ P C _ hP hC
end
end Score4DSW
end
