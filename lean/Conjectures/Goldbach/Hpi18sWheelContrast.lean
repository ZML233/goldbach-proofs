import Mathlib

open Finset
set_option maxHeartbeats 1800000 in
theorem Conjectures.Goldbach.Hpi18sWheelContrast : (by
  classical
  exact
    ∀ P A : Finset ℕ, (∀ p ∈ P, Nat.Prime p ∧ 3 ≤ p) →
    let Q := ∏ p ∈ P, p
    let G := fun t : ℕ => (A.filter (fun a => ∀ p ∈ P, (2*t) % p ≠ a % p)).card
    let E := fun (S X : Finset ℕ) => ∑ a ∈ X, ∑ b ∈ X,
      ∏ p ∈ S, ((if a % p = b % p then (p : ℝ) else 0) - 1)
    let c := fun S : Finset ℕ => ∏ p ∈ P \ S, ((p : ℝ)-1)

    let F := fun (S : Finset ℕ) (t : ℕ) => ∑ a ∈ A,
      ∏ p ∈ S, (1 - if (2*t) % p = a % p then (p : ℝ) else 0)
    (∀ t : ℕ, (Q : ℝ)*G t = ∑ S ∈ P.powerset, c S * F S t) ∧
      ∀ S ∈ P.powerset, ∀ U ∈ P.powerset,
      (∑ t ∈ Finset.range Q, F S t * F U t) =
        if S = U then (Q : ℝ) * E S A else 0) := by
  classical
  dsimp only
  intro P A hP
  let Q := ∏ p ∈ P, p
  let k := fun p a b : ℕ => (if a % p = b % p then (p : ℝ) else 0) - 1
  let φ := fun (S : Finset ℕ) (a t : ℕ) => ∏ p ∈ S,
    (1 - if (2*t) % p = a % p then (p : ℝ) else 0)
  let G := fun t => (A.filter (fun a => ∀ p ∈ P, (2*t) % p ≠ a % p)).card
  let c := fun S : Finset ℕ => ∏ p ∈ P \ S, ((p : ℝ)-1)
  constructor
  · intro t
    have expand (a : ℕ) : (if ∀ p ∈ P, (2*t) % p ≠ a % p then (Q : ℝ) else 0) =
        ∑ S ∈ P.powerset, c S * φ S a t := by
      let g := fun p => (1 - if (2*t) % p = a % p then (p : ℝ) else 0)
      have he : (if ∀ p ∈ P, (2*t) % p ≠ a % p then (Q : ℝ) else 0) =
          ∏ p ∈ P, (g p + ((p : ℝ) - 1)) := by
        split
        next hh =>
          unfold Q
          rw [Nat.cast_prod]
          refine prod_congr rfl fun p hp => ?_
          simp only [g,ite_eq_right (hh p hp)]
          ring
        next hh =>
          push Not at hh
          obtain ⟨p,hp,he⟩ := hh
          symm
          apply prod_eq_zero hp
          simp only [g,ite_eq_left he]
          ring
      rw [he,prod_add]
      exact sum_congr rfl fun S _ => mul_comm _ _
    change (Q : ℝ)*G t = ∑ S ∈ P.powerset, c S * ∑ a ∈ A, φ S a t
    calc
      _ = ∑ a ∈ A, (if ∀ p ∈ P, (2*t) % p ≠ a % p then (Q : ℝ) else 0) := by
        rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
      _ = _ := by simp_rw [expand,mul_sum]; rw [sum_comm]
  let V := ∀ p : ↥P, Fin p.val
  let r := fun (p : ↥P) (a : ℕ) => (⟨a % p.val,
    Nat.mod_lt _ (hP p.val p.property).1.pos⟩ : Fin p.val)
  let code := fun t (p : ↥P) => r p (2*t)
  have inj : Set.InjOn code (range Q) := by
    intro x hx y hy he
    have localEq (p : ℕ) (hp : p ∈ P) : x ≡ y [MOD p] := by
      obtain ⟨pr,h3⟩ := hP p hp
      have co : p.Coprime 2 := pr.coprime_iff_not_dvd.mpr (fun h =>
        (Nat.le_of_dvd (by decide : 0 < 2) h).not_gt h3)
      exact Nat.ModEq.cancel_left_of_coprime (c:=2) co
        (congrArg Fin.val (congrFun he ⟨p,hp⟩))
    have pack (S : Finset ℕ) (hs : S ⊆ P) : x ≡ y [MOD ∏ p ∈ S, p] := by
      induction S using Finset.induction_on with
      | empty => simp only [prod_empty,Nat.ModEq,Nat.mod_one]
      | @insert p S hp ih =>
        rw [prod_insert hp]
        have sub := (insert_subset_iff.mp hs)
        have co : p.Coprime (∏ i ∈ S, i) := by
          apply Nat.coprime_prod_right_iff.mpr
          intro i hi
          exact (Nat.coprime_primes (hP p sub.1).1 (hP i (sub.2 hi)).1).mpr
            (fun h => hp (h ▸ hi))
        exact (Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨localEq p sub.1,ih sub.2⟩
    have h : x % Q = y % Q := pack P (Subset.refl _)
    rwa [Nat.mod_eq_of_lt (mem_range.mp hx),Nat.mod_eq_of_lt (mem_range.mp hy)] at h
  have full : (range Q).image code = (univ : Finset V) := by
    refine eq_of_subset_of_card_le (subset_univ _) ?_
    rw [card_image_of_injOn inj,card_range,card_univ]
    change Fintype.card (∀ p : ↥P, Fin p.val) ≤ Q
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    exact (prod_attach P (fun p => p)).le
  let w := fun (p : ↥P) (a : ℕ) (z : Fin p.val) =>
    1 - (if r p a = z then (p.val : ℝ) else 0)
  have avg (p : ↥P) (a : ℕ) : ∑ z, w p a z = 0 := by simp [w,sum_sub_distrib]
  have loc (p : ↥P) (a b : ℕ) : (∑ z, w p a z * w p b z) = (p.val : ℝ) * k p.val a b := by
    let d := fun a z => if r p a = z then (p.val : ℝ) else 0
    have hv (i : ℕ) (f : Fin p.val → ℝ) :
        (∑ z, d i z * f z) = p.val * f (r p i) := by
      simp [d,ite_mul]
    have hs' (i : ℕ) : (∑ z, d i z) = (p.val : ℝ) := by simp [d]
    change (∑ z, (1 - d a z) * (1 - d b z)) = _
    simp_rw [sub_mul, one_mul]
    rw [sum_sub_distrib,hv,sum_sub_distrib,hs']
    have eq : r p b = r p a ↔ a % p.val = b % p.val := by
      rw [Fin.ext_iff]; exact eq_comm
    simp only [d,eq,k,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    ring
  let factor := fun (S : Finset ℕ) (a : ℕ) (p : ↥P) z =>
    if p.val ∈ S then w p a z else 1
  have eval (S : Finset ℕ) (hs : S ⊆ P) (a t : ℕ) :
      φ S a t = ∏ p : ↥P, factor S a p (code t p) := by
    let h := fun p => if p ∈ S then (1 - if (2*t) % p = a % p then (p : ℝ) else 0) else 1
    calc
      _ = ∏ p ∈ S, h p := prod_congr rfl fun p hp => (ite_eq_left hp).symm
      _ = ∏ p ∈ P, h p := prod_subset hs fun p _ hp => ite_eq_right hp
      _ = ∏ p : ↥P, h p.val := (prod_attach P h).symm
      _ = _ := by
        refine prod_congr rfl fun p _ => ?_
        have eq : r p a = code t p ↔ (2*t) % p.val = a % p.val := by
          rw [Fin.ext_iff]; exact eq_comm
        simp only [h,factor,w,eq]
  intro S hS U hU
  have hs := mem_powerset.mp hS
  have hu := mem_powerset.mp hU
  have pair (a b : ℕ) :
      (∑ t ∈ range Q, φ S a t * φ U b t) =
      if S = U then (Q : ℝ) * ∏ p ∈ S, k p a b else 0 := by
    let m := fun (p : ↥P) z => factor S a p z * factor U b p z
    let H := fun v : V => ∏ p : ↥P, m p (v p)
    have hp : (∑ t ∈ range Q, φ S a t * φ U b t) = ∏ p : ↥P, ∑ z, m p z := by
      rw [Fintype.prod_sum (κ:=fun p : ↥P => Fin p.val)]
      change _ = ∑ v : V, H v
      rw [← full,sum_image inj]
      refine sum_congr rfl fun t _ => ?_
      rw [eval S hs,eval U hu,← prod_mul_distrib]
    rw [hp]
    split
    next he =>
      subst U
      let d := fun p => if p ∈ S then k p a b else 1
      have eq (p : ↥P) : (∑ z, m p z) = (p.val : ℝ) * d p.val := by
        by_cases hx : p.val ∈ S
        · simpa only [m,factor,d,ite_eq_left hx] using loc p a b
        · simp [m,factor,d,hx]
      simp_rw [eq]
      rw [prod_mul_distrib,Nat.cast_prod]
      refine congrArg₂ (· * ·) (prod_attach P (fun p => (p : ℝ))) ?_
      rw [show (∏ p : ↥P, d p.val) = ∏ p ∈ P, d p from prod_attach P d,
        ← prod_subset hs (f:=d) (fun p _ hx => ite_eq_right hx)]
      exact prod_congr rfl fun p hx => ite_eq_left hx
    next he =>
      have diff : ∃ p, ¬ (p ∈ S ↔ p ∈ U) := by
        by_contra! hh
        exact he (Finset.ext hh)
      obtain ⟨i,hi⟩ := diff
      have hip : i ∈ P := by
        by_contra h
        exact hi ⟨fun hx => (h (hs hx)).elim,fun hx => (h (hu hx)).elim⟩
      let p : ↥P := ⟨i,hip⟩
      apply prod_eq_zero (mem_univ p)
      by_cases hx : i ∈ S
      · have hy : i ∉ U := fun h => hi (iff_of_true hx h)
        change p.val ∈ S at hx
        change p.val ∉ U at hy
        simpa only [m,factor,ite_eq_left hx,ite_eq_right hy,mul_one] using avg p a
      · have hy : i ∈ U := by by_contra h; exact hi (iff_of_false hx h)
        change p.val ∉ S at hx
        change p.val ∈ U at hy
        simpa only [m,factor,ite_eq_right hx,ite_eq_left hy,one_mul] using avg p b
  change (∑ t ∈ range Q, (∑ a ∈ A, φ S a t) * ∑ b ∈ A, φ U b t) = _
  calc
    _ = ∑ a ∈ A, ∑ b ∈ A, ∑ t ∈ range Q, φ S a t * φ U b t := by
      simp_rw [sum_mul,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_comm
    _ = _ := by
      simp_rw [pair]
      split <;> simp_all only [↓reduceIte, sum_const_zero,mul_sum,k,Q]
