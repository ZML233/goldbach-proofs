import Mathlib

open Finset
namespace RacePolytope
variable {n : ℕ} (w : Fin n → ℕ)
noncomputable def sep (x : ℝ) := min (Int.fract x) (1 - Int.fract x)

theorem sep_bound {x d : ℝ} {z : ℤ} (hd : 0 < d)
    (lo : (z : ℝ) + d ≤ x) (hi : x ≤ (z : ℝ) + 1 - d) : d ≤ sep x := by
  have e : Int.fract x = x - z :=
    Int.fract_eq_iff.mpr ⟨by linarith,by linarith,z,by ring⟩
  unfold sep
  rw [e]
  exact le_min (by linarith) (by linarith)

theorem translate (k : ℕ) (t : ℝ) :
    sep (k * Int.fract t) = sep (k * t) := by
  have h : (k : ℝ) * Int.fract t = k * t - ((k * ⌊t⌋ : ℤ) : ℝ) := by
    unfold Int.fract
    push_cast
    ring
  unfold sep
  rw [h,Int.fract_sub_intCast]

theorem extremal {ι : Type} [Fintype ι] [Nonempty ι]
    (v : ι → ℝ) (hv : ∀ i, 0 < v i) (k : ι → ℝ) (d u : ℝ)
    (h1 : ∀ i, k i + d ≤ v i * u) (h2 : ∀ i, v i * u ≤ k i + 1 - d) :
    ∃ i j : ι, ∀ a : ι,
      let x := (k i + k j + 1) / (v i + v j)
      k a + d ≤ v a * x ∧ v a * x ≤ k a + 1 - d := by
  let l := fun a => (k a + d) / v a
  let r := fun a => (k a + 1 - d) / v a
  obtain ⟨i,_,hi⟩ := exists_max_image univ l univ_nonempty
  obtain ⟨j,_,hj⟩ := exists_min_image univ r univ_nonempty
  have e : l i ≤ r j :=
    le_trans ((div_le_iff₀' (hv i)).mpr (h1 i)) ((le_div_iff₀' (hv j)).mpr (h2 j))
  have ei : v i * l i = k i + d := mul_div_cancel₀ _ (hv i).ne'
  have ej : v j * r j = k j + 1 - d := mul_div_cancel₀ _ (hv j).ne'
  refine ⟨i,j,fun a => ?_⟩
  dsimp only
  have pos := add_pos (hv i) (hv j)
  constructor
  · apply (div_le_iff₀' (hv a)).mp
    apply le_trans (hi a (mem_univ _))
    rw [le_div_iff₀' pos]
    linarith [mul_le_mul_of_nonneg_left e (hv j).le]
  · apply (le_div_iff₀' (hv a)).mp
    apply le_trans _ (hj a (mem_univ _))
    rw [div_le_iff₀' pos]
    linarith [mul_le_mul_of_nonneg_left e (hv i).le]
end RacePolytope

open Finset
namespace RacePolytope
variable {n : ℕ} (w : Fin n → ℕ)
theorem attain (hn : 1 ≤ n) (hw : ∀ j, 0 < w j) (δ : ℝ) :
    (∃ t : ℝ, 0 < t ∧ ∀ k, δ ≤ sep (w k * t)) ↔
    (∃ (i j : Fin n) (m : ℕ), 1 ≤ m ∧ m < w i + w j ∧
          ∀ k, δ ≤ sep ((m : ℝ) * w k / ((w i : ℝ) + w j))) := by
  let a : Fin n := ⟨0,hn⟩
  have : Nonempty (Fin n) := ⟨a⟩
  have pos (k) : 0 < (w k : ℝ) := by exact_mod_cast hw k
  constructor
  · rintro ⟨t,_,ht⟩
    by_cases hd : 0 < δ
    · let u := Int.fract t
      let k (j : Fin n) := ⌊w j * u⌋₊
      have posu (j) : 0 ≤ (w j : ℝ) * u :=
        mul_nonneg (pos j).le (Int.fract_nonneg t)
      have sm (j) : k j < w j := (Nat.floor_lt (posu j)).mpr
        (mul_lt_of_lt_one_right (pos j) (Int.fract_lt_one t))
      have h (j) : (k j : ℝ) + δ ≤ w j * u ∧ w j * u ≤ (k j : ℝ) + 1 - δ := by
        have g : δ ≤ sep (w j * u) := (translate _ _).symm ▸ ht j
        obtain ⟨x,y⟩ := le_min_iff.mp g
        unfold Int.fract at x y
        rw [← Int.natCast_floor_eq_floor (posu j), Int.cast_natCast] at x y
        unfold k
        constructor <;> linarith
      obtain ⟨i,j,g⟩ := extremal _ pos (fun a => (k a : ℝ)) δ u
        (fun j => (h j).1) (fun j => (h j).2)
      refine ⟨i,j,k i + k j + 1,by omega,by have := sm i; have := sm j; omega,fun a => ?_⟩
      push_cast
      rw [show ((k i : ℝ) + k j + 1) * w a / ((w i : ℝ) + w j) =
        w a * (((k i : ℝ) + k j + 1) / ((w i : ℝ) + w j)) by ring]
      apply sep_bound (z:=(k a : ℤ)) hd
      · simpa using (g a).1
      · simpa using (g a).2
    · refine ⟨a,a,1,le_rfl,by have := hw a; omega,fun j => ?_⟩
      exact (le_of_not_gt hd).trans (le_min (Int.fract_nonneg _)
        (sub_nonneg.mpr (Int.fract_lt_one _).le))
  · rintro ⟨i,j,m,hm,_,g⟩
    refine ⟨(m : ℝ) / ((w i : ℝ) + w j),div_pos (by exact_mod_cast hm) (add_pos (pos i) (pos j)),fun k => ?_⟩
    rw [← mul_div_assoc, mul_comm]
    exact g k
end RacePolytope

open Finset
namespace RacePolytope
variable {n : ℕ} (w : Fin n → ℕ)
theorem primitive (hg : univ.gcd w = 1) :
    ∃ B : (Fin n → ℤ) →ₗ[ℤ] ℤ, B (fun i => (w i : ℤ)) = 1 := by
  let v : Fin n → ℤ := fun i => w i
  let I := Ideal.span (Set.range v)
  let g := Submodule.IsPrincipal.generator I
  have h : g.natAbs ∣ univ.gcd w := by
    apply Finset.dvd_gcd
    intro i _
    have he : g ∣ v i := (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp
      (Ideal.subset_span (Set.mem_range_self i))
    simpa [v] using Int.natAbs_dvd_natAbs.mpr he
  rw [hg] at h
  have b : (1 : ℤ) ∈ I := (Submodule.IsPrincipal.mem_iff_generator_dvd I).mpr
    (Int.natAbs_dvd_natAbs.mp (by simpa using h))
  obtain ⟨c,hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp b
  exact ⟨{ toFun := fun x => ∑ i, c i * x i
           map_add' := by intros; simp [mul_add,sum_add_distrib]
           map_smul' := by intros; simp [mul_sum,mul_left_comm] },hc⟩
theorem projection (hg : univ.gcd w = 1) :
    ∃ U : ((Fin n → ℤ) →ₗ[ℤ] (Fin (n - 1) → ℤ)),
      Function.Surjective U ∧
      ∀ x : Fin n → ℤ, (U x = 0 ↔ ∃ c : ℤ, ∀ j, x j = c * (w j : ℤ)) := by
  let v : Fin n → ℤ := fun i => w i
  obtain ⟨B,h⟩ := primitive w hg
  change B v = 1 at h
  have sur : B.range = ⊤ := LinearMap.range_eq_top.mpr fun x => ⟨x • v,by rw [map_smul,h, smul_eq_mul,mul_one]⟩
  have rk : Module.finrank ℤ (LinearMap.ker B) = n - 1 := by
    have e := B.finrank_range_add_finrank_ker
    rw [sur] at e
    simp at e
    omega
  let e := (Module.finBasisOfFinrankEq ℤ (LinearMap.ker B) rk).equivFun
  let P : (Fin n → ℤ) →ₗ[ℤ] LinearMap.ker B :=
    (LinearMap.id - B.smulRight v).codRestrict _ (by
      intro x
      change B (x - B x • v) = 0
      rw [map_sub,map_smul,h,smul_eq_mul,mul_one,sub_self])
  have xp (x) : (P x).val = x - B x • v := rfl
  refine ⟨e.toLinearMap.comp P,?_,?_⟩
  · intro y
    obtain ⟨z,rfl⟩ := e.surjective y
    refine ⟨z.val,congrArg e (show P z.val = z from ?_)⟩
    apply Subtype.ext
    rw [xp,show B z.val = 0 from z.property,zero_smul,sub_zero]
  · intro x
    change e (P x) = 0 ↔ _
    rw [map_eq_zero_iff e e.injective]
    constructor
    · intro hx
      have hu : x = B x • v := sub_eq_zero.mp ((xp x).symm.trans (by rw [hx];rfl))
      exact ⟨B x,fun j => congrFun hu j⟩
    · rintro ⟨c,hc⟩
      have hu : x = c • v := funext hc
      apply Subtype.ext
      rw [xp,hu]
      rw [map_smul,h,smul_eq_mul,mul_one,sub_self]
      rfl
end RacePolytope

open Finset
namespace RacePolytope
variable {n : ℕ} (w : Fin n → ℕ)
variable {m : ℕ} (U : (Fin n → ℤ) →ₗ[ℤ] (Fin m → ℤ))
theorem mat (x : Fin n → ℤ) (r) :
    ∑ j, (x j : ℝ) * (U (Pi.single j 1) r : ℝ) = (U x r : ℝ) := by
  have e : ∑ j, x j • (Pi.single j 1 : Fin n → ℤ) = x := by
    ext k
    simp [sum_apply,Pi.single_apply,ite_mul,mul_ite]
  have f := congrArg (fun z => U z r) e
  simp only [map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul] at f
  exact_mod_cast f

theorem lift (sur : Function.Surjective U)
    (ker : ∀ x, U x = 0 ↔ ∃ c : ℤ, ∀ j, x j = c * (w j : ℤ))
    (a : Fin n → ℝ) (y : Fin m → ℤ)
    (ha : ∀ r, (∑ j, a j * (U (Pi.single j 1) r : ℝ)) = (y r : ℝ)) :
    ∃ t : ℝ, ∃ z : Fin n → ℤ, ∀ i, a i = z i + w i * t := by
  choose s hs using fun r => sur (Pi.single r 1)
  have h (j : Fin n) : U ((Pi.single j 1 : Fin n → ℤ) -
      ∑ r, U (Pi.single j 1) r • s r) = 0 := by
    rw [map_sub, map_sum, sub_eq_zero]
    ext k
    simp only [map_smul,hs,sum_apply,Pi.smul_apply,smul_eq_mul]
    simp [Pi.single_apply,mul_ite]
  choose c hc using fun j => (ker _).mp (h j)
  let z : Fin n → ℤ := fun i => ∑ r, y r * s r i
  refine ⟨∑ j, a j * (c j : ℝ),z,fun i => ?_⟩
  have e (j : Fin n) : (if j = i then (1 : ℝ) else 0) =
      (∑ r, (U (Pi.single j 1) r : ℝ) * (s r i : ℝ)) + (w i : ℝ) * (c j : ℝ) := by
    have f := sub_eq_iff_eq_add'.mp (show (if j = i then (1 : ℤ) else 0) -
        ∑ r, U (Pi.single j 1) r * s r i = w i * (c j : ℤ) by
      simpa [Pi.single_apply,sum_apply,eq_comm,mul_comm] using hc j i)
    exact_mod_cast f
  calc
    _ = ∑ j, a j * (if j = i then (1 : ℝ) else 0) := by simp [mul_ite]
    _ = _ := by
      simp_rw [e,mul_add,mul_sum,←mul_assoc]
      rw [sum_add_distrib,sum_comm]
      unfold z
      push_cast
      simp_rw [←sum_mul,ha]
      congr 1
      exact sum_congr rfl fun j _ => by ring
end RacePolytope

open Finset RacePolytope
theorem Conjectures.LonelyRunner.RationalAttainmentAndZonotopeDuality : (by
  classical
  let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
  exact
    (∀ (n : ℕ), 1 ≤ n → ∀ w : Fin n → ℕ, (∀ j : Fin n, 0 < w j) → ∀ δ : ℝ,
      ((∃ t : ℝ, 0 < t ∧ ∀ k : Fin n, δ ≤ ρ ((w k : ℝ) * t)) ↔
        (∃ (i j : Fin n) (m : ℕ), 1 ≤ m ∧ m < w i + w j ∧
          ∀ k : Fin n, δ ≤ ρ ((m : ℝ) * (w k : ℝ) / ((w i : ℝ) + (w j : ℝ)))))) ∧
    (∀ (n : ℕ), 2 ≤ n → ∀ w : Fin n → ℕ, (∀ j : Fin n, 0 < w j) → Finset.univ.gcd w = 1 →
      (∃ U : ((Fin n → ℤ) →ₗ[ℤ] (Fin (n - 1) → ℤ)),
        Function.Surjective U ∧
        ∀ x : Fin n → ℤ, (U x = 0 ↔ ∃ c : ℤ, ∀ j : Fin n, x j = c * (w j : ℤ))) ∧
      (∀ (U : ((Fin n → ℤ) →ₗ[ℤ] (Fin (n - 1) → ℤ))),
        Function.Surjective U →
        (∀ x : Fin n → ℤ, (U x = 0 ↔ ∃ c : ℤ, ∀ j : Fin n, x j = c * (w j : ℤ))) →
        ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
        ((∃ t : ℝ, 0 < t ∧ ∀ j : Fin n, δ ≤ ρ ((w j : ℝ) * t)) ↔
          (∃ (lam : Fin n → ℝ) (y : Fin (n - 1) → ℤ),
            (∀ j : Fin n, δ ≤ lam j ∧ lam j ≤ 1 - δ) ∧
            ∀ r : Fin (n - 1),
              (∑ j : Fin n, lam j * (U (Pi.single j 1) r : ℝ)) = (y r : ℝ)))))) := by
  classical
  constructor
  · exact fun _ hn w => attain w hn
  intro n _ w _ hg
  refine ⟨projection w hg,?_⟩
  intro U sur ker δ hd _
  constructor
  · rintro ⟨t,_,ht⟩
    let v : Fin n → ℤ := fun j => w j
    let b : Fin n → ℤ := fun j => ⌊(w j : ℝ) * t⌋
    have zero : U v = 0 := (ker _).mpr ⟨1,fun i => (one_mul _).symm⟩
    refine ⟨fun j => Int.fract (w j * t),-U b,?_,?_⟩
    · intro j
      have g := le_min_iff.mp (ht j)
      exact ⟨g.1,by linarith [g.2]⟩
    · intro r
      have e := mat U v r
      rw [zero] at e
      simp only [v,Pi.zero_apply,Int.cast_natCast,Int.cast_zero] at e
      change (∑ j, ((w j : ℝ) * t - (b j : ℝ)) * (U (Pi.single j 1) r : ℝ)) = _
      simp_rw [sub_mul,mul_comm (w _ : ℝ) t,mul_assoc t]
      rw [sum_sub_distrib,← mul_sum,e,mat]
      simp
  · rintro ⟨a,y,h,g⟩
    obtain ⟨t,z,e⟩ := RacePolytope.lift w U sur ker a y g
    refine ⟨Int.fract t + 1,by linarith [Int.fract_nonneg t],fun j => ?_⟩
    change δ ≤ sep _
    have shift : sep (w j * (Int.fract t + 1)) = sep (w j * Int.fract t) := by
      unfold sep
      rw [mul_add,mul_one,← Int.cast_natCast (R:=ℝ) (w j), Int.fract_add_intCast]
    rw [shift,translate]
    apply sep_bound (z:=-z j) hd
    · push_cast
      linarith [(h j).1, e j]
    · push_cast
      linarith [(h j).2, e j]
