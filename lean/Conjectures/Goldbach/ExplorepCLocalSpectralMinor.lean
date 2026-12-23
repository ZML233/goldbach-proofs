import Conjectures.Goldbach.ExplorepCReflectedRectangle
import Mathlib

theorem Conjectures.Goldbach.ExplorepCLocalSpectralMinor : (by
  classical
  exact
    ∀ (N : ℕ) [NeZero N], 8 ≤ N → Even N →
    let I := (Finset.range N).filter (fun m => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ m.Coprime N ∧ (N-m).Prime)
    let B := I.filter (fun m => m.Prime)
    let Q := I.filter (fun m => ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ m = a*b)
    let A := B ∪ Q
    let F := fun (S : Finset ℕ) (χ : DirichletCharacter ℂ N) => ∑ m ∈ S, χ m
    let d := (N.totient : ℝ)
    ∀ q a b : ℕ, 0 < q → q ∣ N → a < q → b < q → (a+b) % q = 0 →
      let L := fun (S : Finset ℕ) (t : ℕ) =>
        (∑ χ : DirichletCharacter ℂ N, F S χ * star (F (I.filter (fun m => m % q = t)) χ)).re
      L A a * L Q b ≠ L A b * L Q a →
        ∃ p ∈ B, p % q = a ∧ (I.filter (fun m => m % q = a ∧ m ∈ Q)).card ≠
          (I.filter (fun m => m % q = b ∧ m ∈ Q)).card) := by
  classical
  intro N _ hN he I B Q A F d q a b hq hdiv ha hb hab L hne
  have hQ : Q ⊆ I := Finset.filter_subset _ _
  have hA : A ⊆ I := Finset.union_subset (Finset.filter_subset _ _) hQ
  let c := fun (S : Finset ℕ) (t : ℕ) => (S.filter (fun m => m % q = t)).card
  have rect : (c A a : ℤ) * c Q b - (c A b : ℤ) * c Q a =
      (c B a : ℤ) * ((c Q b : ℤ) - c Q a) :=
    Conjectures.Goldbach.ExplorepCReflectedRectangle N hN he q a b hq hdiv ha hb hab
  have orth (m n : ℕ) (hm : m ∈ I) (hn : n ∈ I) :
      (∑ χ : DirichletCharacter ℂ N, χ m * star (χ n)) =
        if n = m then (N.totient : ℂ) else 0 := by
    have hu : IsUnit (n : ZMod N) :=
      (ZMod.isUnit_iff_coprime n N).mpr (Finset.mem_filter.mp hn).2.2.2.1
    have hcast : (n : ZMod N) = (m : ZMod N) ↔ n = m := by
      constructor
      · intro hh
        have hn' : n < N := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
        have hm' : m < N := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
        simpa only [ZMod.val_natCast_of_lt hn', ZMod.val_natCast_of_lt hm'] using
          congrArg ZMod.val hh
      · exact fun hh => congrArg (fun k : ℕ => (k : ZMod N)) hh
    rw [← if_congr hcast rfl rfl, ← DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu]
    refine Finset.sum_congr rfl ?_
    intro χ _
    rw [mul_comm, MulChar.star_apply', MulChar.inv_apply_eq_inv']
    congr 1
    apply inv_eq_of_mul_eq_one_right
    rw [← map_mul, ZMod.mul_inv_of_unit _ hu, map_one]
  have count (S : Finset ℕ) (hS : S ⊆ I) (t : ℕ) : L S t = (c S t : ℝ) * d := by
    let J := I.filter (fun n => n % q = t)
    have hs : (∑ χ : DirichletCharacter ℂ N, F S χ * star (F J χ)) =
        (c S t : ℂ) * (N.totient : ℂ) := by
      calc
        _ = ∑ m ∈ S, ∑ n ∈ J, ∑ χ : DirichletCharacter ℂ N, χ m * star (χ n) := by
          simp only [F, star_sum, Finset.sum_mul]
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun m _ => Finset.sum_comm)
        _ = ∑ m ∈ S, if m % q = t then (N.totient : ℂ) else 0 := by
          refine Finset.sum_congr rfl ?_
          intro m hm
          have hmI := hS hm
          calc
            _ = ∑ n ∈ J, if n = m then (N.totient : ℂ) else 0 :=
              Finset.sum_congr rfl (fun n hn => orth m n hmI (Finset.mem_filter.mp hn).1)
            _ = _ := by
              rw [Finset.sum_ite_eq' J m (fun _ => (N.totient : ℂ))]
              simp only [J, Finset.mem_filter, hmI, true_and]
        _ = _ := by
          rw [← Finset.sum_filter (fun m => m % q = t) (fun _ => (N.totient : ℂ)),
            Finset.sum_const, nsmul_eq_mul]
    change (∑ χ : DirichletCharacter ℂ N, F S χ * star (F J χ)).re = _
    rw [hs]
    simp [Complex.mul_re, d]
  rw [count A hA a, count Q hQ b, count A hA b, count Q hQ a] at hne
  have hnz : (c B a : ℤ) * ((c Q b : ℤ) - c Q a) ≠ 0 := by
    rw [← rect, sub_ne_zero]
    intro hh
    have hr : (c A a : ℝ) * c Q b = (c A b : ℝ) * c Q a := by exact_mod_cast hh
    apply hne
    calc
      _ = (c A a : ℝ) * c Q b * d ^ 2 := by ring
      _ = _ := by rw [hr]; ring
  have hpos : 0 < c B a := Nat.pos_of_ne_zero (by
    intro h
    exact hnz (by rw [h]; simp))
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  obtain ⟨hpB, hpa⟩ := Finset.mem_filter.mp hp
  refine ⟨p, hpB, hpa, ?_⟩
  have heq (t : ℕ) : (I.filter (fun m => m % q = t ∧ m ∈ Q)).card = c Q t := by
    apply congrArg Finset.card
    ext m
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨hQ h.1, h.2, h.1⟩⟩
  rw [heq, heq]
  intro h
  exact hnz (by rw [h, sub_self, mul_zero])
