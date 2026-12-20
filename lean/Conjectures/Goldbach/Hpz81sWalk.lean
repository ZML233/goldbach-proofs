import Mathlib

open Finset

open scoped Pointwise

private lemma inter_card_ge {p : ℕ} [NeZero p] (A B : Finset (ZMod p)) :
    A.card + B.card - p ≤ (A ∩ B).card := by
  classical
  have h := Finset.card_union_add_card_inter A B
  have h2 : (A ∪ B).card ≤ p := by
    have h3 := Finset.card_le_univ (A ∪ B)
    rwa [ZMod.card] at h3
  omega

private lemma growth {p : ℕ} [Fact p.Prime] [NeZero p] (S A B : Finset (ZMod p))
    (hA : A.Nonempty) (hS : S.Nonempty) (hS3 : 2 * p + 1 < 3 * S.card)
    (hB : 2 * S.card - p ≤ B.card) (hle : A.card + S.card - 1 ≤ p) :
    A.card + (3 * S.card - (2 * p + 1)) ≤ ((A + S) ∩ B).card := by
  classical
  have hp : p.Prime := Fact.out
  have hcd := ZMod.cauchy_davenport hp hA hS
  rw [min_eq_right hle] at hcd
  have hinter := inter_card_ge (A + S) B
  have hSpos : 1 ≤ S.card := Finset.card_pos.mpr hS
  omega

private lemma saturate {p : ℕ} [Fact p.Prime] [NeZero p] (S A B : Finset (ZMod p))
    (hA : A.Nonempty) (hS : S.Nonempty) (hgt : p < A.card + S.card - 1) :
    (A + S) ∩ B = B := by
  classical
  have hp : p.Prime := Fact.out
  have hcd := ZMod.cauchy_davenport hp hA hS
  rw [min_eq_left (le_of_lt hgt)] at hcd
  have hle : (A + S).card ≤ p := by
    have h := Finset.card_le_univ (A + S)
    rwa [ZMod.card] at h
  have heq : (A + S).card = Fintype.card (ZMod p) := by
    rw [ZMod.card]
    omega
  rw [Finset.eq_univ_of_card (A + S) heq, Finset.univ_inter]

theorem Conjectures.Goldbach.Hpz81sWalk : ((by
  classical
  exact
    ∀ (p : ℕ) [Fact p.Prime] (S : Finset (ZMod p)), 2*p+1 < 3*S.card →
    ∀ d : ZMod p, let V := fun x : ZMod p => x ∈ S ∧ x+d ∈ S;
      ∀ x y, V x → V y →
        ∃ (k : ℕ) (a : ℕ → ZMod p), k * (3*S.card-(2*p+1)) ≤ 2*p ∧
          a 0 = x ∧ a k = y ∧ (∀ i ≤ k, V (a i)) ∧
          ∀ i < k, a (i+1) - a i ∈ S)) := by
  intro p hp S hS d
  dsimp only
  intro x y hx hy
  obtain ⟨hxS, hxD⟩ := hx
  obtain ⟨hyS, hyD⟩ := hy
  have hpp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hpp.two_le
  haveI : NeZero p := ⟨hpp.ne_zero⟩
  set s : ℕ := S.card with hsdef
  set m : ℕ := 3 * s - (2 * p + 1) with hmdef
  have hmpos : 0 < m := by omega
  have hsle : s ≤ p := by
    rw [hsdef]
    have h := Finset.card_le_univ S
    rwa [ZMod.card] at h
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  set Vf : Finset (ZMod p) := S.filter (fun z => z + d ∈ S) with hVf
  have hmemVf : ∀ z : ZMod p, z ∈ Vf ↔ z ∈ S ∧ z + d ∈ S := by
    intro z
    rw [hVf]
    simp
  have hxV : x ∈ Vf := (hmemVf x).mpr ⟨hxS, hxD⟩
  have hyV : y ∈ Vf := (hmemVf y).mpr ⟨hyS, hyD⟩
  set T : Finset (ZMod p) := S.image (fun z : ZMod p => z - d) with hT
  have hTcard : T.card = S.card := by
    rw [hT]
    exact Finset.card_image_of_injective S (fun a b h => by
      have := congrArg (fun z => z + d) h
      simpa using this)
  have hVfeq : Vf = S ∩ T := by
    ext z
    rw [hmemVf, Finset.mem_inter]
    constructor
    · rintro ⟨hzS, hzd⟩
      refine ⟨hzS, ?_⟩
      rw [hT]
      exact Finset.mem_image.mpr ⟨z + d, hzd, by ring⟩
    · rintro ⟨hzS, hzT⟩
      refine ⟨hzS, ?_⟩
      rw [hT] at hzT
      obtain ⟨w, hwS, hw⟩ := Finset.mem_image.mp hzT
      have hw' : w = z + d := by rw [← hw]; ring
      rwa [hw'] at hwS
  have hVcard : 2 * s - p ≤ Vf.card := by
    have h := inter_card_ge S T
    rw [hTcard] at h
    rw [hVfeq]
    omega
  set reach : ℕ → Finset (ZMod p) :=
    fun n => Nat.rec ({x} : Finset (ZMod p)) (fun _ A => (A + S) ∩ Vf) n with hreachdef
  have reach0 : reach 0 = {x} := by
    rw [hreachdef]
    rfl
  have reachstep : ∀ n, reach (n + 1) = (reach n + S) ∩ Vf := by
    intro n
    rw [hreachdef]
  have hsubVf : ∀ n, reach n ⊆ Vf := by
    intro n
    cases n with
    | zero =>
      rw [reach0]
      intro z hz
      rw [Finset.mem_singleton] at hz
      rw [hz]
      exact hxV
    | succ n =>
      rw [reachstep]
      exact Finset.inter_subset_right
  have reach_chain : ∀ n (z : ZMod p), z ∈ reach n →
      ∃ a : ℕ → ZMod p, a 0 = x ∧ a n = z ∧ (∀ i ≤ n, a i ∈ Vf) ∧
        (∀ i < n, a (i + 1) - a i ∈ S) := by
    intro n
    induction n with
    | zero =>
      intro z hz
      rw [reach0] at hz
      rw [Finset.mem_singleton] at hz
      rw [hz]
      refine ⟨fun _ => x, rfl, rfl, ?_, ?_⟩
      · intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        exact hxV
      · intro i hi
        omega
    | succ n ih =>
      intro z hz
      rw [reachstep] at hz
      obtain ⟨hzAS, hzV⟩ := Finset.mem_inter.mp hz
      obtain ⟨u, hu, t, ht, hut⟩ := Finset.mem_add.mp hzAS
      obtain ⟨b, hb0, hbn, hbmem, hbstep⟩ := ih u hu
      refine ⟨fun i => if i ≤ n then b i else z, ?_, ?_, ?_, ?_⟩
      · show (if 0 ≤ n then b 0 else z) = x
        simp [hb0]
      · show (if n + 1 ≤ n then b (n + 1) else z) = z
        rw [ite_eq_right (by omega : ¬ (n + 1 ≤ n))]
      · intro i hi
        change (if i ≤ n then b i else z) ∈ Vf
        by_cases hin : i ≤ n
        · rw [ite_eq_left hin]
          exact hbmem i hin
        · rw [ite_eq_right hin]
          exact hzV
      · intro i hi
        change (if i + 1 ≤ n then b (i + 1) else z) - (if i ≤ n then b i else z) ∈ S
        by_cases hin : i < n
        · rw [ite_eq_left (by omega : i + 1 ≤ n), ite_eq_left (le_of_lt hin)]
          exact hbstep i hin
        · have hie : i = n := by omega
          rw [hie]
          rw [ite_eq_right (by omega : ¬ (n + 1 ≤ n)), ite_eq_left (le_refl n)]
          rw [hbn]
          have hzu : z - u = t := by
            rw [← hut]
            abel
          rw [hzu]
          exact ht
  set D : ℕ := p - s + 1 with hDdef
  set N : ℕ := D / m + 1 with hNdef
  have key : ∀ n ≤ N,
      (∃ j, 1 ≤ j ∧ j ≤ n ∧ reach j = Vf) ∨ 1 + n * m ≤ (reach n).card := by
    intro n
    induction n with
    | zero =>
      intro _
      right
      rw [reach0, Finset.card_singleton]
      simp
    | succ n ih =>
      intro hn
      rcases ih (Nat.le_of_succ_le hn) with ⟨j, hj1, hjn, hje⟩ | hcard
      · exact Or.inl ⟨j, hj1, le_trans hjn (Nat.le_succ n), hje⟩
      · by_cases hle : (reach n).card + s - 1 ≤ p
        · have hne : (reach n).Nonempty := Finset.card_pos.mp (by omega)
          have hgr := growth S (reach n) Vf hne hSne (by rw [← hsdef]; exact hS)
            (by rw [← hsdef]; exact hVcard) hle
          rw [← reachstep n] at hgr
          rw [← hsdef, ← hmdef] at hgr
          right
          have hmul : (n + 1) * m = n * m + m := by ring
          omega
        · have hne : (reach n).Nonempty := Finset.card_pos.mp (by omega)
          have hgt : p < (reach n).card + s - 1 := by omega
          have hsat := saturate S (reach n) Vf hne hSne hgt
          exact Or.inl ⟨n + 1, by omega, le_refl _, (reachstep n).trans hsat⟩
  have hbound : (N + 1) * m ≤ 2 * p := by
    have hdiv : D / m * m ≤ D := Nat.div_mul_le_self D m
    have hmul : (N + 1) * m = D / m * m + 2 * m := by
      rw [hNdef]
      ring
    omega
  rcases key N le_rfl with ⟨j, hj1, hjN, hje⟩ | hcardN
  · have hyj : y ∈ reach j := by rw [hje]; exact hyV
    obtain ⟨a, ha0, haj, hmem, hstep⟩ := reach_chain j y hyj
    refine ⟨j, a, ?_, ha0, haj, ?_, hstep⟩
    · exact le_trans (Nat.mul_le_mul_right m (le_trans hjN (Nat.le_succ N))) hbound
    · intro i hi
      have := hmem i hi
      rwa [hmemVf] at this
  · have hmulN : N * m = D / m * m + m := by
      rw [hNdef]
      ring
    have hdm : D / m * m + D % m = D := by
      rw [mul_comm (D / m) m]
      exact Nat.div_add_mod D m
    have hmodlt : D % m < m := Nat.mod_lt D hmpos
    have hgt : p < (reach N).card + s - 1 := by omega
    have hne : (reach N).Nonempty := Finset.card_pos.mp (by omega)
    have hsat := saturate S (reach N) Vf hne hSne hgt
    have hNV : reach (N + 1) = Vf := (reachstep N).trans hsat
    have hyN : y ∈ reach (N + 1) := by rw [hNV]; exact hyV
    obtain ⟨a, ha0, haN, hmem, hstep⟩ := reach_chain (N + 1) y hyN
    refine ⟨N + 1, a, hbound, ha0, haN, ?_, hstep⟩
    · intro i hi
      have := hmem i hi
      rwa [hmemVf] at this
