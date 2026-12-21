import Conjectures.ArxivProblems.PointwiseLinear.LawTools

noncomputable section
open Filter
open scoped Classical
namespace Multi

namespace Law
variable {ι α : Type} [Fintype ι] [DecidableEq ι]

def dpi {A : ι → Type} (P : ∀ i, Law (A i)) : Law (∀ i, A i) := by
  refine ⟨(i : ι) → (P i).ι, fun x => ∏ i, (P i).mass (x i), ?_, ?_, fun x i => (P i).out (x i)⟩
  · exact fun x => Finset.prod_nonneg fun i _ => (P i).nonneg _
  · rw [← Fintype.prod_sum (fun i => (P i).mass)]
    simp only [Law.total, Finset.prod_const_one]

theorem expect_dpi_prod {A : ι → Type} (P : ∀ i, Law (A i)) (f : ∀ i, A i → ℝ) :
    (dpi P).expect (fun x => ∏ i, f i (x i)) = ∏ i, (P i).expect (f i) := by
  change (∑ x : ∀ i, (P i).ι, (∏ i, (P i).mass (x i)) * ∏ i, f i ((P i).out (x i))) = _
  unfold expect
  rw [Fintype.prod_sum (fun i j => (P i).mass j * f i ((P i).out j))]
  exact Finset.sum_congr rfl fun _ _ => Finset.prod_mul_distrib.symm

theorem mem_support_pi (P : ι → Law α) (x : ι → α) :
    x ∈ (Law.pi P).support ↔ ∀ i, x i ∈ (P i).support := by
  constructor
  · rintro ⟨s,rfl⟩ i
    exact ⟨s i,rfl⟩
  · intro h
    choose s hs using h
    exact ⟨s,funext hs⟩

theorem expect_pi_update (P : ι → Law α) (j : ι) (f : (ι → α) → ℝ) :
    (Law.pi P).expect f =
      (Law.pi P).expect (fun x => (P j).expect (fun a => f (Function.update x j a))) := by
  let sw : ((∀ i, (P i).ι) × (P j).ι) → ((∀ i, (P i).ι) × (P j).ι) :=
    fun z => (Function.update z.1 j z.2, z.1 j)
  have hi : Function.Involutive sw := by
    rintro ⟨x,a⟩
    simp [sw, Function.update_idem, Function.update_eq_self]
  have hprod (x : ∀ i, (P i).ι) (a : (P j).ι) :
      (∏ i, (P i).mass (x i)) * (P j).mass a =
        (∏ i, (P i).mass (Function.update x j a i)) * (P j).mass (x j) := by
    rw [← Finset.mul_prod_erase _ (fun i => (P i).mass (x i)) (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ (fun i => (P i).mass (Function.update x j a i)) (Finset.mem_univ j),
      Function.update_self, mul_right_comm, mul_right_comm ((P j).mass a)]
    have hm : (∏ i ∈ Finset.univ.erase j, (P i).mass (Function.update x j a i)) =
        ∏ i ∈ Finset.univ.erase j, (P i).mass (x i) := by
      exact Finset.prod_congr rfl fun i h => by rw [Function.update_of_ne (Finset.mem_erase.mp h).1]
    rw [hm, mul_comm ((P j).mass a)]
  have ho (x : ∀ i, (P i).ι) (a : (P j).ι) :
      (fun i => (P i).out (Function.update x j a i)) =
        Function.update (fun i => (P i).out (x i)) j ((P j).out a) := by
    funext i
    by_cases e : i = j
    · subst i
      simp
    · simp [Function.update_of_ne e]
  let R := (Law.pi P).prod (P j)
  have he : R.expect (fun z => f (Function.update z.1 j z.2)) =
      R.expect (fun z => f z.1) := by
    unfold expect
    refine Fintype.sum_equiv (Function.Involutive.toPerm sw hi) _ _ ?_
    rintro ⟨x,a⟩
    change ((∏ i, (P i).mass (x i)) * (P j).mass a) *
        f (Function.update (fun i => (P i).out (x i)) j ((P j).out a)) =
      ((∏ i, (P i).mass (Function.update x j a i)) * (P j).mass (x j)) *
        f (fun i => (P i).out (Function.update x j a i))
    rw [hprod, ho]
  unfold R at he
  rw [expect_prod, expect_prod] at he
  simpa only [expect_const] using he.symm

theorem expect_pi_prod (P : ι → Law α) (f : ι → α → ℝ) :
    (Law.pi P).expect (fun x => ∏ i, f i (x i)) = ∏ i, (P i).expect (f i) := by
  exact expect_dpi_prod (A := fun _ => α) P f

theorem expect_pi_map {β : Type} (P : ι → Law α) (u : ι → α → β)
    (f : (ι → β) → ℝ) : (Law.pi (fun i => (P i).map (u i))).expect f =
      (Law.pi P).expect (fun x => f (fun i => u i (x i))) := by
  rfl

theorem Close.pi {P Q : ι → Law α} {ε : ι → ℝ} (h : ∀ i, (P i).Close (Q i) (ε i)) :
    (Law.pi P).Close (Law.pi Q) (∑ i, ε i) := by
  intro f hf
  let X := Law.pi P
  let Y := Law.pi Q
  let mix (s : Finset ι) (x y : ι → α) := fun i => if i ∈ s then x i else y i
  let avg (s : Finset ι) := X.expect (fun x => Y.expect (fun y => f (mix s x y)))
  have step (s : Finset ι) (i : ι) (hi : i ∉ s) :
      |avg (insert i s) - avg s| ≤ ε i := by
    let G (x y : ι → α) (a : α) := f (Function.update (mix s x y) i a)
    have left : avg (insert i s) = X.expect (fun x => Y.expect (fun y =>
        (P i).expect (G x y))) := by
      unfold avg X
      rw [expect_pi_update P i (fun x => Y.expect (fun y => f (mix (insert i s) x y)))]
      refine (Law.pi P).expect_congr fun x _ => ?_
      rw [(P i).expect_swap Y (fun a y => f (mix (insert i s) (Function.update x i a) y))]
      refine Y.expect_congr fun y _ => (P i).expect_congr fun a _ => congrArg f ?_
      funext k
      by_cases e : k = i
      · subst k
        simp [mix]
      · simp [mix, e, Function.update_of_ne]
    have right : avg s = X.expect (fun x => Y.expect (fun y => (Q i).expect (G x y))) := by
      refine X.expect_congr fun x _ => ?_
      unfold Y
      rw [expect_pi_update Q i (fun y => f (mix s x y))]
      refine (Law.pi Q).expect_congr fun y _ => (Q i).expect_congr fun a _ => congrArg f ?_
      funext k
      by_cases e : k = i
      · subst k
        simp [mix,hi]
      · simp [mix,e,Function.update_of_ne]
    rw [left, right, ← X.expect_sub]
    refine X.abs_expect_le_of_bound ?_
    intro x _
    rw [← Y.expect_sub]
    exact Y.abs_expect_le_of_bound fun y _ => h i _ (fun _ => hf _)
  have run (s : Finset ι) : |avg s - avg ∅| ≤ ∑ i ∈ s, ε i := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (abs_sub_le _ (avg s) _).trans (add_le_add (step s i hi) ih)
  simpa only [avg, mix, Finset.mem_univ, ite_true, Finset.notMem_empty, ite_false,
    expect_const, X, Y] using run Finset.univ

theorem Close.pi_shift [AddCommGroup α] (P : ι → Law α) (t : ι → α) {ε : ℝ}
    (h : ∀ i, ((P i).shift (t i)).Close (P i) ε) :
    ((Law.pi P).shift t).Close (Law.pi P) ((Fintype.card ι:ℝ)*ε) := by
  intro f hf
  have hs := Close.pi (P := fun i => (P i).shift (t i)) (Q := P)
    (ε := fun _ => ε) h f hf
  simpa only [Pi.add_def, Law.shift, expect_map, expect_pi_map, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] using hs

private def piSplit {m n : ℕ} (A : Fin (m+n) → Type) :
    ((i : Fin (m+n)) → A i) ≃ (((i : Fin m) → A (Fin.castAdd n i)) ×
      ((i : Fin n) → A (Fin.natAdd m i))) where
  toFun x := (fun i => x (Fin.castAdd n i), fun i => x (Fin.natAdd m i))
  invFun z := Fin.addCases z.1 z.2
  left_inv x := funext (Fin.addCases_castAdd_natAdd x)
  right_inv _ := Prod.ext (funext (fun i => Fin.addCases_left i))
    (funext (fun i => Fin.addCases_right i))

theorem expect_pi_append {m n : ℕ} (P : Fin (m+n) → Law α) (f : (Fin (m+n) → α) → ℝ) :
    (Law.pi P).expect f =
    (Law.pi (fun i : Fin m => P (Fin.castAdd n i))).expect (fun x =>
      (Law.pi (fun i : Fin n => P (Fin.natAdd m i))).expect (fun y => f (Fin.append x y))) := by
  let Q := Law.pi (fun i : Fin m => P (Fin.castAdd n i))
  let R := Law.pi (fun i : Fin n => P (Fin.natAdd m i))
  rw [← Q.expect_prod R (fun z => f (Fin.append z.1 z.2))]
  unfold expect
  refine Fintype.sum_equiv (piSplit (fun i => (P i).ι)) _ _ fun x => ?_
  have h : (∏ i, (P i).mass (x i)) * f (fun i => (P i).out (x i)) =
      ((∏ i : Fin m, (P (Fin.castAdd n i)).mass (x (Fin.castAdd n i))) *
        (∏ i : Fin n, (P (Fin.natAdd m i)).mass (x (Fin.natAdd m i)))) *
        f (Fin.append (fun i : Fin m => (P (Fin.castAdd n i)).out (x (Fin.castAdd n i)))
          (fun i : Fin n => (P (Fin.natAdd m i)).out (x (Fin.natAdd m i)))) := by
    rw [Fin.prod_univ_add, Fin.append_castAdd_natAdd (f := fun i => (P i).out (x i))]
  exact h

theorem expect_pi_cons {n : ℕ} (P : Fin (n+1) → Law α) (f : (Fin (n+1) → α) → ℝ) :
    (Law.pi P).expect f = (P 0).expect (fun a =>
      (Law.pi (fun i : Fin n => P i.succ)).expect (fun x => f (Fin.cons a x))) := by
  let R := Law.pi (fun i : Fin n => P i.succ)
  rw [← (P 0).expect_prod R (fun z => f (Fin.cons z.1 z.2))]
  unfold expect
  refine Fintype.sum_equiv (Fin.consEquiv (fun i => (P i).ι)).symm _ _ fun x => ?_
  have h : (∏ i, (P i).mass (x i)) * f (fun i => (P i).out (x i)) =
      ((P 0).mass (x 0) * ∏ i : Fin n, (P i.succ).mass (x i.succ)) *
        f (Fin.cons ((P 0).out (x 0)) (fun i : Fin n => (P i.succ).out (x i.succ))) := by
    rw [Fin.prod_univ_succ]
    exact congrArg (fun z => _ * f z) (Fin.cons_self_tail (fun i => (P i).out (x i))).symm
  exact h
end Law

end Multi
