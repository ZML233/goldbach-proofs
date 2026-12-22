import Mathlib
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in

theorem Conjectures.QuadraticPrimes.AtgTripleGap : (by
  classical
  exact let S := fun (E : Finset ℕ) (d : ℕ) => (E.filter fun n => d ∣ n^2 + 1).card
    ∃ A B : Finset ℕ, A.card = 4 ∧ B.card = 4 ∧ Disjoint A B ∧
      (∀ n ∈ A ∪ B, 0 < n ∧ Even n ∧ n ≤ 710) ∧
      (∀ d ∈ Finset.Icc 1 256, S A d = S B d) ∧
      S A (5*13*17) = 0 ∧ S B (5*13*17) = 1 ∧
      (A.filter fun n => Nat.Prime (n^2+1)).card = 1 ∧
      (B.filter fun n => Nat.Prime (n^2+1)).card = 2) := by
  dsimp only
  refine ⟨{704,658,608,710},{2,60,4,642},by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,by decide +kernel,by decide +kernel,?_,?_⟩
  · intro d hd
    have h : ∀ i : Fin 256,
        (({704,658,608,710} : Finset ℕ).filter (fun n => (i.val+1) ∣ n^2+1)).card =
        (({2,60,4,642} : Finset ℕ).filter (fun n => (i.val+1) ∣ n^2+1)).card := by decide +kernel
    obtain ⟨a,b⟩ := Finset.mem_Icc.mp hd
    simpa only [Nat.sub_add_cancel a] using h ⟨d-1,by omega⟩
  · have p704 : Nat.Prime (704^2+1) := by norm_num
    have p658 : ¬ Nat.Prime (658^2+1) := by norm_num
    have p608 : ¬ Nat.Prime (608^2+1) := by norm_num
    have p710 : ¬ Nat.Prime (710^2+1) := by norm_num
    simp only [Finset.filter_insert,Finset.filter_singleton,p704,p658,p608,p710,ite_false,ite_true]
    decide
  · have p2 : Nat.Prime (2^2+1) := by norm_num
    have p60 : ¬ Nat.Prime (60^2+1) := by norm_num
    have p4 : Nat.Prime (4^2+1) := by norm_num
    have p642 : ¬ Nat.Prime (642^2+1) := by norm_num
    simp only [Finset.filter_insert,Finset.filter_singleton,p2,p60,p4,p642,ite_false,ite_true]
    decide
