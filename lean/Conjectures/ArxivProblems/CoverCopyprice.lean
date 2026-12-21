import Mathlib

open Finset
set_option maxHeartbeats 550000 in

theorem Conjectures.ArxivProblems.CoverCopyprice : (∀ n : ℕ,
letI := Classical.propDecidable
let U := (Finset.univ : Finset (Fin n))
let S := U.powerset
let hit := fun (H : Finset (Finset (Fin n))) (X : Finset (Fin n)) => ∃ E ∈ H, E ⊆ X
∀ (m : ℕ) (q : ℝ) (H : Finset (Finset (Fin n))) (G : Finset (Finset (Fin n × Fin m))),
0 < m → 0 < q → ∅ ∉ G →
(∀ E ∈ H, ∀ f : Fin n → Fin m, ∃ T ∈ G, T ⊆ E.image (fun i => (i,f i))) →
∃ D ∈ S.powerset, ∅ ∉ D ∧ (∀ E ∈ H, hit D E) ∧
  (∑ T ∈ D, ((m:ℝ)*q)^T.card) ≤ ∑ T ∈ G, q^T.card) := by
  classical
  intro n U S hit m q H G hm hq he hc
  let good := fun (f : Fin n → Fin m) (T : Finset (Fin n × Fin m)) => ∀ z ∈ T, f z.1 = z.2
  let F := (univ : Finset (Fin n → Fin m))
  let W f := ∑ T ∈ G.filter (good f), ((m:ℝ)*q)^T.card
  have inj (f) (T : Finset (Fin n × Fin m)) (h : good f T) : Set.InjOn Prod.fst (↑T : Set (Fin n × Fin m)) := by
    intro x hx y hy eq
    exact Prod.ext eq ((h x hx).symm.trans ((congrArg f eq).trans (h y hy)))
  have bound (T : Finset (Fin n × Fin m)) :
      (∑ f ∈ F.filter (fun f => good f T), ((m:ℝ)*q)^T.card) ≤ (m:ℝ)^n * q^T.card := by
    let R := F.filter (fun f => good f T)
    by_cases hr : R.Nonempty
    · obtain ⟨f,hf⟩ := hr
      have ht : (T.image Prod.fst).card = T.card := card_image_of_injOn (inj f T (mem_filter.mp hf).2)
      have hk : T.card ≤ n := by
        rw [←ht]
        simpa using card_le_univ (T.image Prod.fst)
      let V := U \ T.image Prod.fst
      have hv : V.card = n - T.card := by
        rw [card_sdiff_of_subset (show T.image Prod.fst ⊆ U from subset_univ _),ht]
        simp [U]
      have hcard : R.card ≤ m^(n-T.card) := by
        have hl : R.card ≤ (univ : Finset (↥V → Fin m)).card := by
          apply card_le_card_of_injOn (fun g j => g j.1)
          · exact fun _ _ => mem_univ _
          intro g hg l hl e
          funext j
          by_cases hj : j ∈ T.image Prod.fst
          · obtain ⟨z,hz,rfl⟩ := mem_image.mp hj
            exact ((mem_filter.mp hg).2 z hz).trans ((mem_filter.mp hl).2 z hz).symm
          exact congrFun e ⟨j,mem_sdiff.mpr ⟨mem_univ _,hj⟩⟩
        simpa [card_univ,Fintype.card_fun,Fintype.card_coe,hv] using hl
      have cr : (R.card:ℝ) ≤ (m:ℝ)^(n-T.card) := by exact_mod_cast hcard
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right cr (by positivity : 0 ≤ ((m:ℝ)*q)^T.card)).trans_eq (by
        rw [mul_pow,←mul_assoc,←pow_add,Nat.sub_add_cancel hk])
    unfold R at hr
    rw [not_nonempty_iff_eq_empty.mp hr,sum_empty]
    positivity
  have hw : ∑ f ∈ F, W f ≤ (m:ℝ)^n * ∑ T ∈ G, q^T.card := by
    simp only [W,sum_filter]
    rw [sum_comm,mul_sum]
    exact sum_le_sum fun T _ => by simpa only [sum_filter] using bound T
  obtain ⟨f,_,hmin⟩ := exists_min_image F W ⟨fun _ => ⟨0,hm⟩,mem_univ _⟩
  have hW : W f ≤ ∑ T ∈ G, q^T.card := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (m:ℝ)^n)
    simpa [sum_const,nsmul_eq_mul,F,Fintype.card_fun] using (sum_le_sum hmin).trans hw
  refine ⟨(G.filter (good f)).image (fun T => T.image Prod.fst),mem_powerset.mpr
    (fun _ _ => mem_powerset.mpr (subset_univ _)),?_,?_,?_⟩
  · intro h
    obtain ⟨T,ht,e⟩ := mem_image.mp h
    exact he (image_eq_empty.mp e ▸ (mem_filter.mp ht).1)
  · intro E hE
    obtain ⟨T,ht,hs⟩ := hc E hE f
    have hpair (x) (hx : x ∈ T) : x.1 ∈ E ∧ f x.1 = x.2 := by
      letI := Classical.propDecidable
      obtain ⟨y,hy,rfl⟩ := mem_image.mp (hs hx)
      exact ⟨hy,rfl⟩
    have hT : T ∈ G.filter (good f) := mem_filter.mpr ⟨ht,fun x hx => (hpair x hx).2⟩
    refine ⟨_,mem_image_of_mem _ hT,?_⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (hpair x hx).1
  apply le_trans _ hW
  apply le_trans (sum_image_le_of_nonneg (fun _ _ => by positivity))
  apply sum_le_sum
  intro T ht
  rw [card_image_of_injOn (inj f T (mem_filter.mp ht).2)]
