import Mathlib

open Finset

private lemma triple_contra {p : ℕ} [Fact (Nat.Prime p)] (hodd : Odd p)
    {α : Type*} [Fintype α]
    (hcard : Fintype.card α = p - 1)
    (k c : α → ZMod p)
    (hk0 : ∀ a, k a ≠ 0) (hkinj : Function.Injective k)
    (hc0 : ∀ a, c a ≠ 0) (hcinj : Function.Injective c)
    (hd0 : ∀ a, - c a / k a ≠ 0)
    (hdinj : Function.Injective (fun a => - c a / k a)) : False := by
  classical
  set U : Finset (ZMod p) := Finset.univ.filter (fun x => x ≠ 0) with hU
  have hUcard : U.card = p - 1 := by
    have h1 : U = (Finset.univ : Finset (ZMod p)).erase 0 := by
      ext x
      simp only [hU, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      exact ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
  have hW : ∏ x ∈ U, x = -1 := by
    have h1 : ∏ u : (ZMod p)ˣ, ((u : ZMod p)) = -1 := by
      have h := map_prod (Units.coeHom (ZMod p)) (fun u : (ZMod p)ˣ => u) Finset.univ
      have h2 : (↑(∏ u : (ZMod p)ˣ, u) : ZMod p) = -1 := by
        rw [FiniteField.prod_univ_units_id_eq_neg_one]
        simp
      rw [← h2]
      exact h.symm
    have himg : Finset.univ.image (fun u : (ZMod p)ˣ => (u : ZMod p)) = U := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Units.ne_zero u⟩
      · rw [Finset.card_image_of_injective _ (fun u1 u2 h => Units.ext h), Finset.card_univ,
          ZMod.card_units, hUcard]
    rw [← himg]
    exact (Finset.prod_image (s := (Finset.univ : Finset (ZMod p)ˣ))
      (g := fun u : (ZMod p)ˣ => (u : ZMod p)) (f := fun x : ZMod p => x)
      (fun a _ b _ h => Units.ext h)).trans h1
  have hkprod : ∏ a : α, k a = ∏ x ∈ U, x := by
    have himg : Finset.univ.image k = U := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk0 a⟩
      · rw [Finset.card_image_of_injective _ hkinj, Finset.card_univ, hcard, hUcard]
    rw [← himg]
    exact (Finset.prod_image (s := (Finset.univ : Finset α)) (g := k)
      (f := fun x : ZMod p => x) (fun a _ b _ h => hkinj h)).symm
  have hcprod : ∏ a : α, c a = ∏ x ∈ U, x := by
    have himg : Finset.univ.image c = U := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0 a⟩
      · rw [Finset.card_image_of_injective _ hcinj, Finset.card_univ, hcard, hUcard]
    rw [← himg]
    exact (Finset.prod_image (s := (Finset.univ : Finset α)) (g := c)
      (f := fun x : ZMod p => x) (fun a _ b _ h => hcinj h)).symm
  have hdprod : ∏ a : α, (- c a / k a) = ∏ x ∈ U, x := by
    have himg : Finset.univ.image (fun a => - c a / k a) = U := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd0 a⟩
      · rw [Finset.card_image_of_injective _ hdinj, Finset.card_univ, hcard, hUcard]
    rw [← himg]
    exact (Finset.prod_image (s := (Finset.univ : Finset α)) (g := fun a => - c a / k a)
      (f := fun x : ZMod p => x) (fun a _ b _ h => hdinj h)).symm
  have hev : Even (p - 1) := by
    obtain ⟨m, hm⟩ := hodd
    exact ⟨m, by omega⟩
  have hcalc : ∏ x ∈ U, x = 1 := by
    calc ∏ x ∈ U, x = ∏ a : α, (- c a / k a) := hdprod.symm
      _ = ∏ a : α, ((-1) * c a * (k a)⁻¹) := by
            apply Finset.prod_congr rfl
            intro a _
            rw [div_eq_mul_inv]
            ring
      _ = (∏ a : α, (-1)) * (∏ a : α, c a) * (∏ a : α, (k a)⁻¹) := by
            rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      _ = (-1) ^ (Fintype.card α) * (∏ a : α, c a) * (∏ a : α, k a)⁻¹ := by
            rw [Finset.prod_const, Finset.prod_inv_distrib, Finset.card_univ]
      _ = (-1) ^ (p - 1) * (∏ x ∈ U, x) * (∏ x ∈ U, x)⁻¹ := by rw [hcard, hcprod, hkprod]
      _ = 1 := by
            rw [Even.neg_one_pow hev, one_mul]
            exact mul_inv_cancel₀ (by rw [hW]; exact neg_ne_zero.mpr one_ne_zero)
  have hneg1 : (-1 : ZMod p) = 1 := by
    rw [← hW, hcalc]
  have h2 : (2 : ZMod p) = 0 := by
    have h' : (-1 : ZMod p) + 1 = 1 + 1 := by rw [hneg1]
    rw [neg_add_cancel] at h'
    have h'' : (1 : ZMod p) + 1 = 0 := h'.symm
    calc (2 : ZMod p) = 1 + 1 := by norm_num
      _ = 0 := h''
  have h2' : ((2 : ℕ) : ZMod p) = 0 := by simpa using h2
  rw [ZMod.natCast_eq_zero_iff] at h2'
  have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) h2'
  have hge : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hp2 : p = 2 := by omega
  rw [hp2] at hodd
  exact absurd hodd (by decide)


theorem Conjectures.Goldbach.Hpz74vHoles : ((by
  classical
  exact
    ∀ (p : ℕ) [Fact (Nat.Prime p)], Odd p →
      ∀ (v : ZMod p) (b : ZMod p → ZMod p),
        let I := (Finset.univ : Finset (Option (ZMod p)))
        let L := fun i : Option (ZMod p) =>
          (Finset.univ : Finset (ZMod p × ZMod p)).filter fun z =>
            match i with
            | none => z.1 = v
            | some t => z.2 = t*z.1 + b t
        let h := fun z : ZMod p × ZMod p => (I.filter fun i => z ∈ L i).card
        let T := fun i => ((L i).filter fun z => 3 ≤ h z).card
        ∀ P : Finset (ZMod p × ZMod p),
          let U := I.biUnion L
          let M := ∑ i ∈ I, (L i \ P).card
          let R := ∑ z ∈ U \ P, (h z - 1)
          let B := 3*p*(p+1) + 2*p + 6*(R + (P \ U).card)
          6*(P.card + M) ≥ B ∧
            ((6*(P.card + M) = B) ↔ ((∑ i ∈ I, T i) = p ∧ (∀ z ∈ U, h z ≤ 3))))
) := by
  intro p hp hodd v b
  intro I L h T P U M R B
  have hI : I = (Finset.univ : Finset (Option (ZMod p))) := rfl
  have memL : ∀ (i : Option (ZMod p)) (z : ZMod p × ZMod p),
      z ∈ L i ↔ (match i with | none => z.1 = v | some t => z.2 = t * z.1 + b t) := by
    intro i z
    dsimp only [L]
    simp
  have hIcard : I.card = p + 1 := by
    rw [hI]
    rw [Finset.card_univ, Fintype.card_option, ZMod.card]
  have card_none : (L none).card = p := by
    have h1 : L none = (Finset.univ : Finset (ZMod p)).image (fun y : ZMod p => ((v, y) : ZMod p × ZMod p)) := by
      ext z
      simp only [memL, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hz; exact ⟨z.2, Prod.ext hz.symm rfl⟩
      · rintro ⟨y, hy⟩; rw [← hy]
    rw [h1, Finset.card_image_of_injective _ (fun y1 y2 hy => by simpa using hy), Finset.card_univ, ZMod.card]
  have card_some : ∀ t : ZMod p, (L (some t)).card = p := by
    intro t
    have h1 : L (some t) = (Finset.univ : Finset (ZMod p)).image (fun x : ZMod p => ((x, t * x + b t) : ZMod p × ZMod p)) := by
      ext z
      simp only [memL, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hz; exact ⟨z.1, Prod.ext rfl hz.symm⟩
      · rintro ⟨x, hx⟩; rw [← hx]
    rw [h1, Finset.card_image_of_injective _ (fun x1 x2 hx => by simpa using congrArg Prod.fst hx), Finset.card_univ, ZMod.card]
  have sumL : ∑ i ∈ I, (L i).card = p * (p + 1) := by
    rw [hI]
    rw [Fintype.sum_option]
    simp only [card_none, card_some, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
    ring
  have inter_card : ∀ i j : Option (ZMod p), i ≠ j → ((L i) ∩ (L j)).card = 1 := by
    intro i j hij
    rcases i with _ | t1
    · rcases j with _ | t2
      · exact absurd rfl hij
      · have h1 : (L none) ∩ (L (some t2)) = {(v, t2 * v + b t2)} := by
          ext z
          simp only [Finset.mem_inter, memL, Finset.mem_singleton]
          constructor
          · rintro ⟨h1, h2⟩
            rw [h1] at h2
            exact Prod.ext h1 h2
          · rintro rfl
            exact ⟨rfl, rfl⟩
        rw [h1, Finset.card_singleton]
    · rcases j with _ | t2
      · have h1 : (L (some t1)) ∩ (L none) = {(v, t1 * v + b t1)} := by
          ext z
          simp only [Finset.mem_inter, memL, Finset.mem_singleton]
          constructor
          · rintro ⟨h1, h2⟩
            rw [h2] at h1
            exact Prod.ext h2 h1
          · rintro rfl
            exact ⟨rfl, rfl⟩
        rw [h1, Finset.card_singleton]
      · have ht : t1 ≠ t2 := fun hh => hij (by rw [hh])
        have h1 : (L (some t1)) ∩ (L (some t2)) =
            {((b t2 - b t1) / (t1 - t2), t1 * ((b t2 - b t1) / (t1 - t2)) + b t1)} := by
          ext z
          simp only [Finset.mem_inter, memL, Finset.mem_singleton]
          constructor
          · rintro ⟨h1, h2⟩
            have hx : (t1 - t2) * z.1 = b t2 - b t1 := by
              have e1 : (t1 - t2) * z.1 = (t1 * z.1 + b t1) - (t2 * z.1 + b t2) - (b t1 - b t2) := by ring
              rw [e1, ← h1, ← h2]
              ring
            have hne : t1 - t2 ≠ 0 := sub_ne_zero.mpr ht
            have hz1 : z.1 = (b t2 - b t1) / (t1 - t2) := by
              rw [eq_div_iff hne, mul_comm]
              exact hx
            exact Prod.ext hz1 (by rw [hz1] at h1; exact h1)
          · rintro rfl
            constructor
            · rfl
            · have hx : (t1 - t2) * ((b t2 - b t1) / (t1 - t2)) = b t2 - b t1 := by
                field_simp
              calc t1 * ((b t2 - b t1) / (t1 - t2)) + b t1
                  = t2 * ((b t2 - b t1) / (t1 - t2)) + b t2 +
                      ((t1 - t2) * ((b t2 - b t1) / (t1 - t2)) - (b t2 - b t1)) := by ring
                _ = t2 * ((b t2 - b t1) / (t1 - t2)) + b t2 := by rw [hx]; ring
        rw [h1, Finset.card_singleton]
  have hU_mem : ∀ z, z ∈ U ↔ ∃ i ∈ I, z ∈ L i := by
    intro z
    change z ∈ I.biUnion L ↔ ∃ i ∈ I, z ∈ L i
    exact Finset.mem_biUnion
  have hUzero : ∀ z : ZMod p × ZMod p, z ∉ U → h z = 0 := by
    intro z hz
    have h0 : (I.filter fun i => z ∈ L i) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i hi hzi
      exact hz ((hU_mem z).mpr ⟨i, hi, hzi⟩)
    show (I.filter fun i => z ∈ L i).card = 0
    rw [h0]
    rfl
  have hUpos : ∀ z ∈ U, 1 ≤ h z := by
    intro z hz
    have h0 : (I.filter fun i => z ∈ L i).Nonempty := by
      obtain ⟨i, hi, hzi⟩ := (hU_mem z).mp hz
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, hzi⟩⟩
    exact Finset.card_pos.mpr h0
  have sum_h : ∑ z ∈ U, h z = p * (p + 1) := by
    have step : ∀ z, h z = ∑ i ∈ I, (if z ∈ L i then 1 else 0) := by
      intro z
      show (I.filter fun i => z ∈ L i).card = _
      rw [Finset.card_filter]
    calc ∑ z ∈ U, h z
        = ∑ z : ZMod p × ZMod p, h z := by
          apply Finset.sum_subset (Finset.subset_univ _)
          intro z _ hz; exact hUzero z hz
      _ = ∑ z : ZMod p × ZMod p, ∑ i ∈ I, (if z ∈ L i then (1:ℕ) else 0) := by
          apply Finset.sum_congr rfl; intro z _; exact step z
      _ = ∑ i ∈ I, ∑ z : ZMod p × ZMod p, (if z ∈ L i then (1:ℕ) else 0) := Finset.sum_comm
      _ = ∑ i ∈ I, (L i).card := by
          apply Finset.sum_congr rfl
          intro i _
          rw [← Finset.card_filter (p := fun z => z ∈ L i) (s := (Finset.univ : Finset (ZMod p × ZMod p)))]
          congr 1
          ext z; simp
      _ = p * (p + 1) := sumL
  have pair_sum : ∑ i ∈ I, ∑ j ∈ I, (if i ≠ j then (1:ℕ) else 0) = (p + 1) * p := by
    have hrow : ∀ i ∈ I, ∑ j ∈ I, (if i ≠ j then (1:ℕ) else 0) = p := by
      intro i hi
      have h1 : ∑ j ∈ I, (if i ≠ j then (1:ℕ) else 0) = (I.erase i).card := by
        rw [← Finset.card_filter (p := fun j => i ≠ j) (s := I)]
        congr 1
        ext j; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
      rw [h1, Finset.card_erase_of_mem hi, hIcard]
      simp
    calc ∑ i ∈ I, ∑ j ∈ I, (if i ≠ j then (1:ℕ) else 0) = ∑ i ∈ I, p := Finset.sum_congr rfl hrow
      _ = (p + 1) * p := by rw [Finset.sum_const, hIcard, smul_eq_mul]
  have sum_hh : ∑ z ∈ U, h z * (h z - 1) = p * (p + 1) := by
    have hpt : ∀ z : ZMod p × ZMod p,
        h z * (h z - 1) = ∑ i ∈ I, ∑ j ∈ I, (if i ≠ j ∧ z ∈ L i ∧ z ∈ L j then (1:ℕ) else 0) := by
      intro z
      set S : Finset (Option (ZMod p)) := I.filter (fun i => z ∈ L i) with hS
      have hScard : S.card = h z := rfl
      have hstep : ∀ i ∈ I,
          (∑ j ∈ I, (if i ≠ j ∧ z ∈ L i ∧ z ∈ L j then (1:ℕ) else 0))
            = if z ∈ L i then (h z - 1) else 0 := by
        intro i hi
        by_cases hzi : z ∈ L i
        · rw [if_pos hzi]
          have h1 : (∑ j ∈ I, (if i ≠ j ∧ z ∈ L i ∧ z ∈ L j then (1:ℕ) else 0))
              = ∑ j ∈ I, (if j ≠ i ∧ z ∈ L j then (1:ℕ) else 0) := by
            apply Finset.sum_congr rfl
            intro j hj
            by_cases hzj : z ∈ L j
            · by_cases hij : i = j
              · subst hij; simp
              · have hji : j ≠ i := fun h' => hij h'.symm
                simp [hzi, hzj, hij, hji]
            · simp [hzi, hzj]
          have h2 : (∑ j ∈ I, (if j ≠ i ∧ z ∈ L j then (1:ℕ) else 0)) = (S.erase i).card := by
            rw [← Finset.card_filter (p := fun j => j ≠ i ∧ z ∈ L j) (s := I)]
            congr 1
            ext j
            simp only [Finset.mem_filter, Finset.mem_erase, hS]
            tauto
          have h3 : (S.erase i).card = h z - 1 := by
            rw [Finset.card_erase_of_mem (by rw [hS]; exact Finset.mem_filter.mpr ⟨hi, hzi⟩), hScard]
          rw [h1, h2, h3]
        · rw [if_neg hzi]
          apply Finset.sum_eq_zero
          intro j hj
          rw [if_neg]
          tauto
      have hB : ∑ i ∈ I, (if z ∈ L i then (h z - 1) else 0) = h z * (h z - 1) := by
        rw [← Finset.sum_filter]
        have hS' : I.filter (fun i => z ∈ L i) = S := hS.symm
        rw [hS', Finset.sum_const, smul_eq_mul, hScard]
      calc h z * (h z - 1) = ∑ i ∈ I, (if z ∈ L i then (h z - 1) else 0) := hB.symm
        _ = ∑ i ∈ I, ∑ j ∈ I, (if i ≠ j ∧ z ∈ L i ∧ z ∈ L j then (1:ℕ) else 0) := by
            apply Finset.sum_congr rfl
            intro i hi
            exact (hstep i hi).symm
    calc ∑ z ∈ U, h z * (h z - 1)
        = ∑ z : ZMod p × ZMod p, h z * (h z - 1) := by
          apply Finset.sum_subset (Finset.subset_univ _)
          intro z _ hz
          rw [hUzero z hz]
          simp
      _ = ∑ z : ZMod p × ZMod p, ∑ i ∈ I, ∑ j ∈ I, (if i ≠ j ∧ z ∈ L i ∧ z ∈ L j then (1:ℕ) else 0) := by
          apply Finset.sum_congr rfl
          intro z _
          exact hpt z
      _ = ∑ i ∈ I, ∑ j ∈ I, ∑ z : ZMod p × ZMod p, (if i ≠ j ∧ z ∈ L i ∧ z ∈ L j then (1:ℕ) else 0) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_comm]
      _ = ∑ i ∈ I, ∑ j ∈ I, (if i ≠ j then (1:ℕ) else 0) := by
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          by_cases hij : i ≠ j
          · rw [if_pos hij]
            have h2 : (∑ z : ZMod p × ZMod p, (if i ≠ j ∧ z ∈ L i ∧ z ∈ L j then (1:ℕ) else 0))
                = ∑ z : ZMod p × ZMod p, (if z ∈ (L i) ∩ (L j) then (1:ℕ) else 0) := by
              apply Finset.sum_congr rfl
              intro z _
              by_cases hz : z ∈ L i ∧ z ∈ L j
              · rw [if_pos (by tauto), if_pos (by rw [Finset.mem_inter]; exact hz)]
              · rw [if_neg (by tauto), if_neg (by rw [Finset.mem_inter]; tauto)]
            rw [h2, ← Finset.card_filter (p := fun z => z ∈ (L i) ∩ (L j)) (s := (Finset.univ : Finset (ZMod p × ZMod p)))]
            have h3 : (Finset.univ : Finset (ZMod p × ZMod p)).filter (fun z => z ∈ (L i) ∩ (L j)) = (L i) ∩ (L j) := by
              ext z; simp
            rw [h3, inter_card i j hij]
          · rw [if_neg hij]
            apply Finset.sum_eq_zero
            intro z _
            rw [if_neg]
            tauto
      _ = (p + 1) * p := pair_sum
      _ = p * (p + 1) := by ring
  have sumT : ∑ i ∈ I, T i = ∑ z : ZMod p × ZMod p, (if 3 ≤ h z then h z else 0) := by
    have step : ∀ i : Option (ZMod p),
        T i = ∑ z : ZMod p × ZMod p, (if z ∈ L i ∧ 3 ≤ h z then (1:ℕ) else 0) := by
      intro i
      show ((L i).filter (fun z => 3 ≤ h z)).card = _
      rw [← Finset.card_filter (p := fun z => z ∈ L i ∧ 3 ≤ h z) (s := (Finset.univ : Finset (ZMod p × ZMod p)))]
      congr 1
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    calc ∑ i ∈ I, T i
        = ∑ i ∈ I, ∑ z : ZMod p × ZMod p, (if z ∈ L i ∧ 3 ≤ h z then (1:ℕ) else 0) :=
            Finset.sum_congr rfl (fun i _ => step i)
      _ = ∑ z : ZMod p × ZMod p, ∑ i ∈ I, (if z ∈ L i ∧ 3 ≤ h z then (1:ℕ) else 0) := Finset.sum_comm
      _ = ∑ z : ZMod p × ZMod p, (if 3 ≤ h z then h z else 0) := by
          apply Finset.sum_congr rfl
          intro z _
          by_cases h3 : 3 ≤ h z
          · rw [if_pos h3]
            have h4 : ∀ i ∈ I, (if z ∈ L i ∧ 3 ≤ h z then (1:ℕ) else 0) = if z ∈ L i then 1 else 0 := by
              intro i hi; simp [h3]
            rw [Finset.sum_congr rfl h4]
            rw [← Finset.card_filter (p := fun i => z ∈ L i) (s := I)]
          · rw [if_neg h3]
            apply Finset.sum_eq_zero
            intro i _
            rw [if_neg]
            tauto
  let e2 : ℤ := ∑ z ∈ U, ((h z : ℤ) - 1) * ((h z : ℤ) - 2)
  have h3U : ∀ z : ZMod p × ZMod p, 3 ≤ h z → z ∈ U := by
    intro z hz3
    by_contra hnot
    have := hUzero z hnot
    omega
  have hA_sum : ∑ i ∈ I, (T i : ℤ) = ∑ z ∈ U.filter (fun z => 3 ≤ h z), (h z : ℤ) := by
    have h1 : (∑ i ∈ I, (T i : ℤ)) = ((∑ i ∈ I, T i : ℕ) : ℤ) := by push_cast; rfl
    rw [h1, sumT]
    push_cast
    rw [← Finset.sum_filter]
    congr 1
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h3U z h, h⟩, fun h => h.2⟩
  have hsumhZ : ∑ z ∈ U, (h z : ℤ) = (p : ℤ) * (p + 1) := by
    rw [← Nat.cast_sum, sum_h]
    push_cast
    ring
  have hsumhhZ : ∑ z ∈ U, (h z : ℤ) * ((h z : ℤ) - 1) = (p : ℤ) * (p + 1) := by
    have hpt : ∀ z ∈ U, (h z : ℤ) * ((h z : ℤ) - 1) = ((h z * (h z - 1) : ℕ) : ℤ) := by
      intro z hz
      have hp1 := hUpos z hz
      push_cast
      rw [Nat.cast_sub hp1]
      ring
    rw [Finset.sum_congr rfl hpt, ← Nat.cast_sum, sum_hh]
    push_cast
    ring
  have h_inc : 2 * (U.card : ℤ) = (p : ℤ) * (p + 1) + e2 := by
    have hpt : ∀ z ∈ U, ((h z : ℤ) - 1) * ((h z : ℤ) - 2) =
        2 - 2 * (h z : ℤ) + (h z : ℤ) * ((h z : ℤ) - 1) := by
      intro z _; ring
    have hsum2 : (∑ z ∈ U, (2 : ℤ)) = 2 * (U.card : ℤ) := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    show 2 * (U.card : ℤ) = (p : ℤ) * (p + 1) + ∑ z ∈ U, ((h z : ℤ) - 1) * ((h z : ℤ) - 2)
    rw [Finset.sum_congr rfl hpt]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, hsum2, hsumhZ, hsumhhZ]
    ring
  have hterm : ∀ z ∈ U.filter (fun z => 3 ≤ h z),
      3 * (((h z : ℤ) - 1) * ((h z : ℤ) - 2)) ≥ 2 * (h z : ℤ) := by
    intro z hz
    have h3 : 3 ≤ h z := (Finset.mem_filter.mp hz).2
    have hz3 : (3 : ℤ) ≤ (h z : ℤ) := by exact_mod_cast h3
    have hfac : 3 * (((h z : ℤ) - 1) * ((h z : ℤ) - 2)) - 2 * (h z : ℤ)
        = ((h z : ℤ) - 3) * (3 * (h z : ℤ) - 2) := by ring
    nlinarith [hfac, mul_nonneg (by linarith : (0:ℤ) ≤ (h z : ℤ) - 3) (by linarith : (0:ℤ) ≤ 3 * (h z : ℤ) - 2)]
  have h3e2 : (3 : ℤ) * e2 = ∑ z ∈ U.filter (fun z => 3 ≤ h z),
      3 * (((h z : ℤ) - 1) * ((h z : ℤ) - 2)) := by
    have hsplit : e2 = ∑ z ∈ U.filter (fun z => 3 ≤ h z), ((h z : ℤ) - 1) * ((h z : ℤ) - 2) := by
      show ∑ z ∈ U, ((h z : ℤ) - 1) * ((h z : ℤ) - 2) = _
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro z hz hznot
      have hzU : z ∈ U := hz
      have hp1 := hUpos z hzU
      have hlt : ¬ 3 ≤ h z := fun h3 => hznot (Finset.mem_filter.mpr ⟨hzU, h3⟩)
      have : h z = 1 ∨ h z = 2 := by omega
      rcases this with hh | hh <;> simp [hh]
    rw [hsplit, Finset.mul_sum]
  have h_ineq2 : (3 : ℤ) * e2 ≥ 2 * ∑ i ∈ I, (T i : ℤ) := by
    have hr : (2 : ℤ) * ∑ z ∈ U.filter (fun z => 3 ≤ h z), (h z : ℤ)
        = ∑ z ∈ U.filter (fun z => 3 ≤ h z), 2 * (h z : ℤ) := by
      rw [Finset.mul_sum]
    rw [h3e2, hA_sum, hr]
    apply Finset.sum_le_sum
    intro z hz
    exact hterm z hz
  have hterm_eq : ∀ z ∈ U.filter (fun z => 3 ≤ h z),
      3 * (((h z : ℤ) - 1) * ((h z : ℤ) - 2)) = 2 * (h z : ℤ) → h z = 3 := by
    intro z hz heq
    have h3 : 3 ≤ h z := (Finset.mem_filter.mp hz).2
    have hz3 : (3 : ℤ) ≤ (h z : ℤ) := by exact_mod_cast h3
    have hfac : 3 * (((h z : ℤ) - 1) * ((h z : ℤ) - 2)) - 2 * (h z : ℤ)
        = ((h z : ℤ) - 3) * (3 * (h z : ℤ) - 2) := by ring
    have hzero : ((h z : ℤ) - 3) * (3 * (h z : ℤ) - 2) = 0 := by linarith
    rcases mul_eq_zero.mp hzero with h' | h'
    · have : (h z : ℤ) = 3 := by linarith
      exact_mod_cast this
    · linarith
  have clean_of_T0 : ∀ i, T i = 0 → ∀ z ∈ L i, h z ≤ 2 := by
    intro i hi z hz
    have h0 : (L i).filter (fun z => 3 ≤ h z) = ∅ := by
      rw [← Finset.card_eq_zero]
      exact hi
    rw [Finset.filter_eq_empty_iff] at h0
    have := h0 hz
    omega
  have triple_le : ∀ (i k l : Option (ZMod p)) (z : ZMod p × ZMod p),
      i ≠ k → i ≠ l → k ≠ l → z ∈ L i → z ∈ L k → z ∈ L l → 3 ≤ h z := by
    intro i k l z hik hil hkl hi hk hl
    have hsub : ({i, k, l} : Finset (Option (ZMod p))) ⊆ I.filter (fun i => z ∈ L i) := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩
    have hcard : ({i, k, l} : Finset (Option (ZMod p))).card = 3 := by
      have h1 : k ∉ ({l} : Finset (Option (ZMod p))) := by
        simp only [Finset.mem_singleton]; exact hkl
      have h2 : i ∉ (insert k {l} : Finset (Option (ZMod p))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]; push_neg
        exact ⟨hik, hil⟩
      rw [Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h1, Finset.card_singleton]
    calc 3 = ({i, k, l} : Finset (Option (ZMod p))).card := hcard.symm
      _ ≤ (I.filter (fun i => z ∈ L i)).card := Finset.card_le_card hsub
      _ = h z := rfl
  have case1 : ∀ (t0 : ZMod p), T none = 0 → T (some t0) = 0 → False := by
    intro t0 hnone hsome
    have cl0 := clean_of_T0 none hnone
    have clt := clean_of_T0 (some t0) hsome
    let α := ↥(Finset.univ.erase t0 : Finset (ZMod p))
    have hαcard : Fintype.card α = p - 1 := by
      rw [Fintype.card_coe]
      rw [Finset.card_erase_of_mem (Finset.mem_univ t0), Finset.card_univ, ZMod.card]
    let k : α → ZMod p := fun a => (a : ZMod p) - t0
    let c : α → ZMod p := fun a => ((a : ZMod p) - t0) * v + b (a : ZMod p) - b t0
    have hne0 : ∀ a : α, (a : ZMod p) ≠ t0 := fun a => (Finset.mem_erase.mp a.2).1
    have hk0 : ∀ a : α, k a ≠ 0 := by
      intro a
      show (a : ZMod p) - t0 ≠ 0
      exact sub_ne_zero.mpr (hne0 a)
    have hkinj : Function.Injective k := by
      intro a1 a2 h
      have h' : (a1 : ZMod p) - t0 = (a2 : ZMod p) - t0 := h
      have h'' : (a1 : ZMod p) = (a2 : ZMod p) := by
        have := congrArg (fun x => x + t0) h'
        simpa using this
      exact Subtype.ext h''
    have hc0 : ∀ a : α, c a ≠ 0 := by
      intro a ha
      have ha0 : ((a : ZMod p) - t0) * v + b (a : ZMod p) - b t0 = 0 := ha
      have hgoal : t0 * v + b t0 = (a : ZMod p) * v + b (a : ZMod p) := by
        have e : t0 * v + b t0 - ((a : ZMod p) * v + b (a : ZMod p))
            = -(((a : ZMod p) - t0) * v + b (a : ZMod p) - b t0) := by ring
        have h2 : t0 * v + b t0 - ((a : ZMod p) * v + b (a : ZMod p)) = 0 := by
          rw [e, ha0]
          ring
        exact sub_eq_zero.mp h2
      have hz1 : ((v, t0 * v + b t0) : ZMod p × ZMod p) ∈ L none := by
        simp only [memL]
      have hz2 : ((v, t0 * v + b t0) : ZMod p × ZMod p) ∈ L (some t0) := by
        simp only [memL]
      have hz3 : ((v, t0 * v + b t0) : ZMod p × ZMod p) ∈ L (some (a : ZMod p)) := by
        simp only [memL]
        exact hgoal
      have h3 := triple_le none (some t0) (some (a : ZMod p)) _ (by simp) (by simp)
        (by intro hh; exact hne0 a (Option.some.inj hh).symm) hz1 hz2 hz3
      have := cl0 _ hz1
      omega
    have hcinj : Function.Injective c := by
      intro a1 a2 ha
      by_contra hne
      have hne' : (a1 : ZMod p) ≠ (a2 : ZMod p) := fun hh => hne (Subtype.ext hh)
      have hae : ((a1 : ZMod p) - t0) * v + b (a1 : ZMod p) - b t0
          = ((a2 : ZMod p) - t0) * v + b (a2 : ZMod p) - b t0 := ha
      have hY : (a1 : ZMod p) * v + b (a1 : ZMod p) = (a2 : ZMod p) * v + b (a2 : ZMod p) := by
        have e : ((a1 : ZMod p) * v + b (a1 : ZMod p)) - ((a2 : ZMod p) * v + b (a2 : ZMod p))
            = (((a1 : ZMod p) - t0) * v + b (a1 : ZMod p) - b t0)
              - (((a2 : ZMod p) - t0) * v + b (a2 : ZMod p) - b t0) := by ring
        have h2 : ((a1 : ZMod p) * v + b (a1 : ZMod p)) - ((a2 : ZMod p) * v + b (a2 : ZMod p)) = 0 := by
          rw [e, hae, sub_self]
        exact sub_eq_zero.mp h2
      have hz1 : ((v, (a1 : ZMod p) * v + b (a1 : ZMod p)) : ZMod p × ZMod p) ∈ L none := by
        simp only [memL]
      have hz2 : ((v, (a1 : ZMod p) * v + b (a1 : ZMod p)) : ZMod p × ZMod p) ∈ L (some (a1 : ZMod p)) := by
        simp only [memL]
      have hz3 : ((v, (a1 : ZMod p) * v + b (a1 : ZMod p)) : ZMod p × ZMod p) ∈ L (some (a2 : ZMod p)) := by
        simp only [memL]
        exact hY
      have h3 := triple_le none (some (a1 : ZMod p)) (some (a2 : ZMod p)) _ (by simp) (by simp)
        (by intro hh; exact hne' (Option.some.inj hh)) hz1 hz2 hz3
      have := cl0 _ hz1
      omega
    have hd0 : ∀ a : α, - c a / k a ≠ 0 := by
      intro a h
      rw [div_eq_zero_iff] at h
      rcases h with h | h
      · exact hc0 a (neg_eq_zero.mp h)
      · exact hk0 a h
    have hdinj : Function.Injective (fun a => - c a / k a) := by
      intro a1 a2 hd
      by_contra hne
      have hne' : (a1 : ZMod p) ≠ (a2 : ZMod p) := fun hh => hne (Subtype.ext hh)
      have hXa : ∀ a : α, (a : ZMod p) * (v + (- c a / k a)) + b (a : ZMod p)
          = t0 * (v + (- c a / k a)) + b t0 := by
        intro a
        have hk0a : k a ≠ 0 := hk0 a
        have hk : k a = (a : ZMod p) - t0 := rfl
        have hca : c a = ((a : ZMod p) - t0) * v + b (a : ZMod p) - b t0 := rfl
        rw [hk, hca]
        have hne : (a : ZMod p) - t0 ≠ 0 := sub_ne_zero.mpr (hne0 a)
        field_simp [hne]
        ring
      have hX1 : (a1 : ZMod p) * (v + (- c a1 / k a1)) + b (a1 : ZMod p)
          = t0 * (v + (- c a1 / k a1)) + b t0 := hXa a1
      have hX2 : (a2 : ZMod p) * (v + (- c a2 / k a2)) + b (a2 : ZMod p)
          = t0 * (v + (- c a2 / k a2)) + b t0 := hXa a2
      have hde : v + (- c a1 / k a1) = v + (- c a2 / k a2) := by
        change - c a1 / k a1 = - c a2 / k a2 at hd
        rw [hd]
      set X : ZMod p := v + (- c a1 / k a1) with hXdef
      have hX1' : (a1 : ZMod p) * X + b (a1 : ZMod p) = t0 * X + b t0 := by
        rw [hXdef]
        exact hX1
      have hde' : v + (- c a2 / k a2) = X := by
        rw [hXdef]
        exact hde.symm
      have hX2' : (a2 : ZMod p) * X + b (a2 : ZMod p) = t0 * X + b t0 := by
        rw [hde'] at hX2
        exact hX2
      have hz1 : ((X, t0 * X + b t0) : ZMod p × ZMod p) ∈ L (some t0) := by
        simp only [memL]
      have hz2 : ((X, t0 * X + b t0) : ZMod p × ZMod p) ∈ L (some (a1 : ZMod p)) := by
        simp only [memL]
        exact hX1'.symm
      have hz3 : ((X, t0 * X + b t0) : ZMod p × ZMod p) ∈ L (some (a2 : ZMod p)) := by
        simp only [memL]
        exact hX2'.symm
      have h3 := triple_le (some t0) (some (a1 : ZMod p)) (some (a2 : ZMod p)) _
        (by intro hh; exact hne0 a1 (Option.some.inj hh).symm)
        (by intro hh; exact hne0 a2 (Option.some.inj hh).symm)
        (by intro hh; exact hne' (Option.some.inj hh)) hz1 hz2 hz3
      have := clt _ hz1
      omega
    exact triple_contra hodd hαcard k c hk0 hkinj hc0 hcinj hd0 hdinj
  have case2 : ∀ (t1 t2 : ZMod p), t1 ≠ t2 → T (some t1) = 0 → T (some t2) = 0 → False := by
    intro t1 t2 ht12 hc1 hc2
    have cl1 := clean_of_T0 (some t1) hc1
    have cl2 := clean_of_T0 (some t2) hc2
    have hm12 : t1 - t2 ≠ 0 := sub_ne_zero.mpr ht12
    let ξ : ZMod p × ZMod p → ZMod p := fun z => z.2 - t2 * z.1 - b t2
    let η : ZMod p × ZMod p → ZMod p := fun z => z.2 - t1 * z.1 - b t1
    let pt : ZMod p → ZMod p → ZMod p × ZMod p :=
      fun x0 y0 => ((x0 - y0 - b t1 + b t2) / (t1 - t2),
        y0 + t1 * ((x0 - y0 - b t1 + b t2) / (t1 - t2)) + b t1)
    have hptξ : ∀ x0 y0, ξ (pt x0 y0) = x0 := by
      intro x0 y0
      simp only [ξ, pt]
      field_simp
      ring
    have hptη : ∀ x0 y0, η (pt x0 y0) = y0 := by
      intro x0 y0
      simp only [η, pt]
      ring
    have hξ0 : ∀ z : ZMod p × ZMod p, ξ z = 0 ↔ z ∈ L (some t2) := by
      intro z
      simp only [memL]
      constructor
      · intro hh
        have h1 : z.2 - t2 * z.1 = b t2 := sub_eq_zero.mp hh
        rw [← h1]; ring
      · intro hh
        show z.2 - t2 * z.1 - b t2 = 0
        rw [hh]; ring
    have hη0 : ∀ z : ZMod p × ZMod p, η z = 0 ↔ z ∈ L (some t1) := by
      intro z
      simp only [memL]
      constructor
      · intro hh
        have h1 : z.2 - t1 * z.1 = b t1 := sub_eq_zero.mp hh
        rw [← h1]; ring
      · intro hh
        show z.2 - t1 * z.1 - b t1 = 0
        rw [hh]; ring
    have hline_some : ∀ (t : ZMod p), t ≠ t1 → t ≠ t2 → ∀ z : ZMod p × ZMod p,
        z ∈ L (some t) ↔ ξ z = ((t - t2) / (t - t1)) * η z
          + ((b t - b t2) - ((t - t2) / (t - t1)) * (b t - b t1)) := by
      intro t ht1 ht2 z
      have hm1 : t - t1 ≠ 0 := sub_ne_zero.mpr ht1
      have hmem : z ∈ L (some t) ↔ z.2 = t * z.1 + b t := by simpa using memL (some t) z
      constructor
      · intro hz
        rw [hmem] at hz
        simp only [ξ, η]
        rw [hz]
        field_simp
        ring
      · intro hh
        rw [hmem]
        simp only [ξ, η] at hh
        have hmul : (t - t1) * (z.2 - t2 * z.1 - b t2)
            = (t - t2) * (z.2 - t1 * z.1 - b t1)
              + (t - t1) * ((b t - b t2) - ((t - t2) / (t - t1)) * (b t - b t1)) := by
          rw [hh]
          field_simp <;> ring
        have hzero : (t2 - t1) * (z.2 - t * z.1 - b t) = 0 := by
          have e : (t2 - t1) * (z.2 - t * z.1 - b t)
              = (t - t1) * (z.2 - t2 * z.1 - b t2) - (t - t2) * (z.2 - t1 * z.1 - b t1)
                - (t - t1) * ((b t - b t2) - ((t - t2) / (t - t1)) * (b t - b t1)) := by
            field_simp
            ring
          rw [e, hmul]
          ring
        have hne : t2 - t1 ≠ 0 := fun h0 => ht12 (sub_eq_zero.mp h0).symm
        rcases mul_eq_zero.mp hzero with h | h
        · exact absurd h hne
        · have h2 : z.2 - t * z.1 = b t := sub_eq_zero.mp h
          rw [← h2]; ring
    have hline_none : ∀ z : ZMod p × ZMod p,
        z ∈ L none ↔ ξ z = 1 * η z + ((t1 - t2) * v + b t1 - b t2) := by
      intro z
      have hmem : z ∈ L none ↔ z.1 = v := by simpa using memL none z
      constructor
      · intro hz
        rw [hmem] at hz
        simp only [ξ, η]
        rw [hz]
        ring
      · intro hh
        rw [hmem]
        simp only [ξ, η, one_mul] at hh
        have e : (t1 - t2) * (z.1 - v)
            = -((z.2 - t1 * z.1 - b t1) + ((t1 - t2) * v + b t1 - b t2)
              - (z.2 - t2 * z.1 - b t2)) := by ring
        have hzero : (t1 - t2) * (z.1 - v) = 0 := by
          rw [e, ← hh]
          ring
        rcases mul_eq_zero.mp hzero with h | h
        · exact absurd h hm12
        · exact sub_eq_zero.mp h
    let α := ↥((Finset.univ.erase (some t1)).erase (some t2) : Finset (Option (ZMod p)))
    have hαcard : Fintype.card α = p - 1 := by
      rw [Fintype.card_coe]
      have h2 : (some t2 : Option (ZMod p)) ∈ Finset.univ.erase (some t1) := by
        rw [Finset.mem_erase]
        exact ⟨fun hh => ht12 (Option.some.inj hh).symm, Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem (Finset.mem_univ (some t1))]
      rw [Finset.card_univ, Fintype.card_option, ZMod.card]
      omega
    let ko : Option (ZMod p) → ZMod p := fun l =>
      match l with
      | none => 1
      | some t => (t - t2) / (t - t1)
    let co : Option (ZMod p) → ZMod p := fun l =>
      match l with
      | none => (t1 - t2) * v + b t1 - b t2
      | some t => (b t - b t2) - ((t - t2) / (t - t1)) * (b t - b t1)
    let k : α → ZMod p := fun a => ko a.1
    let c : α → ZMod p := fun a => co a.1
    have hne1 : ∀ a : α, a.1 ≠ some t1 :=
      fun a => (Finset.mem_erase.mp (Finset.mem_erase.mp a.2).2).1
    have hne2 : ∀ a : α, a.1 ≠ some t2 := fun a => (Finset.mem_erase.mp a.2).1
    have hfa : ∀ (a : α) (t : ZMod p), a.1 = some t → t ≠ t1 ∧ t ≠ t2 := by
      intro a t ht
      constructor
      · intro hh; exact hne1 a (by rw [ht, hh])
      · intro hh; exact hne2 a (by rw [ht, hh])
    have hline_a : ∀ a : α, ∀ z : ZMod p × ZMod p,
        z ∈ L a.1 ↔ ξ z = k a * η z + c a := by
      intro a z
      obtain ⟨l, hl⟩ := a
      cases l with
      | none =>
        have hk : k ⟨none, hl⟩ = 1 := by simp only [k, ko]
        have hc : c ⟨none, hl⟩ = (t1 - t2) * v + b t1 - b t2 := by simp only [c, co]
        rw [hk, hc]
        exact hline_none z
      | some t =>
        have ht := hfa ⟨some t, hl⟩ t rfl
        have hk : k ⟨some t, hl⟩ = (t - t2) / (t - t1) := by simp only [k, ko]
        have hc : c ⟨some t, hl⟩ = (b t - b t2) - ((t - t2) / (t - t1)) * (b t - b t1) := by
          simp only [c, co]
        rw [hk, hc]
        exact hline_some t ht.1 ht.2 z
    have hk0 : ∀ a : α, k a ≠ 0 := by
      intro a
      obtain ⟨l, hl⟩ := a
      cases l with
      | none => exact one_ne_zero
      | some t =>
        have ht1 : t ≠ t1 := fun hh => (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1 (by rw [hh])
        have ht2 : t ≠ t2 := fun hh => (Finset.mem_erase.mp hl).1 (by rw [hh])
        exact div_ne_zero (sub_ne_zero.mpr ht2) (sub_ne_zero.mpr ht1)
    have hkinj : Function.Injective k := by
      intro a1 a2 h
      obtain ⟨l1, hl1⟩ := a1
      obtain ⟨l2, hl2⟩ := a2
      cases l1 with
      | none =>
        cases l2 with
        | none => rfl
        | some t =>
          exfalso
          have ht1 : t ≠ t1 := fun hh => (Finset.mem_erase.mp (Finset.mem_erase.mp hl2).2).1 (by rw [hh])
          have h' : (1 : ZMod p) = (t - t2) / (t - t1) := h
          have h2 : t - t1 = t - t2 := by
            rw [eq_div_iff (sub_ne_zero.mpr ht1), one_mul] at h'
            exact h'
          have h4 : (-t1 : ZMod p) = -t2 := by
            have h5 : t + (-t1) = t + (-t2) := by simpa [sub_eq_add_neg] using h2
            exact add_left_cancel h5
          have h3 : t1 = t2 := neg_inj.mp h4
          exact ht12 h3
      | some t1' =>
        cases l2 with
        | none =>
          exfalso
          have ht1 : t1' ≠ t1 := fun hh => (Finset.mem_erase.mp (Finset.mem_erase.mp hl1).2).1 (by rw [hh])
          have h' : (t1' - t2) / (t1' - t1) = 1 := h
          have h2 : t1' - t2 = t1' - t1 := by
            rw [div_eq_iff (sub_ne_zero.mpr ht1), one_mul] at h'
            exact h'
          have h4 : (-t2 : ZMod p) = -t1 := by
            have h5 : t1' + (-t2) = t1' + (-t1) := by simpa [sub_eq_add_neg] using h2
            exact add_left_cancel h5
          have h3 : t2 = t1 := neg_inj.mp h4
          exact ht12 h3.symm
        | some t2' =>
          have ht1 : t1' ≠ t1 := fun hh => (Finset.mem_erase.mp (Finset.mem_erase.mp hl1).2).1 (by rw [hh])
          have hs1 : t2' ≠ t1 := fun hh => (Finset.mem_erase.mp (Finset.mem_erase.mp hl2).2).1 (by rw [hh])
          have h' : (t1' - t2) / (t1' - t1) = (t2' - t2) / (t2' - t1) := h
          have hcross : (t1' - t2) * (t2' - t1) = (t1' - t1) * (t2' - t2) := by
            have h1 := h'
            field_simp [sub_ne_zero.mpr ht1, sub_ne_zero.mpr hs1] at h1
            exact h1
          have hfac : (t2' - t1') * (t1 - t2) = 0 := by
            have e : (t1' - t2) * (t2' - t1) - (t1' - t1) * (t2' - t2)
                = (t2' - t1') * (t1 - t2) := by ring
            rw [hcross, sub_self] at e
            exact e.symm
          rcases mul_eq_zero.mp hfac with h'' | h''
          · have h3 : t2' = t1' := sub_eq_zero.mp h''
            subst h3
            rfl
          · exact absurd (sub_eq_zero.mp h'') ht12
    have hc0 : ∀ a : α, c a ≠ 0 := by
      intro a ha
      have hzξ : ξ (pt 0 0) = 0 := hptξ 0 0
      have hzη : η (pt 0 0) = 0 := hptη 0 0
      have hmem1 : (pt 0 0) ∈ L (some t1) := (hη0 _).mp hzη
      have hmemT2 : (pt 0 0) ∈ L (some t2) := (hξ0 _).mp hzξ
      have hmemA : (pt 0 0) ∈ L a.1 := by
        rw [hline_a a]
        rw [hzξ, hzη]
        rw [show c a = 0 from ha]
        ring
      have h3 := triple_le (some t1) (some t2) a.1 (pt 0 0)
        (by intro hh; exact ht12 (Option.some.inj hh))
        (fun hh => hne1 a hh.symm) (fun hh => hne2 a hh.symm) hmem1 hmemT2 hmemA
      have := cl1 _ hmem1
      omega
    have hcinj : Function.Injective c := by
      intro a1 a2 hc
      by_contra hne
      have hne' : a1.1 ≠ a2.1 := fun hh => hne (Subtype.ext hh)
      have hzξ : ξ (pt (c a1) 0) = c a1 := hptξ _ _
      have hzη : η (pt (c a1) 0) = 0 := hptη _ _
      have hmem1 : (pt (c a1) 0) ∈ L (some t1) := (hη0 _).mp hzη
      have hmemA1 : (pt (c a1) 0) ∈ L a1.1 := by
        rw [hline_a a1]
        rw [hzξ, hzη]
        ring
      have hmemA2 : (pt (c a1) 0) ∈ L a2.1 := by
        rw [hline_a a2]
        rw [hzξ, hzη]
        rw [show c a1 = c a2 from hc]
        ring
      have h3 := triple_le (some t1) a1.1 a2.1 (pt (c a1) 0)
        (fun hh => hne1 a1 hh.symm) (fun hh => hne1 a2 hh.symm) hne'
        hmem1 hmemA1 hmemA2
      have := cl1 _ hmem1
      omega
    have hd0 : ∀ a : α, - c a / k a ≠ 0 := by
      intro a h
      rw [div_eq_zero_iff] at h
      rcases h with h | h
      · exact hc0 a (neg_eq_zero.mp h)
      · exact hk0 a h
    have hdinj : Function.Injective (fun a => - c a / k a) := by
      intro a1 a2 hd
      change - c a1 / k a1 = - c a2 / k a2 at hd
      by_contra hne
      have hne' : a1.1 ≠ a2.1 := fun hh => hne (Subtype.ext hh)
      have hk1 : k a1 ≠ 0 := hk0 a1
      have hk2 : k a2 ≠ 0 := hk0 a2
      have hzξ : ξ (pt 0 (- c a1 / k a1)) = 0 := hptξ _ _
      have hzη : η (pt 0 (- c a1 / k a1)) = - c a1 / k a1 := hptη _ _
      have hmemT2 : (pt 0 (- c a1 / k a1)) ∈ L (some t2) := (hξ0 _).mp hzξ
      have hmul1 : k a1 * (- c a1 / k a1) = - c a1 := by
        field_simp
      have hmemA1 : (pt 0 (- c a1 / k a1)) ∈ L a1.1 := by
        rw [hline_a a1]
        rw [hzξ, hzη, hmul1]
        ring
      have hmul2 : k a2 * (- c a1 / k a1) = - c a2 := by
        rw [hd]
        field_simp
      have hmemA2 : (pt 0 (- c a1 / k a1)) ∈ L a2.1 := by
        rw [hline_a a2]
        rw [hzξ, hzη, hmul2]
        ring
      have h3 := triple_le (some t2) a1.1 a2.1 (pt 0 (- c a1 / k a1))
        (fun hh => hne2 a1 hh.symm) (fun hh => hne2 a2 hh.symm) hne'
        hmemT2 hmemA1 hmemA2
      have := cl2 _ hmemT2
      omega
    exact triple_contra hodd hαcard k c hk0 hkinj hc0 hcinj hd0 hdinj
  have hclean : ∀ i j : Option (ZMod p), T i = 0 → T j = 0 → i = j := by
    intro i j hi hj
    by_contra hij
    rcases i with _ | t1
    · rcases j with _ | t2
      · exact hij rfl
      · exact case1 t2 hi hj
    · rcases j with _ | t2
      · exact case1 t1 hj hi
      · exact case2 t1 t2 (fun hh => hij (by rw [hh])) hi hj
  have hT_ge : p ≤ ∑ i ∈ I, T i := by
    have hZ : (I.filter (fun i => T i = 0)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro i hi j hj
      exact hclean i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    have hsplit := Finset.sum_filter_add_sum_filter_not I (fun i => T i = 0) (fun i => T i)
    have hzero : ∑ i ∈ I.filter (fun i => T i = 0), T i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      exact (Finset.mem_filter.mp hi).2
    have hge1 : ∀ i ∈ I.filter (fun i => ¬ T i = 0), 1 ≤ T i := by
      intro i hi
      exact Nat.one_le_iff_ne_zero.mpr (Finset.mem_filter.mp hi).2
    have hcard : p ≤ (I.filter (fun i => ¬ T i = 0)).card := by
      have hc := Finset.card_filter_add_card_filter_not (s := I) (p := fun i => T i = 0)
      rw [hIcard] at hc
      omega
    calc p ≤ (I.filter (fun i => ¬ T i = 0)).card := hcard
      _ = ∑ i ∈ I.filter (fun i => ¬ T i = 0), (1 : ℕ) := by simp
      _ ≤ ∑ i ∈ I.filter (fun i => ¬ T i = 0), T i := Finset.sum_le_sum hge1
      _ = ∑ i ∈ I, T i := by rw [← hsplit, hzero, zero_add]
  have hineq : (3 : ℤ) * e2 ≥ 2 * (p : ℤ) := by
    have h2 : (p : ℤ) ≤ ∑ i ∈ I, (T i : ℤ) := by
      have h3 : (p : ℤ) ≤ ((∑ i ∈ I, T i : ℕ) : ℤ) := by exact_mod_cast hT_ge
      push_cast at h3
      exact h3
    linarith [h_ineq2, h2]
  have hiff : (3 : ℤ) * e2 = 2 * (p : ℤ) ↔ (∑ i ∈ I, T i = p ∧ ∀ z ∈ U, h z ≤ 3) := by
    constructor
    · intro heq
      have hTp : ∑ i ∈ I, T i = p := by
        have h2 : (∑ i ∈ I, (T i : ℤ)) ≤ (p : ℤ) := by linarith [h_ineq2]
        have h3 : ((∑ i ∈ I, T i : ℕ) : ℤ) ≤ (p : ℤ) := by push_cast; exact h2
        have h4 : (∑ i ∈ I, T i : ℕ) ≤ p := by exact_mod_cast h3
        omega
      refine ⟨hTp, ?_⟩
      intro z hz
      by_contra hgt
      have h3 : 3 ≤ h z := by omega
      have hzf : z ∈ U.filter (fun z => 3 ≤ h z) := Finset.mem_filter.mpr ⟨hz, h3⟩
      have hsum0 : ∑ z ∈ U.filter (fun z => 3 ≤ h z),
          (3 * (((h z : ℤ) - 1) * ((h z : ℤ) - 2)) - 2 * (h z : ℤ)) = 0 := by
        rw [Finset.sum_sub_distrib]
        have h1 : ∑ z ∈ U.filter (fun z => 3 ≤ h z), 3 * (((h z : ℤ) - 1) * ((h z : ℤ) - 2)) = 3 * e2 := h3e2.symm
        have h2 : ∑ z ∈ U.filter (fun z => 3 ≤ h z), 2 * (h z : ℤ) = 2 * (p : ℤ) := by
          rw [← Finset.mul_sum, ← hA_sum, ← Nat.cast_sum, hTp]
        rw [h1, h2, heq]
        ring
      have hnonneg : ∀ z ∈ U.filter (fun z => 3 ≤ h z),
          0 ≤ 3 * (((h z : ℤ) - 1) * ((h z : ℤ) - 2)) - 2 * (h z : ℤ) := by
        intro z hz; linarith [hterm z hz]
      have hz0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 z hzf
      have hz3 := hterm_eq z hzf (by linarith)
      omega
    · rintro ⟨hTp, hle⟩
      have hS3 : ∀ z ∈ U.filter (fun z => 3 ≤ h z), h z = 3 := by
        intro z hz
        have h3 := (Finset.mem_filter.mp hz).2
        have := hle z (Finset.mem_filter.mp hz).1
        omega
      calc (3 : ℤ) * e2 = ∑ z ∈ U.filter (fun z => 3 ≤ h z), 3 * (((h z : ℤ) - 1) * ((h z : ℤ) - 2)) := h3e2
        _ = ∑ z ∈ U.filter (fun z => 3 ≤ h z), 2 * (h z : ℤ) := by
              apply Finset.sum_congr rfl
              intro z hz
              rw [hS3 z hz]
              ring
        _ = 2 * ∑ z ∈ U.filter (fun z => 3 ≤ h z), (h z : ℤ) := by rw [← Finset.mul_sum]
        _ = 2 * ∑ i ∈ I, (T i : ℤ) := by rw [hA_sum]
        _ = 2 * (p : ℤ) := by
              rw [← Nat.cast_sum, hTp]
  have hsumP : ∑ z ∈ P, (h z : ℤ) = ∑ z ∈ P ∩ U, (h z : ℤ) := by
    symm
    apply Finset.sum_subset (Finset.inter_subset_left (s₁ := P) (s₂ := U))
    intro z hz hzn
    have hnot : z ∉ U := fun h => hzn (Finset.mem_inter.mpr ⟨hz, h⟩)
    rw [hUzero z hnot]
    simp
  have hsum_inter : (∑ i ∈ I, (((L i) ∩ P).card : ℤ)) = ∑ z ∈ P, (h z : ℤ) := by
    have hpt : ∀ i ∈ I, (((L i) ∩ P).card : ℤ) = ∑ z ∈ P, (if z ∈ L i then (1 : ℤ) else 0) := by
      intro i hi
      have h2 : (L i) ∩ P = P.filter (fun z => z ∈ L i) := by
        ext z; simp [Finset.mem_inter, and_comm]
      rw [h2, Finset.card_filter]
      push_cast
      rfl
    calc ∑ i ∈ I, (((L i) ∩ P).card : ℤ) = ∑ i ∈ I, ∑ z ∈ P, (if z ∈ L i then (1 : ℤ) else 0) :=
          Finset.sum_congr rfl hpt
      _ = ∑ z ∈ P, ∑ i ∈ I, (if z ∈ L i then (1 : ℤ) else 0) := Finset.sum_comm
      _ = ∑ z ∈ P, (h z : ℤ) := by
            apply Finset.sum_congr rfl
            intro z _
            have : (h z : ℤ) = ∑ i ∈ I, (if z ∈ L i then (1 : ℤ) else 0) := by
              have h1 : (h z : ℤ) = (((I.filter fun i => z ∈ L i).card : ℕ) : ℤ) := rfl
              rw [h1, Finset.card_filter]
              push_cast
              rfl
            exact this.symm
  have hMZ : (M : ℤ) = (p : ℤ) * (p + 1) - ∑ z ∈ P, (h z : ℤ) := by
    have hMsum : M + ∑ i ∈ I, ((L i) ∩ P).card = p * (p + 1) := by
      calc M + ∑ i ∈ I, ((L i) ∩ P).card
          = ∑ i ∈ I, ((L i \ P).card + ((L i) ∩ P).card) := by
              show (∑ i ∈ I, (L i \ P).card) + ∑ i ∈ I, ((L i) ∩ P).card = _
              rw [Finset.sum_add_distrib]
        _ = ∑ i ∈ I, (L i).card :=
              Finset.sum_congr rfl (fun i _ => Finset.card_sdiff_add_card_inter (L i) P)
        _ = p * (p + 1) := sumL
    have h1 : (M : ℤ) + ∑ i ∈ I, (((L i) ∩ P).card : ℤ) = (p : ℤ) * (p + 1) := by
      have := congrArg (Nat.cast : ℕ → ℤ) hMsum
      push_cast at this
      exact this
    rw [hsum_inter] at h1
    linarith
  have hRZ : (R : ℤ) = ∑ z ∈ U, ((h z : ℤ) - 1) - ∑ z ∈ P ∩ U, ((h z : ℤ) - 1) := by
    have hRcast : (R : ℤ) = ∑ z ∈ U \ P, ((h z : ℤ) - 1) := by
      show ((∑ z ∈ U \ P, (h z - 1) : ℕ) : ℤ) = ∑ z ∈ U \ P, ((h z : ℤ) - 1)
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro z hz
      have hzU : z ∈ U := (Finset.mem_sdiff.mp hz).1
      have hp1 := hUpos z hzU
      rw [Nat.cast_sub hp1]
      norm_num
    rw [hRcast]
    have hss := Finset.sum_sdiff (s₁ := P ∩ U) (s₂ := U)
      (f := fun z => ((h z : ℤ) - 1)) (Finset.inter_subset_right)
    have heq : U \ (P ∩ U) = U \ P := by
      ext z; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
    rw [heq] at hss
    linarith
  have hBZ : (B : ℤ) = 3 * (p : ℤ) * (p + 1) + 2 * (p : ℤ) + 6 * ((R : ℤ) + ((P \ U).card : ℤ)) := by
    show ((3 * p * (p + 1) + 2 * p + 6 * (R + (P \ U).card) : ℕ) : ℤ) = _
    push_cast
    ring
  have hPcard : (P.card : ℤ) = ((P ∩ U).card : ℤ) + ((P \ U).card : ℤ) := by
    have h := Finset.card_sdiff_add_card_inter P U
    have h' := congrArg (Nat.cast : ℕ → ℤ) h
    push_cast at h'
    linarith
  have hcast : ((6 * (P.card + M) : ℕ) : ℤ) - (B : ℤ) = 3 * e2 - 2 * (p : ℤ) := by
    set X : ℤ := ∑ z ∈ P ∩ U, (h z : ℤ) with hX
    set Y : ℤ := ((P ∩ U).card : ℤ) with hY
    set W : ℤ := ((P \ U).card : ℤ) with hW
    have hSzXY : ∑ z ∈ P ∩ U, ((h z : ℤ) - 1) = X - Y := by
      rw [hX, hY, Finset.sum_sub_distrib]
      simp
    have hStZ : ∑ z ∈ U, ((h z : ℤ) - 1) = (p : ℤ) * (p + 1) - (U.card : ℤ) := by
      rw [Finset.sum_sub_distrib, hsumhZ, Finset.sum_const, nsmul_eq_mul]
      simp
    have h6U : 6 * (U.card : ℤ) = 3 * ((p : ℤ) * (p + 1) + e2) := by linarith [h_inc]
    have hM' : (M : ℤ) = (p : ℤ) * (p + 1) - X := by
      rw [hMZ, hsumP, hX]
    have hP' : (P.card : ℤ) = Y + W := by rw [hPcard, hY, hW]
    have hR' : (R : ℤ) = ((p : ℤ) * (p + 1) - (U.card : ℤ)) - (X - Y) := by
      rw [hRZ, hStZ, hSzXY]
    rw [show ((6 * (P.card + M) : ℕ) : ℤ) = 6 * ((P.card : ℤ) + (M : ℤ)) from by push_cast; ring,
      hP', hM', hBZ, hR']
    linarith [h6U]
  constructor
  · have h1 : (B : ℤ) ≤ ((6 * (P.card + M) : ℕ) : ℤ) := by linarith [hcast, hineq]
    exact_mod_cast h1
  · have hbr : ((6 * (P.card + M) : ℕ) : ℤ) = 6 * ((P.card : ℤ) + (M : ℤ)) := by push_cast; ring
    have h1 : (6 * (P.card + M) : ℕ) = B ↔ (3 : ℤ) * e2 = 2 * (p : ℤ) := by
      constructor
      · intro hb
        have h' := congrArg (Nat.cast : ℕ → ℤ) hb
        push_cast at h'
        linarith [hcast, hbr, h']
      · intro h
        have : ((6 * (P.card + M) : ℕ) : ℤ) = (B : ℤ) := by linarith [hcast, hbr]
        exact_mod_cast this
    rw [h1, hiff]
