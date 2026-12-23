import Conjectures.AbelianCayleyHamilton.StongCartesianProduct.ThreePartA

open SimpleGraph

namespace HamDecomp.StongThree
open HamDecomp.Extend (TwoAt pair except_edge)

/-! ### rotations -/

def sh (n r c : ℕ) : ℕ := if r ≤ c then c - r else c + n - r

def rot (n r : ℕ) (hr : r < n) : Fin n ≃ Fin n where
  toFun c := ⟨sh n r c, by have := c.isLt; unfold sh; split_ifs <;> omega⟩
  invFun c := ⟨if c.val + r < n then c + r else c + r - n, by have := c.isLt; split_ifs <;> omega⟩
  left_inv c := by
    have := c.isLt
    apply Fin.ext; dsimp only [sh]; split_ifs <;> omega
  right_inv c := by
    have := c.isLt
    apply Fin.ext; dsimp only [sh]; split_ifs <;> omega

lemma rot_val {n r : ℕ} (hr : r < n) (c : Fin n) : (rot n r hr c).val = sh n r c := rfl

lemma nxt_sh {n r a b : ℕ} (hr : r < n) (ha : a < n) (hb : b < n) :
    nxt n (sh n r a) = sh n r b ↔ nxt n a = b := by
  unfold nxt sh; split_ifs <;> omega

section use
variable {V : Type} {n j : ℕ} {H K₁ K₂ K₃ : SimpleGraph V} {L : V ≃ Fin n}

lemma Tri.rot (ht : Tri n H K₁ K₂ K₃ L) {r : ℕ} (hr : r < n) :
    Tri n H K₁ K₂ K₃ (L.trans (rot n r hr)) := by
  refine ⟨ht.hH, fun u v => ?_, ht.d12, ht.d13, ht.d23⟩
  rw [ht.h1]
  simp only [Equiv.trans_apply, rot_val]
  rw [nxt_sh hr (L u).isLt (L v).isLt, nxt_sh hr (L v).isLt (L u).isLt]

def Goal (H : SimpleGraph V) : Prop :=
  ∀ m, 3 ≤ m → m % 2 = 1 → PermDecomp (boxProd (cycleGraph m) H) 4

lemma base_ready2 {x y z : V} (hxy : K₂.Adj x y) (hyz : K₂.Adj y z) (hxz : x ≠ z)
    (ex : vA j 0 (L x)) (ey : vA j 0 (L y)) (oy : vA j 1 (L y)) (oz : vA j 1 (L z)) :
    Ready (base n j K₂ K₃ L) K₂ 2 x y z :=
  ⟨hxy, hyz, hxz, fun _ _ _ h => base_κ2.2 h, base_col0.2 ex, base_col0.2 ey, base_col0.2 oy,
    base_col0.2 oz⟩

lemma psw_ready3 {s : Pat V} (d23 : ∀ u v, K₂.Adj u v → ¬ K₃.Adj u v) {x y z x' y' z' : V}
    (hs : ∀ τ u v, K₃.Adj u v → s.κ τ u v = 3)
    (hxy : K₂.Adj x y) (hyz : K₂.Adj y z)
    (hxy' : K₃.Adj x' y') (hyz' : K₃.Adj y' z') (hxz' : x' ≠ z')
    (ex : s.col 0 x' = 0) (ey : s.col 0 y' = 0) (oy : s.col 1 y' = 0) (oz : s.col 1 z' = 0)
    (h1 : x' ≠ x ∧ x' ≠ y) (h2 : y' ≠ x ∧ y' ≠ y ∧ y' ≠ z) (h3 : z' ≠ y ∧ z' ≠ z) :
    Ready (psw 2 x y z s) K₃ 3 x' y' z' := by
  refine ⟨hxy', hyz', hxz', ?_, ?_, ?_, ?_, ?_⟩
  · intro τ u v h
    rw [psw_κ_zero, ite_eq_right_of_eq_false _ _ (eq_false ?_)]
    · exact hs τ u v h
    · rintro (⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
      · exact d23 _ _ hyz h
      · exact d23 _ _ hyz h.symm
      · exact d23 _ _ hxy h
      · exact d23 _ _ hxy h.symm
  · rw [psw_col]; simp [h1, ex]
  · rw [psw_col]; simp [h2, ey]
  · rw [psw_col]; simp [h2, oy]
  · rw [psw_col]; simp [h3, oz]

/-- everything but colour `0` is known -/
theorem finish [Fintype V] [Nonempty V] (hn : 4 ≤ n) (hp : Par n j) (ht : Tri n H K₁ K₂ K₃ L)
    (c2 : K₂.Connected) (t2 : Two K₂) (c3 : K₃.Connected) (t3 : Two K₃) {x y z x' y' z' : V}
    (r2 : Ready (base n j K₂ K₃ L) K₂ 2 x y z)
    (r3 : Ready (psw 2 x y z (base n j K₂ K₃ L)) K₃ 3 x' y' z')
    (c0 : Conn H (psw 3 x' y' z' (psw 2 x y z (base n j K₂ K₃ L))) 0)
    (l0 : Link H (psw 3 x' y' z' (psw 2 x y z (base n j K₂ K₃ L))) 0) : Goal H := by
  intro m hm ho
  exact core base_symm (base_two hn hp ht t2 t3) (base_conn1 hn hp ht) (base_link1 hn hp ht)
    (fun u v h => (ht.hH u v).2 (Or.inr (Or.inl h)))
    (fun u v h => (ht.hH u v).2 (Or.inr (Or.inr h))) r2 r3 c2 t2 c3 t3 c0 l0 hm ho

/-- six plain columns are enough -/
theorem plain_case [Fintype V] [Nonempty V] (hn : 4 ≤ n) (hp : Par n j)
    (ht : Tri n H K₁ K₂ K₃ L)
    (c2 : K₂.Connected) (t2 : Two K₂) (c3 : K₃.Connected) (t3 : Two K₃) {x y z x' y' z' : V}
    (hxy : K₂.Adj x y) (hyz : K₂.Adj y z) (hxz : x ≠ z)
    (hxy' : K₃.Adj x' y') (hyz' : K₃.Adj y' z') (hxz' : x' ≠ z')
    (dis : ∀ u, (u = x ∨ u = y ∨ u = z) → ¬ (u = x' ∨ u = y' ∨ u = z'))
    (f : ∀ u, (u = x ∨ u = y ∨ u = z) ∨ (u = x' ∨ u = y' ∨ u = z') →
      vA j 0 (L u) ∧ vA j 1 (L u)) : Goal H := by
  have e2 : ∀ u v, K₂.Adj u v → H.Adj u v := fun u v h => (ht.hH u v).2 (Or.inr (Or.inl h))
  have e3 : ∀ u v, K₃.Adj u v → H.Adj u v := fun u v h => (ht.hH u v).2 (Or.inr (Or.inr h))
  have b0 := base_conn0 hn hp ht
  have bl := base_link0 hn hp ht
  have b2 := base_two hn hp ht t2 t3
  have bs : Symm H (base n j K₂ K₃ L) := base_symm
  -- after the first exchange
  have second : ∀ a b, (a = x ∧ b = z) ∨ (a = z ∧ b = x) →
      Conn H (psw 2 a y b (base n j K₂ K₃ L)) 0 → Goal H := by
    intro a b hab hc
    have hset : ∀ u, (u = a ∨ u = y ∨ u = b) → (u = x ∨ u = y ∨ u = z) := by
      intro u
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact id
      · rintro (h | h | h) <;> simp [h]
    have hay : K₂.Adj a y := by rcases hab with ⟨rfl, _⟩ | ⟨rfl, _⟩; exacts [hxy, hyz.symm]
    have hyb : K₂.Adj y b := by rcases hab with ⟨_, rfl⟩ | ⟨_, rfl⟩; exacts [hyz, hxy.symm]
    have nab : a ≠ b := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hxz, hxz.symm]
    have fa := f a (Or.inl (hset a (Or.inl rfl)))
    have fy := f y (Or.inl (Or.inr (Or.inl rfl)))
    have fb := f b (Or.inl (hset b (Or.inr (Or.inr rfl))))
    have r2 : Ready (base n j K₂ K₃ L) K₂ 2 a y b :=
      base_ready2 hay hyb nab fa.1 fy.1 fy.2 fb.2
    have hl : Link H (psw 2 a y b (base n j K₂ K₃ L)) 0 :=
      triple_link bl (e2 _ _ hay) (e2 _ _ hyb) nab 2 fun u hu =>
        ⟨base_col0.2 (f u (Or.inl (hset u hu))).1, base_col0.2 (f u (Or.inl (hset u hu))).2⟩
    have ne : ∀ u, (u = x' ∨ u = y' ∨ u = z') → u ≠ a ∧ u ≠ y ∧ u ≠ b := fun u hu =>
      ⟨fun h => dis u (hset u (Or.inl h)) hu, fun h => dis u (hset u (Or.inr (Or.inl h))) hu,
        fun h => dis u (hset u (Or.inr (Or.inr h))) hu⟩
    have r3 : ∀ a' b', (a' = x' ∧ b' = z') ∨ (a' = z' ∧ b' = x') →
        Ready (psw 2 a y b (base n j K₂ K₃ L)) K₃ 3 a' y' b' := by
      intro a' b' hab'
      have m1 : a' = x' ∨ a' = y' ∨ a' = z' := by rcases hab' with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
      have m3 : b' = x' ∨ b' = y' ∨ b' = z' := by rcases hab' with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
      have m2 : y' = x' ∨ y' = y' ∨ y' = z' := Or.inr (Or.inl rfl)
      have hay' : K₃.Adj a' y' := by
        rcases hab' with ⟨rfl, _⟩ | ⟨rfl, _⟩; exacts [hxy', hyz'.symm]
      have hyb' : K₃.Adj y' b' := by
        rcases hab' with ⟨_, rfl⟩ | ⟨_, rfl⟩; exacts [hyz', hxy'.symm]
      have nab' : a' ≠ b' := by
        rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hxz', hxz'.symm]
      exact psw_ready3 ht.d23 (fun τ u v h => (base_κ3 ht).2 h) hay hyb hay' hyb' nab'
        (base_col0.2 (f _ (Or.inr m1)).1) (base_col0.2 (f _ (Or.inr m2)).1)
        (base_col0.2 (f _ (Or.inr m2)).2) (base_col0.2 (f _ (Or.inr m3)).2)
        ⟨(ne _ m1).1, (ne _ m1).2.1⟩ (ne _ m2) (ne _ m3).2
    have hf : ∀ u, (u = x' ∨ u = y' ∨ u = z') →
        (psw 2 a y b (base n j K₂ K₃ L)).col 0 u = 0 ∧
          (psw 2 a y b (base n j K₂ K₃ L)).col 1 u = 0 := by
      intro u hu
      have h1 := ne u hu
      have h3 := f u (Or.inr hu)
      constructor
      · rw [psw_col]; simp [h1, base_col0.2 h3.1]
      · rw [psw_col]; simp [h1, base_col0.2 h3.2]
    have hf' : ∀ u, (u = z' ∨ u = y' ∨ u = x') →
        (psw 2 a y b (base n j K₂ K₃ L)).col 0 u = 0 ∧
          (psw 2 a y b (base n j K₂ K₃ L)).col 1 u = 0 := by
      rintro u (h | h | h) <;> exact hf u (by simp [h])
    rcases triple (psw_symm bs _ _ _ _) (r2.two e2 b2) hc hl (e3 _ _ hxy') (e3 _ _ hyz') hxz' 3 hf
      with h | h
    · exact finish hn hp ht c2 t2 c3 t3 r2 (r3 x' z' (Or.inl ⟨rfl, rfl⟩)) h
        (triple_link hl (e3 _ _ hxy') (e3 _ _ hyz') hxz' 3 hf)
    · exact finish hn hp ht c2 t2 c3 t3 r2 (r3 z' x' (Or.inr ⟨rfl, rfl⟩)) h
        (triple_link hl (e3 _ _ hyz'.symm) (e3 _ _ hxy'.symm) hxz'.symm 3 hf')
  rcases triple bs b2 b0 bl (e2 _ _ hxy) (e2 _ _ hyz) hxz 2 (fun u hu =>
    ⟨base_col0.2 (f u (Or.inl hu)).1, base_col0.2 (f u (Or.inl hu)).2⟩) with h | h
  · exact second x z (Or.inl ⟨rfl, rfl⟩) h
  · exact second z x (Or.inr ⟨rfl, rfl⟩) h

end use

/-! ### selection for `13 ≤ n` -/

lemma exists_pair {V : Type} [Fintype V] {K₂ K₃ : SimpleGraph V} (t2 : Two K₂) (t3 : Two K₃)
    (hn : 10 ≤ Fintype.card V) :
    ∃ x y z x' y' z', K₂.Adj x y ∧ K₂.Adj y z ∧ x ≠ z ∧ K₃.Adj x' y' ∧ K₃.Adj y' z' ∧ x' ≠ z' ∧
      ∀ u, (u = x ∨ u = y ∨ u = z) → ¬ (u = x' ∨ u = y' ∨ u = z') := by
  classical
  choose a b hab h2 using t2
  choose a' b' hab' h3 using t3
  let S : V → Finset V := fun v => {v, a v, b v}
  let S' : V → Finset V := fun v => {v, a' v, b' v}
  have mS : ∀ v w, w ∈ S v ↔ w = v ∨ K₂.Adj v w := fun v w => by simp [S, h2]
  have mS' : ∀ v w, w ∈ S' v ↔ w = v ∨ K₃.Adj v w := fun v w => by simp [S', h3]
  have key : ∃ y y', Disjoint (S y) (S' y') := by
    by_contra hcon
    push Not at hcon
    have hsub : (Finset.univ : Finset (V × V)) ⊆ Finset.univ.biUnion fun w => S w ×ˢ S' w := by
      rintro ⟨y, y'⟩ _
      obtain ⟨w, hw, hw'⟩ := Finset.not_disjoint_iff.1 (hcon y y')
      refine Finset.mem_biUnion.2 ⟨w, Finset.mem_univ _, Finset.mem_product.2 ⟨?_, ?_⟩⟩
      · rw [mS] at hw ⊢
        exact hw.imp Eq.symm fun h => h.symm
      · rw [mS'] at hw' ⊢
        exact hw'.imp Eq.symm fun h => h.symm
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul _ _ 9 (by
      intro w _
      rw [Finset.card_product]
      exact Nat.mul_le_mul (Finset.card_le_three) (Finset.card_le_three)))
    rw [Finset.card_univ, Fintype.card_prod, Finset.card_univ] at h1
    nlinarith
  obtain ⟨y, y', hd⟩ := key
  refine ⟨a y, y, b y, a' y', y', b' y', ((h2 y _).2 (Or.inl rfl)).symm, (h2 y _).2 (Or.inr rfl),
    hab y, ((h3 y' _).2 (Or.inl rfl)).symm, (h3 y' _).2 (Or.inr rfl), hab' y', ?_⟩
  intro u hu hu'
  have k1 : u ∈ S y := by simp only [S, Finset.mem_insert, Finset.mem_singleton]; tauto
  have k2 : u ∈ S' y' := by simp only [S', Finset.mem_insert, Finset.mem_singleton]; tauto
  exact Finset.disjoint_left.1 hd k1 k2

lemma prv_nxt {n c : ℕ} (hc : c < n) : prv n (nxt n c) = c := by
  by_cases h : c + 1 = n
  · rw [nxt_last h]; unfold prv; simp only [↓reduceIte]; omega
  · rw [nxt_lt (by omega)]; unfold prv; simp

lemma exists_rot {n : ℕ} (hn : 13 ≤ n) (R : Finset ℕ) (hR : R.card ≤ 6) (hlt : ∀ c ∈ R, c < n) :
    ∃ r j, r < n ∧ Par n j ∧ ∀ c ∈ R, sh n r c ≠ 0 ∧ sh n r c ≠ 1 ∧ sh n r c ≠ j ∧
      sh n r c ≠ j + 1 := by
  rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
  · obtain ⟨h, rfl⟩ : ∃ h, n = 2 * h := ⟨n / 2, by omega⟩
    have he : ∃ i, i < h ∧ 2 * i ∉ R ∧ 2 * i + 1 ∉ R := by
      by_contra hc
      push Not at hc
      have : Finset.range h ⊆ R.image fun c => c / 2 := by
        intro i hi
        rw [Finset.mem_image]
        by_cases h1 : 2 * i ∈ R
        · exact ⟨_, h1, by omega⟩
        · exact ⟨_, hc i (Finset.mem_range.1 hi) h1, by omega⟩
      have := (Finset.card_le_card this).trans Finset.card_image_le
      rw [Finset.card_range] at this
      omega
    have hf : ∃ i, i < h ∧ 2 * i + 1 ∉ R ∧ nxt (2 * h) (2 * i + 1) ∉ R := by
      by_contra hc
      push Not at hc
      have : Finset.range h ⊆ R.image fun c => prv (2 * h) c / 2 := by
        intro i hi
        rw [Finset.mem_image]
        have hi := Finset.mem_range.1 hi
        by_cases h1 : 2 * i + 1 ∈ R
        · exact ⟨_, h1, by rw [show prv (2 * h) (2 * i + 1) = 2 * i from rfl]; omega⟩
        · exact ⟨_, hc i hi h1, by rw [prv_nxt (by omega)]; omega⟩
      have := (Finset.card_le_card this).trans Finset.card_image_le
      rw [Finset.card_range] at this
      omega
    obtain ⟨i, hi, i1, i2⟩ := he
    obtain ⟨k, hk, k1, k2⟩ := hf
    have ne : ∀ c ∈ R, c ≠ 2 * i ∧ c ≠ 2 * i + 1 ∧ c ≠ 2 * k + 1 ∧ c ≠ nxt (2 * h) (2 * k + 1) :=
      fun c hc => ⟨fun e => i1 (e ▸ hc), fun e => i2 (e ▸ hc), fun e => k1 (e ▸ hc),
        fun e => k2 (e ▸ hc)⟩
    by_cases hs : sh (2 * h) (2 * i) (2 * k + 1) + 2 < 2 * h
    · refine ⟨2 * i, sh (2 * h) (2 * i) (2 * k + 1), by omega, Or.inr ⟨h2, ?_, hs⟩, ?_⟩
      · unfold sh; split_ifs <;> omega
      · intro c hc
        have h3 := ne c hc
        have h4 := hlt c hc
        unfold nxt at h3
        unfold sh at hs ⊢
        split_ifs at * <;> omega
    · refine ⟨2 * k + 1, 1, by omega, Or.inr ⟨h2, rfl, by omega⟩, ?_⟩
      intro c hc
      have h3 := ne c hc
      have h4 := hlt c hc
      unfold nxt at h3
      unfold sh at hs ⊢
      split_ifs at * <;> omega
  · have he : ∃ c, c < n ∧ c ∉ R ∧ nxt n c ∉ R := by
      by_contra hc
      push Not at hc
      have : Finset.range n ⊆ R ∪ R.image (prv n) := by
        intro i hi
        have hi := Finset.mem_range.1 hi
        rw [Finset.mem_union, Finset.mem_image]
        by_cases h1 : i ∈ R
        · exact Or.inl h1
        · exact Or.inr ⟨_, hc i hi h1, prv_nxt hi⟩
      have h1 := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
      have h3 : (R.image (prv n)).card ≤ R.card := Finset.card_image_le
      rw [Finset.card_range] at h1
      omega
    obtain ⟨r, hr, r1, r2⟩ := he
    refine ⟨r, n, hr, Or.inl ⟨h2, rfl⟩, ?_⟩
    intro c hc
    have h3 : c ≠ r ∧ c ≠ nxt n r := ⟨fun e => r1 (e ▸ hc), fun e => r2 (e ▸ hc)⟩
    have h4 := hlt c hc
    unfold nxt at h3
    unfold sh
    split_ifs at * <;> omega

theorem large {V : Type} [Fintype V] {n : ℕ} {H K₁ K₂ K₃ : SimpleGraph V} {L : V ≃ Fin n}
    (hn : 13 ≤ n) (ht : Tri n H K₁ K₂ K₃ L)
    (c2 : K₂.Connected) (t2 : Two K₂) (c3 : K₃.Connected) (t3 : Two K₃) : Goal H := by
  classical
  have : Nonempty V := ⟨L.symm ⟨0, by omega⟩⟩
  obtain ⟨x, y, z, x', y', z', a1, a2, a3, a4, a5, a6, a7⟩ := exists_pair t2 t3 (by
    rw [Fintype.card_congr L, Fintype.card_fin]; omega)
  let R : Finset V := {x, y, z} ∪ {x', y', z'}
  obtain ⟨r, j, hr, hp, hh⟩ := exists_rot hn (R.image fun v => (L v).val)
    (Finset.card_image_le.trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_le_three Finset.card_le_three)))
    (by intro c hc; obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 hc; exact (L v).isLt)
  refine plain_case (j := j) (by omega) hp (ht.rot hr) c2 t2 c3 t3 a1 a2 a3 a4 a5 a6 a7 ?_
  intro u hu
  have hu' : u ∈ R := by
    simp only [R, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; exact hu
  have := hh _ (Finset.mem_image.2 ⟨u, hu', rfl⟩)
  rw [Equiv.trans_apply, rot_val]
  exact ⟨vA0.2 ⟨this.2.1, this.2.2.2⟩, vA1.2 ⟨this.1, this.2.2.1⟩⟩

end HamDecomp.StongThree

namespace HamDecomp.StongThree
open HamDecomp.Extend (TwoAt pair except_edge)

/-! ### bit masks -/

def tb (m k : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight m k) 1) 1

lemma tb_eq (m k : ℕ) : tb m k = m.testBit k := by
  have h : Nat.land (Nat.shiftRight m k) 1 = m / 2 ^ k % 2 := by
    change (m >>> k) &&& 1 = _
    rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  unfold tb
  rw [h, Nat.testBit_eq_decide_div_mod_eq, Bool.eq_iff_iff, decide_eq_true_iff]
  exact ⟨Nat.eq_of_beq_eq_true, fun e => by rw [e]; rfl⟩

def st (a b m : ℕ) : ℕ :=
  cond (tb m a || tb m b) (Nat.lor (Nat.lor m (Nat.pow 2 a)) (Nat.pow 2 b)) m

def pass : List (ℕ × ℕ) → ℕ → ℕ
  | [], m => m
  | e :: l, m => pass l (st e.1 e.2 m)

def flood : ℕ → List (ℕ × ℕ) → ℕ → ℕ → Bool
  | 0, _, full, m => Nat.beq m full
  | k + 1, G, full, m => cond (Nat.beq m full) true (flood k G full (pass G m))

lemma st_sound {Q : ℕ → Prop} {a b m : ℕ} (h : Q a ↔ Q b) (hm : ∀ k, m.testBit k = true → Q k) :
    ∀ k, (st a b m).testBit k = true → Q k := by
  intro k
  unfold st
  cases hc : (tb m a || tb m b) with
  | false => exact hm k
  | true =>
    have hab : Q a ∧ Q b := by
      rw [Bool.or_eq_true, tb_eq, tb_eq] at hc
      rcases hc with hc | hc
      · exact ⟨hm a hc, h.1 (hm a hc)⟩
      · exact ⟨h.2 (hm b hc), hm b hc⟩
    change ((m ||| 2 ^ a) ||| 2 ^ b).testBit k = true → _
    rw [Nat.testBit_lor, Nat.testBit_lor, Nat.testBit_two_pow, Nat.testBit_two_pow,
      Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff]
    rintro ((h1 | rfl) | rfl)
    · exact hm k h1
    · exact hab.1
    · exact hab.2

lemma pass_sound {Q : ℕ → Prop} (l : List (ℕ × ℕ)) (h : ∀ e ∈ l, Q e.1 ↔ Q e.2) :
    ∀ m : ℕ, (∀ k, m.testBit k = true → Q k) → ∀ k, (pass l m).testBit k = true → Q k := by
  induction l with
  | nil => intro m hm; exact hm
  | cons e l ih =>
    intro m hm
    exact ih (fun e' he => h e' (List.mem_cons_of_mem _ he)) _
      (st_sound (h e List.mem_cons_self) hm)

lemma flood_sound {Q : ℕ → Prop} {G : List (ℕ × ℕ)} (h : ∀ e ∈ G, Q e.1 ↔ Q e.2) {full : ℕ}
    (k : ℕ) : ∀ m : ℕ, (∀ i, m.testBit i = true → Q i) → flood k G full m = true →
      ∀ i, full.testBit i = true → Q i := by
  induction k with
  | zero =>
    intro m hm hf i hi
    exact hm i (by rw [Nat.eq_of_beq_eq_true hf]; exact hi)
  | succ k ih =>
    intro m hm hf i hi
    unfold flood at hf
    cases hc : Nat.beq m full with
    | true => exact hm i (by rw [Nat.eq_of_beq_eq_true hc]; exact hi)
    | false =>
      rw [hc] at hf
      exact ih _ (pass_sound G h m hm) hf i hi

/-! ### the edges of colour `0` -/

instance (j : ℕ) (γ : Fin 3) (c : ℕ) : Decidable (vA j γ c) := by unfold vA; infer_instance
instance (j : ℕ) (γ : Fin 3) (c : ℕ) : Decidable (hA j γ c) := by unfold hA; infer_instance
instance (n j : ℕ) : Decidable (Par n j) := by unfold Par; infer_instance

def eE (n j c : ℕ) : List (ℕ × ℕ × ℕ) := if vA j 0 c then [(c, n + c, c)] else []
def eO (n j c : ℕ) : List (ℕ × ℕ × ℕ) := if vA j 1 c then [(n + c, 2 * n + c, n + c)] else []
def eW (n j c : ℕ) : List (ℕ × ℕ × ℕ) := if vA j 2 c then [(2 * n + c, c, 2 * n)] else []
def eH (n j : ℕ) (τ : Fin 3) (c : ℕ) : List (ℕ × ℕ × ℕ) :=
  if hA j τ c then [(τ.val * n + c, τ.val * n + nxt n c, 2 * n)] else []

def colm (n j c : ℕ) : List (ℕ × ℕ × ℕ) :=
  cond (decide (c % 2 = 0) != decide (j < c)) (eE n j c ++ eO n j c) (eO n j c ++ eE n j c) ++
    (eW n j c ++ (eH n j 0 c ++ (eH n j 2 c ++ eH n j 1 c)))

def ents (n j : ℕ) : List (ℕ × ℕ × ℕ) := (List.range n).flatMap (colm n j)

lemma mem_ents {n j : ℕ} {e : ℕ × ℕ × ℕ} (h : e ∈ ents n j) : ∃ c < n,
    (vA j 0 c ∧ e = (c, n + c, c)) ∨ (vA j 1 c ∧ e = (n + c, 2 * n + c, n + c)) ∨
    (vA j 2 c ∧ e = (2 * n + c, c, 2 * n)) ∨
    ∃ τ : Fin 3, hA j τ c ∧ e = (τ.val * n + c, τ.val * n + nxt n c, 2 * n) := by
  unfold ents at h
  rw [List.mem_flatMap] at h
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, List.mem_range.1 hc, ?_⟩
  have m1 : e ∈ eE n j c → vA j 0 c ∧ e = (c, n + c, c) := by
    unfold eE; intro h; split_ifs at h with h1
    · exact ⟨h1, List.mem_singleton.1 h⟩
    · exact absurd h List.not_mem_nil
  have m2 : e ∈ eO n j c → vA j 1 c ∧ e = (n + c, 2 * n + c, n + c) := by
    unfold eO; intro h; split_ifs at h with h1
    · exact ⟨h1, List.mem_singleton.1 h⟩
    · exact absurd h List.not_mem_nil
  have m3 : e ∈ eW n j c → vA j 2 c ∧ e = (2 * n + c, c, 2 * n) := by
    unfold eW; intro h; split_ifs at h with h1
    · exact ⟨h1, List.mem_singleton.1 h⟩
    · exact absurd h List.not_mem_nil
  have m4 : ∀ τ, e ∈ eH n j τ c →
      hA j τ c ∧ e = (τ.val * n + c, τ.val * n + nxt n c, 2 * n) := by
    intro τ
    unfold eH; intro h; split_ifs at h with h1
    · exact ⟨h1, List.mem_singleton.1 h⟩
    · exact absurd h List.not_mem_nil
  unfold colm at h
  rw [List.mem_append, List.mem_append, List.mem_append, List.mem_append] at h
  rcases h with h | h | h | h | h
  · have h' : e ∈ eE n j c ∨ e ∈ eO n j c := by
      cases hb : (decide (c % 2 = 0) != decide (j < c)) with
      | true => rw [hb] at h; exact List.mem_append.1 h
      | false => rw [hb] at h; exact (List.mem_append.1 h).symm
    rcases h' with h | h
    · exact Or.inl (m1 h)
    · exact Or.inr (Or.inl (m2 h))
  · exact Or.inr (Or.inr (Or.inl (m3 h)))
  · exact Or.inr (Or.inr (Or.inr ⟨0, m4 0 h⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨2, m4 2 h⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨1, m4 1 h⟩))

def keep (cut : ℕ) : List (ℕ × ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | e :: l => cond (tb cut e.2.2) (keep cut l) ((e.1, e.2.1) :: keep cut l)

lemma mem_keep {cut : ℕ} {l : List (ℕ × ℕ × ℕ)} {f : ℕ × ℕ} (h : f ∈ keep cut l) :
    ∃ e ∈ l, cut.testBit e.2.2 = false ∧ f = (e.1, e.2.1) := by
  induction l with
  | nil => exact absurd h List.not_mem_nil
  | cons e l ih =>
    unfold keep at h
    cases hc : tb cut e.2.2 with
    | true =>
      rw [hc] at h
      obtain ⟨e', h1, h2⟩ := ih h
      exact ⟨e', List.mem_cons_of_mem _ h1, h2⟩
    | false =>
      rw [hc] at h
      rcases List.mem_cons.1 h with h | h
      · exact ⟨e, List.mem_cons_self, by rw [← tb_eq, hc], h⟩
      · obtain ⟨e', h1, h2⟩ := ih h
        exact ⟨e', List.mem_cons_of_mem _ h1, h2⟩

def chs (n a b c : ℕ) : List (ℕ × ℕ) :=
  [(a, b), (n + a, n + b), (n + b, n + c), (2 * n + b, 2 * n + c)]

def m4 (a b c d : ℕ) : ℕ :=
  Nat.lor (Nat.lor (Nat.pow 2 a) (Nat.pow 2 b)) (Nat.lor (Nat.pow 2 c) (Nat.pow 2 d))

lemma m4_bit {a b c d k : ℕ} :
    (m4 a b c d).testBit k = true ↔ (a = k ∨ b = k) ∨ (c = k ∨ d = k) := by
  change ((2 ^ a ||| 2 ^ b) ||| (2 ^ c ||| 2 ^ d)).testBit k = true ↔ _
  rw [Nat.testBit_lor, Nat.testBit_lor, Nat.testBit_lor, Nat.testBit_two_pow, Nat.testBit_two_pow,
    Nat.testBit_two_pow, Nat.testBit_two_pow]
  simp only [Bool.or_eq_true, decide_eq_true_iff]

/-- columns with a free vertical -/
def bm (j : ℕ) (γ : Fin 3) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if vA j γ k then Nat.lor (bm j γ k) (Nat.pow 2 k) else bm j γ k

lemma bm_bit {j : ℕ} {γ : Fin 3} (n k : ℕ) :
    (bm j γ n).testBit k = true → k < n ∧ vA j γ k := by
  induction n with
  | zero => unfold bm; rw [Nat.zero_testBit]; intro h; exact absurd h (by decide)
  | succ n ih =>
    unfold bm
    split_ifs with h
    · change ((bm j γ n) ||| 2 ^ n).testBit k = true → _
      rw [Nat.testBit_lor, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_iff]
      rintro (h1 | rfl)
      · exact ⟨(ih h1).1.trans (Nat.lt_succ_self n), (ih h1).2⟩
      · exact ⟨Nat.lt_succ_self _, h⟩
    · intro h1
      exact ⟨(ih h1).1.trans (Nat.lt_succ_self n), (ih h1).2⟩

def seed (n j : ℕ) (γ : Fin 3) (cut : ℕ) : ℕ :=
  Nat.land (bm j γ n) (Nat.xor cut (Nat.sub (Nat.pow 2 n) 1))

lemma seed_bit {n j : ℕ} {γ : Fin 3} {cut k : ℕ} (h : (seed n j γ cut).testBit k = true) :
    k < n ∧ vA j γ k ∧ cut.testBit k = false := by
  change ((bm j γ n) &&& (cut ^^^ (2 ^ n - 1))).testBit k = true at h
  rw [Nat.testBit_land, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Bool.and_eq_true] at h
  have h1 := bm_bit n k h.1
  refine ⟨h1.1, h1.2, ?_⟩
  have h2 := h.2
  simp only [h1.1, decide_true, Bool.xor_true, Bool.not_eq_true'] at h2
  exact h2

def ne' (a b : ℕ) : Bool := !(Nat.beq a b)

lemma ne'_iff {a b : ℕ} (h : ne' a b = true) : a ≠ b := by
  rintro rfl
  unfold ne' at h
  rw [Nat.beq_refl] at h
  exact absurd h (by decide)

def freeOK (j a b c u y w : ℕ) : Bool :=
  (decide (vA j 0 a) && (decide (vA j 0 b) && (decide (vA j 1 b) && decide (vA j 1 c)))) &&
  ((decide (vA j 0 u) && (decide (vA j 0 y) && (decide (vA j 1 y) && decide (vA j 1 w)))) &&
  ((ne' u a && ne' u b) && ((ne' y a && (ne' y b && ne' y c)) && (ne' w b && ne' w c))))

def chords (n a b c u y w : ℕ) : List (ℕ × ℕ) := chs n a b c ++ chs n u y w

def allE (n a b c u y w : ℕ) (K : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  K ++ (chords n a b c u y w ++ (K.reverse ++ chords n a b c u y w))

def midE (n j a b c u y w : ℕ) : List (ℕ × ℕ) :=
  (0, 1) :: (a, b) :: (b, c) :: (u, y) :: (y, w) :: (if j < n then [(j, j + 1)] else [])

def leafOK (n j : ℕ) (E : List (ℕ × ℕ × ℕ)) (a b c u y w : ℕ) : Bool :=
  freeOK j a b c u y w &&
  (flood 4 (allE n a b c u y w (keep (Nat.lor (m4 a b u y) (m4 (n + b) (n + c) (n + y) (n + w))) E))
    (Nat.sub (Nat.pow 2 (3 * n)) 1) 1 &&
  (flood 6 (midE n j a b c u y w) (Nat.sub (Nat.pow 2 n) 1) (seed n j 0 (m4 a b u y)) &&
   flood 6 (midE n j a b c u y w) (Nat.sub (Nat.pow 2 n) 1) (seed n j 1 (m4 b c y w))))

section sound
variable {V : Type} {n j : ℕ} {H K₁ K₂ K₃ : SimpleGraph V} {L : V ≃ Fin n}

lemma psw_keep0 {s : Pat V} {c : Fin 4} {x y z u v : V} {τ : Fin 3} (h : s.κ τ u v = 0) :
    (psw c x y z s).κ τ u v = 0 := by
  classical
  rw [psw_κ_zero]; split_ifs
  · rfl
  · exact h

lemma psw_col0 {s : Pat V} {c : Fin 4} {x y z v : V} {γ : Fin 3} (h : s.col γ v = 0)
    (h1 : γ = 1 → v ≠ y ∧ v ≠ z) (h0 : γ = 0 → v ≠ x ∧ v ≠ y) :
    (psw c x y z s).col γ v = 0 := by
  classical
  rw [psw_col, ite_eq_right_of_eq_false _ _ (eq_false ?_)]
  · exact h
  · rintro (⟨e, h2 | h2⟩ | ⟨e, h2 | h2⟩)
    · exact (h1 e).1 h2
    · exact (h1 e).2 h2
    · exact (h0 e).1 h2
    · exact (h0 e).2 h2

lemma psw_new {s : Pat V} {c : Fin 4} {x y z : V} :
    (∀ τ : Fin 3, τ ≠ 2 → (psw c x y z s).κ τ x y = 0) ∧
    (∀ τ : Fin 3, τ ≠ 0 → (psw c x y z s).κ τ y z = 0) := by
  classical
  constructor
  · intro τ h
    rw [psw_κ_zero, ite_eq_left_of_eq_true _ _ (eq_true (Or.inr ⟨h, Or.inl ⟨rfl, rfl⟩⟩))]
  · intro τ h
    rw [psw_κ_zero, ite_eq_left_of_eq_true _ _ (eq_true (Or.inl ⟨h, Or.inl ⟨rfl, rfl⟩⟩))]

/-- codes of points -/
def cd (n : ℕ) (L : V ≃ Fin n) (p : Fin 3 → V → Prop) (k : ℕ) : Prop :=
  ∀ (τ : Fin 3) (v : V), k = τ.val * n + (L v).val → p τ v

lemma cd_iff {p : Fin 3 → V → Prop} (τ : Fin 3) (v : V) {k : ℕ}
    (hk : k = τ.val * n + (L v).val) : cd n L p k ↔ p τ v := by
  constructor
  · intro h; exact h τ v hk
  · intro h τ' v' h'
    have e : τ = τ' ∧ (L v).val = (L v').val := by
      have h1 := (L v).isLt
      have h2 := (L v').isLt
      rw [hk] at h'
      have t1 := τ.isLt
      have t2 := τ'.isLt
      rw [Fin.ext_iff]
      generalize τ.val = t at *
      generalize τ'.val = t' at *
      obtain rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 := by omega
      all_goals obtain rfl | rfl | rfl : t' = 0 ∨ t' = 1 ∨ t' = 2 := by omega
      all_goals omega
    obtain ⟨rfl, e⟩ := e
    rwa [← L.injective (Fin.ext e)]

theorem leaf_sound [Fintype V] (hn : 4 ≤ n) (hp : Par n j) (ht : Tri n H K₁ K₂ K₃ L)
    (c2 : K₂.Connected) (t2 : Two K₂) (c3 : K₃.Connected) (t3 : Two K₃) {x y z x' y' z' : V}
    (hxy : K₂.Adj x y) (hyz : K₂.Adj y z) (hxz : x ≠ z)
    (hxy' : K₃.Adj x' y') (hyz' : K₃.Adj y' z') (hxz' : x' ≠ z')
    (hl : leafOK n j (ents n j) (L x).val (L y).val (L z).val (L x').val (L y').val (L z').val
      = true) : Goal H := by
  have : Nonempty V := ⟨x⟩
  have e2 : ∀ u v, K₂.Adj u v → H.Adj u v := fun u v h => (ht.hH u v).2 (Or.inr (Or.inl h))
  have e3 : ∀ u v, K₃.Adj u v → H.Adj u v := fun u v h => (ht.hH u v).2 (Or.inr (Or.inr h))
  unfold leafOK at hl
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hl
  obtain ⟨hfree, hf, hq0, hq1⟩ := hl
  unfold freeOK at hfree
  simp only [Bool.and_eq_true, decide_eq_true_iff] at hfree
  obtain ⟨⟨f1, f2, f3, f4⟩, ⟨g1, g2, g3, g4⟩, ⟨d1, d2⟩, ⟨d3, d4, d5⟩, d6, d7⟩ := hfree
  have ne : ∀ {u v : V}, ne' (L u).val (L v).val = true → u ≠ v := fun h e =>
    ne'_iff h (by rw [e])
  have r2 : Ready (base n j K₂ K₃ L) K₂ 2 x y z := base_ready2 hxy hyz hxz f1 f2 f3 f4
  have r3 : Ready (psw 2 x y z (base n j K₂ K₃ L)) K₃ 3 x' y' z' :=
    psw_ready3 ht.d23 (fun τ u v h => (base_κ3 ht).2 h) hxy hyz hxy' hyz' hxz'
      (base_col0.2 g1) (base_col0.2 g2) (base_col0.2 g3) (base_col0.2 g4)
      ⟨ne d1, ne d2⟩ ⟨ne d3, ne d4, ne d5⟩ ⟨ne d6, ne d7⟩
  set F := psw 3 x' y' z' (psw 2 x y z (base n j K₂ K₃ L)) with hF
  -- the surviving verticals
  have col0 : ∀ v, vA j 0 (L v) → (m4 (L x) (L y) (L x') (L y')).testBit (L v) = false →
      F.col 0 v = 0 := by
    intro v h1 h2
    have h3 : ¬ _ := fun h => absurd (m4_bit.2 h) (by rw [h2]; decide)
    refine psw_col0 (psw_col0 (base_col0.2 h1) (fun e => absurd e (by decide)) fun _ => ?_)
      (fun e => absurd e (by decide)) fun _ => ?_
    · exact ⟨fun e => h3 (Or.inl (Or.inl (by rw [e]))), fun e => h3 (Or.inl (Or.inr (by rw [e])))⟩
    · exact ⟨fun e => h3 (Or.inr (Or.inl (by rw [e]))), fun e => h3 (Or.inr (Or.inr (by rw [e])))⟩
  have col1 : ∀ v, vA j 1 (L v) → (m4 (L y) (L z) (L y') (L z')).testBit (L v) = false →
      F.col 1 v = 0 := by
    intro v h1 h2
    have h3 : ¬ _ := fun h => absurd (m4_bit.2 h) (by rw [h2]; decide)
    refine psw_col0 (psw_col0 (base_col0.2 h1) (fun _ => ?_) fun e => absurd e (by decide))
      (fun _ => ?_) fun e => absurd e (by decide)
    · exact ⟨fun e => h3 (Or.inl (Or.inl (by rw [e]))), fun e => h3 (Or.inl (Or.inr (by rw [e])))⟩
    · exact ⟨fun e => h3 (Or.inr (Or.inl (by rw [e]))), fun e => h3 (Or.inr (Or.inr (by rw [e])))⟩
  have col2 : ∀ v, vA j 2 (L v) → F.col 2 v = 0 := fun v h1 =>
    psw_col0 (psw_col0 (base_col0.2 h1) (fun e => absurd e (by decide))
      fun e => absurd e (by decide)) (fun e => absurd e (by decide)) fun e => absurd e (by decide)
  have hor : ∀ τ c (hc : c < n), hA j τ c →
      H.Adj (L.symm ⟨c, hc⟩) (L.symm ⟨nxt n c, nxt_mem hc⟩) ∧
        F.κ τ (L.symm ⟨c, hc⟩) (L.symm ⟨nxt n c, nxt_mem hc⟩) = 0 := by
    intro τ c hc h
    have e := base_edge (j := j) hn ht hc τ
    exact ⟨e.1, psw_keep0 (psw_keep0 (e.2.1.2 h))⟩
  have n1 : (∀ τ : Fin 3, τ ≠ 2 → F.κ τ x y = 0) ∧ (∀ τ : Fin 3, τ ≠ 0 → F.κ τ y z = 0) :=
    ⟨fun τ h => psw_keep0 (psw_new.1 τ h), fun τ h => psw_keep0 (psw_new.2 τ h)⟩
  have n2 : (∀ τ : Fin 3, τ ≠ 2 → F.κ τ x' y' = 0) ∧ (∀ τ : Fin 3, τ ≠ 0 → F.κ τ y' z' = 0) :=
    psw_new
  refine finish hn hp ht c2 t2 c3 t3 r2 r3 ?_ ?_
  · -- connectedness
    have edge : ∀ p, Closed H F 0 p → ∀ e ∈ allE n (L x) (L y) (L z) (L x') (L y') (L z')
        (keep (Nat.lor (m4 (L x) (L y) (L x') (L y'))
          (m4 (n + L y) (n + L z) (n + L y') (n + L z'))) (ents n j)),
        (cd n L p e.1 ↔ cd n L p e.2) := by
      intro p hcl e he
      have hk : e ∈ keep (Nat.lor (m4 (L x) (L y) (L x') (L y'))
          (m4 (n + L y) (n + L z) (n + L y') (n + L z'))) (ents n j) →
          (cd n L p e.1 ↔ cd n L p e.2) := by
        intro h
        obtain ⟨f, hf, hcut, rfl⟩ := mem_keep h
        change ((m4 (L x) (L y) (L x') (L y')) |||
          (m4 (n + L y) (n + L z) (n + L y') (n + L z'))).testBit _ = false at hcut
        rw [Nat.testBit_lor, Bool.or_eq_false_iff] at hcut
        obtain ⟨c, hc, h⟩ := mem_ents hf
        have ev : (L (L.symm ⟨c, hc⟩)).val = c := by rw [Equiv.apply_symm_apply]
        have ew : (L (L.symm ⟨nxt n c, nxt_mem hc⟩)).val = nxt n c := by
          rw [Equiv.apply_symm_apply]
        rcases h with ⟨hv, rfl⟩ | ⟨hv, rfl⟩ | ⟨hv, rfl⟩ | ⟨τ, hv, rfl⟩
        · have := hcl.2 0 (L.symm ⟨c, hc⟩) (col0 _ (by rw [ev]; exact hv) (by rw [ev]; exact hcut.1))
          rw [cd_iff 0 (L.symm ⟨c, hc⟩) (by rw [ev]; simp),
            cd_iff 1 (L.symm ⟨c, hc⟩) (by rw [ev]; simp)]
          exact this
        · have := hcl.2 1 (L.symm ⟨c, hc⟩) (col1 _ (by rw [ev]; exact hv) (by
            rw [ev]
            have h2 := hcut.2
            rw [Bool.eq_false_iff] at h2 ⊢
            intro h3
            refine h2 (m4_bit.2 ?_)
            dsimp only
            rcases m4_bit.1 h3 with (h3 | h3) | (h3 | h3) <;> simp [h3]))
          rw [cd_iff 1 (L.symm ⟨c, hc⟩) (by rw [ev]; simp),
            cd_iff 2 (L.symm ⟨c, hc⟩) (by rw [ev]; simp)]
          exact this
        · have := hcl.2 2 (L.symm ⟨c, hc⟩) (col2 _ (by rw [ev]; exact hv))
          rw [cd_iff 2 (L.symm ⟨c, hc⟩) (by rw [ev]; simp),
            cd_iff 0 (L.symm ⟨c, hc⟩) (by rw [ev]; simp)]
          exact this
        · have := hor τ c hc hv
          rw [cd_iff τ (L.symm ⟨c, hc⟩) (by rw [ev]),
            cd_iff τ (L.symm ⟨nxt n c, nxt_mem hc⟩) (by rw [ew])]
          exact hcl.1 τ _ _ this.1 this.2
      have hch : e ∈ chords n (L x) (L y) (L z) (L x') (L y') (L z') →
          (cd n L p e.1 ↔ cd n L p e.2) := by
        have gen : ∀ a b c : V, H.Adj a b → H.Adj b c →
            ((∀ τ : Fin 3, τ ≠ 2 → F.κ τ a b = 0) ∧ (∀ τ : Fin 3, τ ≠ 0 → F.κ τ b c = 0)) →
            e ∈ chs n (L a) (L b) (L c) → (cd n L p e.1 ↔ cd n L p e.2) := by
          intro a b c hab hbc hh h
          unfold chs at h
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl | rfl
          · rw [cd_iff 0 a (by simp), cd_iff 0 b (by simp)]
            exact hcl.1 0 a b hab (hh.1 0 (by decide))
          · rw [cd_iff 1 a (by simp), cd_iff 1 b (by simp)]
            exact hcl.1 1 a b hab (hh.1 1 (by decide))
          · rw [cd_iff 1 b (by simp), cd_iff 1 c (by simp)]
            exact hcl.1 1 b c hbc (hh.2 1 (by decide))
          · rw [cd_iff 2 b (by simp), cd_iff 2 c (by simp)]
            exact hcl.1 2 b c hbc (hh.2 2 (by decide))
        intro h
        rcases List.mem_append.1 h with h | h
        · exact gen x y z (e2 _ _ hxy) (e2 _ _ hyz) n1 h
        · exact gen x' y' z' (e3 _ _ hxy') (e3 _ _ hyz') n2 h
      unfold allE at he
      rw [List.mem_append, List.mem_append, List.mem_append, List.mem_reverse] at he
      rcases he with h | h | h | h
      exacts [hk h, hch h, hk h, hch h]
    have all : ∀ p, Closed H F 0 p → p 0 (L.symm ⟨0, by omega⟩) → ∀ τ v, p τ v := by
      intro p hcl h0 τ v
      have := flood_sound (Q := cd n L p) (edge p hcl) 4 1 (by
        intro i hi
        rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at hi
        rw [cd_iff 0 (L.symm ⟨0, by omega⟩) (by rw [Equiv.apply_symm_apply]; simp [hi])]
        exact h0) hf (τ.val * n + (L v).val) (by
          change (2 ^ (3 * n) - 1).testBit _ = true
          rw [Nat.testBit_two_pow_sub_one, decide_eq_true_iff]
          have h1 := (L v).isLt
          fin_cases τ <;> simp only <;> omega)
      exact (cd_iff τ v rfl).1 this
    intro p hcl τ v τ' v' h
    by_cases h0 : p 0 (L.symm ⟨0, by omega⟩)
    · exact all p hcl h0 τ' v'
    · exact absurd h (all (fun τ v => ¬ p τ v)
        ⟨fun τ u v e hκ => not_congr (hcl.1 τ u v e hκ), fun γ v hv => not_congr (hcl.2 γ v hv)⟩
        h0 τ v)
  · -- the middle layer
    intro γ hγ q h1 h2 v
    let Q : ℕ → Prop := fun k => ∀ v, (L v).val = k → q v
    have Qi : ∀ v, Q (L v).val ↔ q v := fun v =>
      ⟨fun h => h v rfl, fun h v' e => by rwa [L.injective (Fin.ext e)]⟩
    have hedge : ∀ e ∈ midE n j (L x) (L y) (L z) (L x') (L y') (L z'), (Q e.1 ↔ Q e.2) := by
      intro e he
      have hh : ∀ c, c < n → c + 1 < n → (c = 0 ∨ c = j) → (Q c ↔ Q (c + 1)) := by
        intro c hc hc1 h
        have := hor 1 c hc (hA1.2 h)
        have t := h1 _ _ this.1 this.2
        rw [← Qi, ← Qi, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at t
        dsimp only at t
        rwa [nxt_lt hc1] at t
      unfold midE at he
      simp only [List.mem_cons] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | he
      · exact hh 0 (by omega) (by omega) (Or.inl rfl)
      · rw [Qi, Qi]; exact h1 _ _ (e2 _ _ hxy) (n1.1 1 (by decide))
      · rw [Qi, Qi]; exact h1 _ _ (e2 _ _ hyz) (n1.2 1 (by decide))
      · rw [Qi, Qi]; exact h1 _ _ (e3 _ _ hxy') (n2.1 1 (by decide))
      · rw [Qi, Qi]; exact h1 _ _ (e3 _ _ hyz') (n2.2 1 (by decide))
      · split_ifs at he with hj
        · rw [List.mem_singleton] at he
          subst he
          exact hh j hj (by unfold Par at hp; omega) (Or.inr rfl)
        · exact absurd he List.not_mem_nil
    have fin : ∀ i, i < n → (Nat.sub (Nat.pow 2 n) 1).testBit i = true := by
      intro i hi
      change (2 ^ n - 1).testBit _ = true
      rw [Nat.testBit_two_pow_sub_one, decide_eq_true_iff]
      exact hi
    fin_cases γ
    · refine (Qi v).1 (flood_sound hedge 6 _ ?_ hq0 _ (fin _ (L v).isLt))
      intro i hi u hu
      have := seed_bit hi
      subst hu
      exact h2 u (col0 u this.2.1 this.2.2)
    · refine (Qi v).1 (flood_sound hedge 6 _ ?_ hq1 _ (fin _ (L v).isLt))
      intro i hi u hu
      have := seed_bit hi
      subst hu
      exact h2 u (col1 u this.2.1 this.2.2)
    · exact (hγ rfl).elim

end sound
end HamDecomp.StongThree

namespace HamDecomp.StongThree

/-! ### the certificate interpreter -/

/-- `(c, v, p, q)`: the neighbours of `v` in the cycle `c` are `p` and `q` -/
abbrev Fact := Bool × ℕ × ℕ × ℕ

def nth {α : Type} : List α → ℕ → Option α
  | [], _ => none
  | a :: l, i => cond (Nat.beq i 0) (some a) (nth l (i - 1))

lemma nth_mem {α : Type} {l : List α} {a : α} : ∀ {i : ℕ}, nth l i = some a → a ∈ l := by
  induction l with
  | nil => intro i h; cases h
  | cons b l ih =>
    intro i h
    unfold nth at h
    cases hc : Nat.beq i 0 with
    | true => rw [hc] at h; cases h; exact List.mem_cons_self
    | false => rw [hc] at h; exact List.mem_cons_of_mem _ (ih h)

def is (a b c : ℕ) : Bool := Nat.beq a b || Nat.beq a c

lemma beq_iff {a b : ℕ} : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => by rw [h]; exact Nat.beq_refl b⟩

lemma is_iff {a b c : ℕ} : is a b c = true ↔ a = b ∨ a = c := by
  unfold is; rw [Bool.or_eq_true, beq_iff, beq_iff]

/-- no conflict between two facts -/
def cmp (c : Bool) (v p q : ℕ) (f : Fact) : Bool :=
  cond (c == f.1) (is v f.2.2.1 f.2.2.2 == is f.2.1 p q)
    (cond (Nat.beq v f.2.1) (!(is p f.2.2.1 f.2.2.2 || is q f.2.2.1 f.2.2.2))
      (!(is v f.2.2.1 f.2.2.2 && is f.2.1 p q)))

def adm (c : Bool) (v p q : ℕ) : List Fact → Bool
  | [] => true
  | f :: l => cmp c v p q f && adm c v p q l

def okv (n v p : ℕ) : Bool := ne' p v && (ne' p (nxt n v) && ne' (nxt n p) v)

def go (n : ℕ) (k : List Fact → ℕ → Option ℕ) (F : List Fact) (c : Bool) (v : ℕ) :
    List (ℕ × ℕ) → ℕ → Option ℕ
  | [], s => some s
  | d :: l, s =>
    cond ((okv n v d.1 && okv n v d.2) && adm c v d.1 d.2 F)
      (match k ((c, v, d.1, d.2) :: F) s with
        | some s' => go n k F c v l s'
        | none => none)
      (go n k F c v l s)

def bitsAt (w a k : ℕ) : ℕ := Nat.land (Nat.shiftRight w a) (Nat.sub (Nat.pow 2 k) 1)

def goodB (n : ℕ) (J : List (ℕ × List (ℕ × ℕ × ℕ))) (F : List Fact) (w : ℕ) : Bool :=
  match nth F (bitsAt w 2 4), nth F (bitsAt w 6 4), nth J (bitsAt w 10 4) with
  | some (false, b, p, q), some (true, y, p', q'), some (j, E) =>
    Nat.blt (bitsAt w 14 4) n &&
      cond (tb w 18)
        (cond (tb w 19)
          (leafOK n j E (sh n (bitsAt w 14 4) q) (sh n (bitsAt w 14 4) b) (sh n (bitsAt w 14 4) p)
            (sh n (bitsAt w 14 4) q') (sh n (bitsAt w 14 4) y) (sh n (bitsAt w 14 4) p'))
          (leafOK n j E (sh n (bitsAt w 14 4) q) (sh n (bitsAt w 14 4) b) (sh n (bitsAt w 14 4) p)
            (sh n (bitsAt w 14 4) p') (sh n (bitsAt w 14 4) y) (sh n (bitsAt w 14 4) q')))
        (cond (tb w 19)
          (leafOK n j E (sh n (bitsAt w 14 4) p) (sh n (bitsAt w 14 4) b) (sh n (bitsAt w 14 4) q)
            (sh n (bitsAt w 14 4) q') (sh n (bitsAt w 14 4) y) (sh n (bitsAt w 14 4) p'))
          (leafOK n j E (sh n (bitsAt w 14 4) p) (sh n (bitsAt w 14 4) b) (sh n (bitsAt w 14 4) q)
            (sh n (bitsAt w 14 4) p') (sh n (bitsAt w 14 4) y) (sh n (bitsAt w 14 4) q')))
  | _, _, _ => false

/-- the set `m` is closed in the cycle `c` -/
def shut (n : ℕ) (F : List Fact) (c : Bool) (m : ℕ) : Bool :=
  (List.range n).all fun v => !(tb m v) ||
    F.any fun f => (c == f.1 && Nat.beq f.2.1 v) && (tb m f.2.2.1 && tb m f.2.2.2)

def cycB (n : ℕ) (F : List Fact) (w : ℕ) : Bool :=
  match F with
  | [] => false
  | f :: l => (Nat.blt (bitsAt w 3 4) n && !(tb (Nat.shiftRight w 7) (bitsAt w 3 4))) &&
      ((Nat.blt f.2.1 n && tb (Nat.shiftRight w 7) f.2.1) &&
        shut n (f :: l) (tb w 2) (Nat.shiftRight w 7))

def run (n : ℕ) (J : List (ℕ × List (ℕ × ℕ × ℕ))) (D : List (ℕ × ℕ)) :
    ℕ → List Fact → ℕ → Option ℕ
  | 0, _, _ => none
  | k + 1, F, s =>
    cond (tb s 1)
      (cond (Nat.blt (bitsAt s 3 4) n)
        (go n (run n J D k) F (tb s 2) (bitsAt s 3 4) D (Nat.shiftRight s 20)) none)
      (cond (cond (tb s 0) (cycB n F (bitsAt s 0 20)) (goodB n J F (bitsAt s 0 20)))
        (some (Nat.shiftRight s 20)) none)

section sound
variable {V : Type} {n : ℕ} {H K₁ K₂ K₃ : SimpleGraph V} {L : V ≃ Fin n}

def Holds (K₂ K₃ : SimpleGraph V) (L : V ≃ Fin n) (f : Fact) : Prop :=
  ∃ x a b : V, f.2.1 = L x ∧ f.2.2.1 = L a ∧ f.2.2.2 = L b ∧ a ≠ b ∧
    ∀ y, (cond f.1 K₃ K₂).Adj x y ↔ y = a ∨ y = b

lemma lab {x y : V} : (L x).val = (L y).val ↔ x = y :=
  ⟨fun h => L.injective (Fin.ext h), fun h => by rw [h]⟩

lemma cmp_ok (d23 : ∀ u v, K₂.Adj u v → ¬ K₃.Adj u v) {c : Bool} {v p q : ℕ} {f : Fact}
    (h : Holds K₂ K₃ L (c, v, p, q)) (hf : Holds K₂ K₃ L f) : cmp c v p q f = true := by
  obtain ⟨c', v', p', q'⟩ := f
  obtain ⟨x, a, b, rfl, rfl, rfl, hab, e⟩ := h
  obtain ⟨x', a', b', h1, h2, h3, hab', e'⟩ := hf
  dsimp only at h1 h2 h3 e e'
  subst h1 h2 h3
  have dis : c ≠ c' → ∀ u v, (cond c K₃ K₂).Adj u v → ¬ (cond c' K₃ K₂).Adj u v := by
    intro hc u v
    cases c <;> cases c'
    · exact absurd rfl hc
    · exact d23 u v
    · exact fun h1 h2 => d23 u v h2 h1
    · exact absurd rfl hc
  unfold cmp
  dsimp only
  cases hc : (c == c') with
  | true =>
    rw [beq_iff_eq] at hc; subst hc
    rw [Bool.cond_true, beq_iff_eq, Bool.eq_iff_iff, is_iff, is_iff, lab, lab, lab, lab, ← e, ← e']
    exact SimpleGraph.adj_comm _ _ _
  | false =>
    have hc' := dis (by rintro rfl; rw [beq_self_eq_true] at hc; cases hc)
    rw [Bool.cond_false]
    cases hv : Nat.beq (L x).val (L x').val with
    | true =>
      rw [beq_iff, lab] at hv; subst hv
      rw [Bool.cond_true, Bool.not_eq_true', Bool.eq_false_iff]
      intro h
      rw [Bool.or_eq_true, is_iff, is_iff, lab, lab, lab, lab, ← e', ← e'] at h
      rcases h with h | h
      · exact hc' _ _ ((e a).2 (Or.inl rfl)) h
      · exact hc' _ _ ((e b).2 (Or.inr rfl)) h
    | false =>
      rw [Bool.cond_false, Bool.not_eq_true', Bool.eq_false_iff]
      intro h
      rw [Bool.and_eq_true, is_iff, is_iff, lab, lab, lab, lab, ← e', ← e] at h
      exact hc' _ _ h.2 h.1.symm

lemma adm_ok (d23 : ∀ u v, K₂.Adj u v → ¬ K₃.Adj u v) {c : Bool} {v p q : ℕ} {F : List Fact}
    (h : Holds K₂ K₃ L (c, v, p, q)) (hF : ∀ f ∈ F, Holds K₂ K₃ L f) :
    adm c v p q F = true := by
  induction F with
  | nil => rfl
  | cons f l ih =>
    unfold adm
    rw [Bool.and_eq_true]
    exact ⟨cmp_ok d23 h (hF f List.mem_cons_self),
      ih fun g hg => hF g (List.mem_cons_of_mem _ hg)⟩

lemma ne'_ok {a b : ℕ} (h : a ≠ b) : ne' a b = true := by
  unfold ne'
  rw [Bool.not_eq_true', Bool.eq_false_iff]
  exact fun e => h (beq_iff.1 e)

lemma okv_ok (ht : Tri n H K₁ K₂ K₃ L) (c : Bool) {x a : V} (h : (cond c K₃ K₂).Adj x a) :
    okv n (L x) (L a) = true := by
  have h1 : ¬ K₁.Adj x a := by
    intro h1
    cases c
    · exact ht.d12 _ _ h1 h
    · exact ht.d13 _ _ h1 h
  rw [ht.h1] at h1
  unfold okv
  rw [Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨ne'_ok fun e => h.ne (lab.1 e).symm, ne'_ok fun e => h1 (Or.inl e.symm),
    ne'_ok fun e => h1 (Or.inr e)⟩

lemma go_sound {G : Prop} {k : List Fact → ℕ → Option ℕ} {F : List Fact}
    (ih : ∀ F s s', (∀ f ∈ F, Holds K₂ K₃ L f) → k F s = some s' → G)
    (hF : ∀ f ∈ F, Holds K₂ K₃ L f) {c : Bool} {v p q : ℕ} (h : Holds K₂ K₃ L (c, v, p, q))
    (hok : ((okv n v p && okv n v q) && adm c v p q F) = true) (D : List (ℕ × ℕ)) :
    ∀ s s' : ℕ, (p, q) ∈ D → go n k F c v D s = some s' → G := by
  induction D with
  | nil => intro s s' hd; exact absurd hd List.not_mem_nil
  | cons d l ihl =>
    intro s s' hd hg
    unfold go at hg
    rcases List.mem_cons.1 hd with rfl | hd
    · rw [hok, Bool.cond_true] at hg
      cases hk : k ((c, v, p, q) :: F) s with
      | none => dsimp only at hg; rw [hk] at hg; cases hg
      | some t =>
        refine ih _ _ _ ?_ hk
        intro f hf
        rcases List.mem_cons.1 hf with rfl | hf
        · exact h
        · exact hF f hf
    · cases hb : ((okv n v d.1 && okv n v d.2) && adm c v d.1 d.2 F) with
      | false => rw [hb] at hg; exact ihl _ _ hd hg
      | true =>
        rw [hb, Bool.cond_true] at hg
        cases hk : k ((c, v, d.1, d.2) :: F) s with
        | none => rw [hk] at hg; cases hg
        | some t => rw [hk] at hg; exact ihl _ _ hd hg

lemma cyc_sound (c2 : K₂.Connected) (c3 : K₃.Connected) {F : List Fact} {w : ℕ}
    (hF : ∀ f ∈ F, Holds K₂ K₃ L f) (h : cycB n F w = true) : False := by
  unfold cycB at h
  cases F with
  | nil => cases h
  | cons f l =>
    dsimp only at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := h
    generalize hm : Nat.shiftRight w 7 = m at *
    have b1 : bitsAt w 3 4 < n := Nat.le_of_ble_eq_true h1
    have b3 : f.2.1 < n := Nat.le_of_ble_eq_true h3
    have hc : (cond (tb w 2) K₃ K₂).Connected := by
      cases tb w 2
      · exact c2
      · exact c3
    have := closedCover hc (fun x => tb m (L x) = true)
      ⟨L.symm ⟨_, b3⟩, by rw [Equiv.apply_symm_apply]; exact h4⟩ (by
        intro x hx y hxy
        unfold shut at h5
        have h6 := List.all_eq_true.1 h5 (L x).val (List.mem_range.2 (L x).isLt)
        rw [hx, Bool.not_true, Bool.false_or, List.any_eq_true] at h6
        obtain ⟨g, hg, h6⟩ := h6
        simp only [Bool.and_eq_true, beq_iff_eq] at h6
        obtain ⟨⟨h7, h8⟩, h9, h10⟩ := h6
        obtain ⟨x', a, b, e1, e2, e3, _, e⟩ := hF g hg
        have h8 := beq_iff.1 h8
        rw [e1, lab] at h8; subst h8
        rw [← h7] at e
        rcases (e y).1 hxy with rfl | rfl
        · rw [← e2]; exact h9
        · rw [← e3]; exact h10) (L.symm ⟨_, b1⟩)
    rw [Equiv.apply_symm_apply] at this
    dsimp only at this
    rw [this] at h2; cases h2

lemma good_sound [Fintype V] (hn : 4 ≤ n) (ht : Tri n H K₁ K₂ K₃ L)
    (c2 : K₂.Connected) (t2 : Two K₂) (c3 : K₃.Connected) (t3 : Two K₃)
    {J : List (ℕ × List (ℕ × ℕ × ℕ))} (hJ : ∀ e ∈ J, Par n e.1 ∧ e.2 = ents n e.1)
    {F : List Fact} {w : ℕ}
    (hF : ∀ f ∈ F, Holds K₂ K₃ L f) (h : goodB n J F w = true) : Goal H := by
  unfold goodB at h
  split at h
  · rename_i b p q y p' q' j E e1 e2 e3
    obtain ⟨x, a, c, rfl, rfl, rfl, hac, e⟩ := hF _ (nth_mem e1)
    obtain ⟨x', a', c', rfl, rfl, rfl, hac', e'⟩ := hF _ (nth_mem e2)
    obtain ⟨hj, hE⟩ := hJ _ (nth_mem e3)
    dsimp only at hj hE e e'
    subst hE
    rw [Bool.and_eq_true] at h
    obtain ⟨hr, h⟩ := h
    have hr : bitsAt w 14 4 < n := Nat.le_of_ble_eq_true hr
    have ha : K₂.Adj x a := (e a).2 (Or.inl rfl)
    have hc : K₂.Adj x c := (e c).2 (Or.inr rfl)
    have ha' : K₃.Adj x' a' := (e' a').2 (Or.inl rfl)
    have hc' : K₃.Adj x' c' := (e' c').2 (Or.inr rfl)
    have key := fun {x y z x' y' z' : V} => leaf_sound (x := x) (y := y) (z := z) (x' := x')
      (y' := y') (z' := z') hn hj (ht.rot hr) c2 t2 c3 t3
    cases h18 : tb w 18 <;> cases h19 : tb w 19 <;> rw [h18, h19] at h
    · exact key ha.symm hc hac ha'.symm hc' hac' h
    · exact key ha.symm hc hac hc'.symm ha' hac'.symm h
    · exact key hc.symm ha hac.symm ha'.symm hc' hac' h
    · exact key hc.symm ha hac.symm hc'.symm ha' hac'.symm h
  · cases h

theorem run_sound [Fintype V] (hn : 4 ≤ n) (ht : Tri n H K₁ K₂ K₃ L)
    (c2 : K₂.Connected) (t2 : Two K₂) (c3 : K₃.Connected) (t3 : Two K₃)
    {J : List (ℕ × List (ℕ × ℕ × ℕ))} (hJ : ∀ e ∈ J, Par n e.1 ∧ e.2 = ents n e.1)
    {D : List (ℕ × ℕ)} (hD : ∀ p q : Fin n, p.val < q.val → (p.val, q.val) ∈ D) (k : ℕ) :
    ∀ (F : List Fact) (s s' : ℕ), (∀ f ∈ F, Holds K₂ K₃ L f) → run n J D k F s = some s' →
      Goal H := by
  induction k with
  | zero => intro F s s' _ h; cases h
  | succ k ih =>
    intro F s s' hF h
    unfold run at h
    cases h1 : tb s 1 with
    | true =>
      rw [h1, Bool.cond_true] at h
      cases h2 : Nat.blt (bitsAt s 3 4) n with
      | false => rw [h2] at h; cases h
      | true =>
        rw [h2, Bool.cond_true] at h
        have hv : bitsAt s 3 4 < n := Nat.le_of_ble_eq_true h2
        generalize tb s 2 = c at h
        have ev : bitsAt s 3 4 = (L (L.symm ⟨bitsAt s 3 4, hv⟩)).val := by
          rw [Equiv.apply_symm_apply]
        generalize L.symm ⟨bitsAt s 3 4, hv⟩ = x at ev
        rw [ev] at h
        have tw : Two (cond c K₃ K₂) := by
          cases c
          · exact t2
          · exact t3
        obtain ⟨a, b, hab, e⟩ : ∃ a b, (L a).val < (L b).val ∧
            ∀ y, (cond c K₃ K₂).Adj x y ↔ y = a ∨ y = b := by
          obtain ⟨a, b, hab, e⟩ := tw x
          rcases lt_trichotomy (L a).val (L b).val with h3 | h3 | h3
          · exact ⟨a, b, h3, e⟩
          · exact absurd (lab.1 h3) hab
          · exact ⟨b, a, h3, fun y => (e y).trans or_comm⟩
        have hh : Holds K₂ K₃ L (c, (L x).val, (L a).val, (L b).val) :=
          ⟨x, a, b, rfl, rfl, rfl, fun e => by rw [e] at hab; exact lt_irrefl _ hab, e⟩
        refine go_sound ih hF hh ?_ D _ _ (hD (L a) (L b) hab) h
        rw [Bool.and_eq_true, Bool.and_eq_true]
        exact ⟨⟨okv_ok ht c ((e a).2 (Or.inl rfl)), okv_ok ht c ((e b).2 (Or.inr rfl))⟩,
          adm_ok ht.d23 hh hF⟩
    | false =>
      rw [h1, Bool.cond_false] at h
      cases h0 : tb s 0 with
      | true =>
        rw [h0, Bool.cond_true] at h
        cases h2 : cycB n F (bitsAt s 0 20) with
        | true => exact (cyc_sound c2 c3 hF h2).elim
        | false => rw [h2] at h; cases h
      | false =>
        rw [h0, Bool.cond_false] at h
        cases h2 : goodB n J F (bitsAt s 0 20) with
        | true => exact good_sound hn ht c2 t2 c3 t3 hJ hF h2
        | false => rw [h2] at h; cases h

/-- a certificate for one order -/
theorem by_cert [Fintype V] (hn : 4 ≤ n) (ht : Tri n H K₁ K₂ K₃ L)
    (c2 : K₂.Connected) (t2 : Two K₂) (c3 : K₃.Connected) (t3 : Two K₃)
    {J : List (ℕ × List (ℕ × ℕ × ℕ))} (hJ : ∀ e ∈ J, Par n e.1 ∧ e.2 = ents n e.1)
    {D : List (ℕ × ℕ)} (hD : ∀ p q : Fin n, p.val < q.val → (p.val, q.val) ∈ D) {k s : ℕ}
    (h : (run n J D k [] s).isSome = true) : Goal H := by
  obtain ⟨s', h⟩ := Option.isSome_iff_exists.1 h
  exact run_sound hn ht c2 t2 c3 t3 hJ hD k [] s s' (fun f hf => absurd hf List.not_mem_nil) h

end sound
end HamDecomp.StongThree

namespace HamDecomp.StongThree

def jj7 : List (ℕ × List (ℕ × ℕ × ℕ)) := [(7, [(0, 7, 0), (0, 1, 14), (14, 15, 14), (7, 8, 14), (8,
  15, 8), (1, 2, 14), (2, 9, 2), (9, 16, 9), (16, 17, 14), (10, 17, 10), (3, 10, 3), (3, 4, 14), (4,
  11, 4), (11, 18, 11), (18, 19, 14), (12, 19, 12), (5, 12, 5), (5, 6, 14), (6, 13, 6), (13, 20,
  13), (20, 14, 14)])]

def dd7 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4),
  (1, 5), (1, 6), (2, 3), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

def code7 : ℕ :=
  0x8c04010040d4040d00404800c0000ed00400000a00006080404400c4800cc400c00036d40400c0400c040540400000a000060804048040480408c0408c040500400000a000060800488004880044c0044c004900040000e4404088040c404084040d400c0c00c5400c0000e0c0400003200006c80405000c00036c4040040400404048040000320000600002

lemma jj7_ok : ∀ e ∈ jj7, Par 7 e.1 ∧ e.2 = ents 7 e.1 := by decide +kernel

lemma dd7_ok : ∀ p q : Fin 7, p.val < q.val → (p.val, q.val) ∈ dd7 := by decide +kernel

lemma run7 : (run 7 jj7 dd7 30 [] code7).isSome = true := by decide +kernel

end HamDecomp.StongThree

namespace HamDecomp.StongThree

def jj8 : List (ℕ × List (ℕ × ℕ × ℕ)) := [(1, [(0, 8, 0), (0, 1, 16), (16, 17, 16), (8, 9, 16), (17,
  1, 16), (9, 10, 16), (10, 18, 10), (18, 2, 16), (2, 3, 16), (3, 11, 3), (11, 19, 11), (19, 20,
  16), (12, 20, 12), (4, 12, 4), (4, 5, 16), (5, 13, 5), (13, 21, 13), (21, 22, 16), (14, 22, 14),
  (6, 14, 6), (6, 7, 16), (7, 15, 7), (15, 23, 15), (23, 16, 16)]), (3, [(0, 8, 0), (0, 1, 16), (16,
  17, 16), (8, 9, 16), (9, 17, 9), (1, 2, 16), (2, 10, 2), (10, 18, 10), (18, 19, 16), (3, 11, 3),
  (19, 3, 16), (11, 12, 16), (12, 20, 12), (20, 4, 16), (4, 5, 16), (5, 13, 5), (13, 21, 13), (21,
  22, 16), (14, 22, 14), (6, 14, 6), (6, 7, 16), (7, 15, 7), (15, 23, 15), (23, 16, 16)]), (5, [(0,
  8, 0), (0, 1, 16), (16, 17, 16), (8, 9, 16), (9, 17, 9), (1, 2, 16), (2, 10, 2), (10, 18, 10),
  (18, 19, 16), (11, 19, 11), (3, 11, 3), (3, 4, 16), (4, 12, 4), (12, 20, 12), (20, 21, 16), (5,
  13, 5), (21, 5, 16), (13, 14, 16), (14, 22, 14), (22, 6, 16), (6, 7, 16), (7, 15, 7), (15, 23,
  15), (23, 16, 16)])]

def dd8 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 2), (1, 3),
  (1, 4), (1, 5), (1, 6), (1, 7), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (3, 4), (3, 5), (3, 6),
  (3, 7), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)]

def code8 : ℕ :=
  0x4008000800008084440c4080000320001e84008800804c0800c080080c0480c00c0c00000a0003288480d00800003ac4408cc0080400814100000120001600026cc008c80080003ed004098440d84409004090040d080c0001e0001a4000808004c000844004dc008dc0080002e00032940400400c000269404004010840088401080004c4410cc0100401044004cc010c80100003e000321404000022000064400484004c4004800404c0400c040048040800c4400c0002e00022000120003208404908040400404004948044800c9480c9480c0000e08440944401484000022c80040003e8404090840508400c04050040100408404050040100400c0804c08010080000120003a588049c8089800854408000160002a0001a04808d840854008dc8c0dc0c09c0c0000120002a0001a584080001ecc040cc040cc04004014000360003200022d884054040d0040c800c5480c0c00c9000c1000c0003e8c008d8008d8008000160000e540088c4049800854008000160002ad00400000a000064400444404908040c0049000410004440049000410004d80089c004580080001e00022000124c0404c040c8040000320003e4404044040c4040400088c0080c00884004000360002a0844050840040400404084408908084c00884404000360001ac80400003ac40085480802a8d00036000160002248408484085400800026d004058804cc0081880818808000160002a4c4401404014840d4040d0040900048c008d8008d8008000160001a54040540400000a0000604040000080000850804c4008000360001a44040400088c0080c0080800c8800c0c00c0000e000364840cd000c0003ec4440cc0400404014014000160001200022cc040c80400003a448089c0c0080c0c04c0000320001a0002ac4808440081840800408000080040884404000360001a0002a0002e080804c0800c08000032080400804094040480404c440940400c04098840940400000a000064c4144c0144c414d04080000e0001e0003218440d8440940404004040840dc040000220001e00032984400001ac40409484002a8900032000128844088440940400002284840dc0405c44058040000220002e00012c484084040184408c808508144c014884140003e0002e000120002a000064c0400c0400c040400089c004c00080002e000220003200012080040800454004880048c404540040c0044c404540040000ed00048840c9480c5000c0003ecc0400c44018840000128c4041400414804d4004d00045000c584045000c0001e00022000324c040d8040d80400001294004540040000e04040cc010cc010cc01014004d881094010d0010d800494008d00100000e000125400c000260404084040cc010cc010cc010d0010d8004940040000e0001200022cc40c0002e88040c48408404084840c80400002acc008cc008cc00804100000320003600026d880894008d0008c8080948800c0c0500c0100c00003a4c080d8080d8080000120000a940804c4405808094080000120002ed00080000e0000600002

lemma jj8_ok : ∀ e ∈ jj8, Par 8 e.1 ∧ e.2 = ents 8 e.1 := by decide +kernel

lemma dd8_ok : ∀ p q : Fin 8, p.val < q.val → (p.val, q.val) ∈ dd8 := by decide +kernel

lemma run8 : (run 8 jj8 dd8 30 [] code8).isSome = true := by decide +kernel

end HamDecomp.StongThree

namespace HamDecomp.StongThree

def jj9 : List (ℕ × List (ℕ × ℕ × ℕ)) := [(9, [(0, 9, 0), (0, 1, 18), (18, 19, 18), (9, 10, 18),
  (10, 19, 10), (1, 2, 18), (2, 11, 2), (11, 20, 11), (20, 21, 18), (12, 21, 12), (3, 12, 3), (3, 4,
  18), (4, 13, 4), (13, 22, 13), (22, 23, 18), (14, 23, 14), (5, 14, 5), (5, 6, 18), (6, 15, 6),
  (15, 24, 15), (24, 25, 18), (16, 25, 16), (7, 16, 7), (7, 8, 18), (8, 17, 8), (17, 26, 17), (26,
  18, 18)])]

def dd9 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 2),
  (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8),
  (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8),
  (6, 7), (6, 8), (7, 8)]

def code9 : ℕ :=
  0x400404004040040400484004040040c004c40040c004c40040400404004040040400488004000464800444004c400404004040041400448004c4004d0004c400444004080044400408004cc00400046cc0400004000040c4040400400004008040c004008040c00400003a84004c40044c004040040400484004c400408004c400488004080040400408004880040004684004540049400484004040040400414004c400414004c400404004040040400404004880040004648004cc0040800408004080045c004880044800410040cc040e00408c040500408c04098040540400400c0400cc400c4400c0400ca0004940045800440004940040001e9c04000012480044c0044c0049c00494004d80040000e080041800408004cc004c8004cc00448004480404804008040cc0404400c0400c4400c8800c480c08c0c0c80c0080c0080c0cc0c0c8040c8040d0040c8040000420003e0002a48004cc040d4040cc040cc040cc040cc04060040940405c0404400c0400c4400cc400c0400c0400c540049c0041c004580040001e000124c004180044c0045800490040180409004058040140401c040d4040d4040dc040d4040000120000e04004440040400444004440044400448004c400448004c4004440041000444004d00040c00400046c8004c8004c8004c8004c8004900409804090040d80400c00c0c00c0c00c8c00c180048c00c1000c1000c5000c9400c9000490004900049800490004000160001ac80048c0045c004480045c004500040c0400c0400c0401c0404c0404c040900409004090040540400001250004940040000e10004d40040c00418004c8004dc0048c004480048c0044800490004540049000410040d40401004018040dc040d80401004010040100405804000012580040000ec8004c8004c8004c8004d0004c8004c8004c80041c004c8004500049c004500049400490040180409004058040140401c040d4040d4040dc040d4040000120000e100048800488004080048800488004880048800488004880044c0044c0044c0044c004900040000e080040c0040c00408004080045c004140048c0045c0048c004d0004500045c00450004940040000e080048800408004080040800408004880041800488004880044c0044c0044c0044c004900040000e080040c0040c00408004d00040c004d400414004d8004d40040c0040c0040c0040c004980040000e4c004d00044c0044c004140044c00410004940041000418004d0004d0004d0004d8004d00040000e00002

lemma jj9_ok : ∀ e ∈ jj9, Par 9 e.1 ∧ e.2 = ents 9 e.1 := by decide +kernel

lemma dd9_ok : ∀ p q : Fin 9, p.val < q.val → (p.val, q.val) ∈ dd9 := by decide +kernel

lemma run9 : (run 9 jj9 dd9 30 [] code9).isSome = true := by decide +kernel

end HamDecomp.StongThree

namespace HamDecomp.StongThree

def jj10 : List (ℕ × List (ℕ × ℕ × ℕ)) := [(1, [(0, 10, 0), (0, 1, 20), (20, 21, 20), (10, 11, 20),
  (21, 1, 20), (11, 12, 20), (12, 22, 12), (22, 2, 20), (2, 3, 20), (3, 13, 3), (13, 23, 13), (23,
  24, 20), (14, 24, 14), (4, 14, 4), (4, 5, 20), (5, 15, 5), (15, 25, 15), (25, 26, 20), (16, 26,
  16), (6, 16, 6), (6, 7, 20), (7, 17, 7), (17, 27, 17), (27, 28, 20), (18, 28, 18), (8, 18, 8), (8,
  9, 20), (9, 19, 9), (19, 29, 19), (29, 20, 20)]), (3, [(0, 10, 0), (0, 1, 20), (20, 21, 20), (10,
  11, 20), (11, 21, 11), (1, 2, 20), (2, 12, 2), (12, 22, 12), (22, 23, 20), (3, 13, 3), (23, 3,
  20), (13, 14, 20), (14, 24, 14), (24, 4, 20), (4, 5, 20), (5, 15, 5), (15, 25, 15), (25, 26, 20),
  (16, 26, 16), (6, 16, 6), (6, 7, 20), (7, 17, 7), (17, 27, 17), (27, 28, 20), (18, 28, 18), (8,
  18, 8), (8, 9, 20), (9, 19, 9), (19, 29, 19), (29, 20, 20)]), (5, [(0, 10, 0), (0, 1, 20), (20,
  21, 20), (10, 11, 20), (11, 21, 11), (1, 2, 20), (2, 12, 2), (12, 22, 12), (22, 23, 20), (13, 23,
  13), (3, 13, 3), (3, 4, 20), (4, 14, 4), (14, 24, 14), (24, 25, 20), (5, 15, 5), (25, 5, 20), (15,
  16, 20), (16, 26, 16), (26, 6, 20), (6, 7, 20), (7, 17, 7), (17, 27, 17), (27, 28, 20), (18, 28,
  18), (8, 18, 8), (8, 9, 20), (9, 19, 9), (19, 29, 19), (29, 20, 20)]), (7, [(0, 10, 0), (0, 1,
  20), (20, 21, 20), (10, 11, 20), (11, 21, 11), (1, 2, 20), (2, 12, 2), (12, 22, 12), (22, 23, 20),
  (13, 23, 13), (3, 13, 3), (3, 4, 20), (4, 14, 4), (14, 24, 14), (24, 25, 20), (15, 25, 15), (5,
  15, 5), (5, 6, 20), (6, 16, 6), (16, 26, 16), (26, 27, 20), (7, 17, 7), (27, 7, 20), (17, 18, 20),
  (18, 28, 18), (28, 8, 20), (8, 9, 20), (9, 19, 9), (19, 29, 19), (29, 20, 20)])]

def dd10 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9),
  (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 3), (2, 4), (2, 5), (2, 6),
  (2, 7), (2, 8), (2, 9), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (4, 5), (4, 6), (4, 7),
  (4, 8), (4, 9), (5, 6), (5, 7), (5, 8), (5, 9), (6, 7), (6, 8), (6, 9), (7, 8), (7, 9), (8, 9)]

def code10 : ℕ :=
  0x400404004040040400484004040040c00484004c4004840040c0048c004d4004d00048c004040040800410c04d000454004c80040004e4800444004c4004040040400488004840040c004c8404c40040c004080041c804d0004cc004040040400488004c8404cc004880040004e08004c8004c800460804a08040c040cc040cc8405000cd000cc440c4440c4440c508048440cc4c0c8440cdc00c9800450004500041c0045c4040001e4c040062890003a000329c0404c0404c040cc04094440e0040a0040dc0409c04000012080040800448004dc0048800488004a0804dc004c800460c045000454404dc0045c004dc0040000e840044c4049c80484004040040400484004c400418004840044c0049800418004c4404cc004c800404004040044c404cc004c80040004e48004080040800408004080044c8048800448004cc040cc040e00408c04060040600404c44060040052890003a0002a9c0409c040e0040600402004020040000124800498c0494404944048c404dc8045c00450404a0c045c004dc004dcc040000ecc004840040400c2040c8400c2080cc440ccc00c0400c6040ccc00cc800c0400484004cc004c8004840040003e40040c00404404000040000400400c2040c8400c2080cc440ccc00c0400c6040ccc00cc800c0c004c4404c44040c004080040003e08040c00404004084040040408c440c044048040000420400448804c48048880450404d800484004080045c804cc404c4404cc00404004504040400458004cc004c80040004e040044400404004440044400444004840048400484004c400414004cc404cc40414004100040400404004040040400454004c80040004e480041000410004c8004c80049440448004c8004480044800488404940045844010040d444050040544408440c1000c1000c5c00c8440c9440c5c00c8440c6040c5c00cd0004d000490804d04045c0040001e50840e0040600402004058440540408440c1000c1000c5c00c8440c944045c00c8440c6040c5c00c5c004548049000410004dc0040001e600409c0400001254c0448804d4c04d4404944045c00494004140040000ec8004cc404c80041c004c8004dc00448004480049c0045c0049c804884049c0040400804008840088400812905000360002644008904088400858008c4008480089cc084c408d8008c48080004e580044c40458004dc0049c0041c0041c0040000e48004c800448004480044800448004c800408804c8004d80044880448404888045c80494040d8440d4040a0840cc840dc0401804018040200401c04094040d400c6040cd400c4480c84c0c9c00cd800c0480c2040cd800c10004540041400414804d40040001e5c0405c040d400c6040cd400c4480c84c0c9c00cd800c0480c2040cd800c5400454004540041c004580040001e0001254004d4004dc0049800458004d40040000e4400444004440044400454c0444004844044440444404448040c0048c0041800414004d0004440049800444004d0004d0004100040004e50004100040c0045c0040c004a0804d04041400460c0448804500041000450004504049400494004500040c040100400c040500400c04060040508404c040a00409c040900406004090040dc04020040000125c004504045c0040000ec4004c40045c80404404504044400490c048004040040000404400c4440c84c0c2080cc440c1000c4400c9000c1000ca080c440049000410004e4404c40040003e400409440c0c00cd040c8c00c9040cd84048c80cdc00c5c00c1c00c9000c9000c508049c00c5800c0000e4c040c004040040008404c0400c040840401004054840000425800444804d0c048c004d80049000410004d040448804440049000410004580040004ec8404c4004d80044400448404440048440490c0400040000404004040040094890002a0001a400404c4404004094040c00408404058c4088440d4040c08400004258804904048c40458004540041800444004d8004980044400418004580040004ed000444004c4004c4004d8804c40045880484804940044004000040d4040800404004008c89000220001a448404004054040d004090c4040840c400c44c0c5480484c0ca0c0cc440c2040c4840cd000c5000cc8c0484004d000488004080040003ed0040d0040000425000450004180048480414004d0004488049400448404d0004500040004e10004080044c004cc0048800408004080045400454404080048800450004d440488004d4004900044c0040c004544044c804900040000e0c00408004080040800408004944040800408004608048c0045c004880048c804dc0048c804d00040c0044c8045c00494004d00040000e14c044c00408004080040c00408004080048c004080045c004880048c804880045c00458004d80044c0049c0044c004d80041c0040000ed4004cc404d400490404cc8049c00408004080040800408004d40048800454004880048c404540045400454004d80044c404540040000e98004d0004d0004d0004d0004d00049800408404dcc0498004d400414004140041c004d4004d000414004d00049800494004980040000ecc0044c004cc004cc004cc004cc004cc004cc004cc004cc00414004940049c0049c00494004d0004d0004d0004d8004d8004d00040000e00002

lemma jj10_ok : ∀ e ∈ jj10, Par 10 e.1 ∧ e.2 = ents 10 e.1 := by decide +kernel

lemma dd10_ok : ∀ p q : Fin 10, p.val < q.val → (p.val, q.val) ∈ dd10 := by decide +kernel

lemma run10 : (run 10 jj10 dd10 30 [] code10).isSome = true := by decide +kernel

end HamDecomp.StongThree

namespace HamDecomp.StongThree

def jj11 : List (ℕ × List (ℕ × ℕ × ℕ)) := [(11, [(0, 11, 0), (0, 1, 22), (22, 23, 22), (11, 12, 22),
  (12, 23, 12), (1, 2, 22), (2, 13, 2), (13, 24, 13), (24, 25, 22), (14, 25, 14), (3, 14, 3), (3, 4,
  22), (4, 15, 4), (15, 26, 15), (26, 27, 22), (16, 27, 16), (5, 16, 5), (5, 6, 22), (6, 17, 6),
  (17, 28, 17), (28, 29, 22), (18, 29, 18), (7, 18, 7), (7, 8, 22), (8, 19, 8), (19, 30, 19), (30,
  31, 22), (20, 31, 20), (9, 20, 9), (9, 10, 22), (10, 21, 10), (21, 32, 21), (32, 22, 22)])]

def dd11 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9),
  (0, 10), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (2, 3), (2, 4),
  (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9),
  (3, 10), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (5, 6), (5, 7), (5, 8), (5, 9), (5, 10),
  (6, 7), (6, 8), (6, 9), (6, 10), (7, 8), (7, 9), (7, 10), (8, 9), (8, 10), (9, 10)]

def code11 : ℕ :=
  0x400404004040040400484004040040400404004140040400404004840040400484004040040c004c400414004c40040c004c400404004040040400404004040040400488004000564800444004c400404004040040800444004c4004d8004c400404004040044c00410004d400448004c4004d8004c400408004c4004440040800444004080044400408004cc00400056d40400004000040cc040400400004000040000401004000040c40404004000040400400004008040c004010040c004008040c00400004a84004c400454004040040400484004c40040400404004900040400404004100040400484004c4004cc004c400408004c40048800408004040041000404004080048800400056840045c0049c0048400404004040040400404004040040400484004040040400484004040048c004c40040c004c40040c004c4004040040400404004040040400404004880040005648004d40040800408004080046400488004480040c0400c0400c0404c0404c0408c0408c0405c0400a28900042000328c0400c0404c0408c0400c0400c0401c04090040940401004010040d4040000124800448004480044800448004e00049c00448004500048c004e4004480049c00418004a4004500040c004500049c0040000e080040c00408004d4004c8004d4004480044804048040080400804008040cc0404400c0400c4400cc800c4400c8800c480c0080c0080c0080c0080c0480c0100c0c80c00c0c0480c0080c0080c0080c00c0c04c0c0c8040c8040c8040c8040d0040c8040000520004e0003a480040c040dc0400c040cc040cc040cc040680409c04064040062890003a000320c0404c0409c040a40404400c0400c4400cc400cd80040400c00004d000400004d00044400c2000c4400c4400c0400c50004d0004500045800450004000040001ed404094040d404094040dc0409c0400001248004200044800448004080404804020040080409004048040080042000c080044800c0400c6000c1c100e00100401844018c401804018d0004440181001044018c0004440105001044010440085c0040001e881004808088100dc080000525c04060040600401c100d01001c100c000444018c401844018c401844018680089c0044c018c4018500089c00444010440109c0080004ed80800001a5c040000320002e0003a0800408004080048800408004480044c004200044c0044c0040c00450004a40040000e040044400404004480044400448004440040800444004c4004040040400404004d80041400448004c400448004c4004d0004c4004440040800444004d80044400408004cc0040005644004840049c0044004098040580404004000040cc040000400004000040000404004000040c4040400400004048040c004008040c004008040c00400004a440044400c8400c8400c0400c4400c0400c0400cc800c0400c4400c0c00c8400cc400c0800c8400c0400c4400cc800c0400c0800c8800c84004840048400484004840048c004840040004e800400004080040c4040800404404000042840045000444004c40044c004040041c0040400404004840048400484004c400408004c4004880048c0041c004080040400408004880040005618004dc004080040800408004080048800448004880044800498004480049800418040dc0408c0400c0400c0400c0400c0400c0400c04060040a40404c0404c040052890003a0002a8c04090040900409004060040580402004000012480048800408004880044800408004080044c004180044c004500040c0040c004d00040000e08004c80040800408004d800408004c8004c800424004c800458004a4004580049c00484008040082808040040c0040880805c08008080d0080c004028080c8080880805c080080800c0404c08040040c0040c8040c004004040c00400004a440088400823105000360002e440088400884008c400888008840084c0080400804008840088400884008c400808008c40080005608004080048800458004480044804048040480400804008040cc0401c004e40041c004200041c004cc0c08c0c0cc0c0cc0c0cc0c0cc0c0680c0940c0640c0940c0000120002e0003250004d000450004d000450004d8004580040000e84004040048400484004840048400454004a00045400494004840040400484004040040400414004c400414004c400414004c4004040040400404004040040400404004880040005648004cc004080040800408004640040800408004640044800408004080046400448004480048800448004d4040cc040140408c040500408c040d40401c04054040d40408c040500408c040500408c040a0040540400400c0400cc400c4400c0400ca80044400c4400c6400c9400c4400c0400ca80048400c0400c9c004600044000410004140041c0040001e94040580405404000012480049c0049c0044c0044c0049400494004140041c004e00040000e080049000408004cc004c8004cc00408004200040800490004480040800454004880040800448004940048800410008040088400884008840088400884008249050003e0002654008940080400860008900080400804008cc0089400814008c400814008c40080005648004880044c004200044c00494004100044c004140040000e48004140041400448004d800448004cc00408004080040800408004080040800408004a00048800448004880044800410040a40401404010040d804010040cc0401c040cc040e00408c040500408c040500408c0405c0405404098040540400400c1400c140040400cd80040400c0400cc400c0400cc400c4400c0400c4400c0400ca00049400414004940045800440004940040001e9c04000012600044c0044c0044c0044c0046000494004d80040000e84004d40048400418004200048400c0400c9c00c4400ccc00c0400c4804040080080181c01808018c8018cc0186400408008480184800808004980182401018018e4004d00040000e00100c0100c01000004248040440404804088080881002408088100c800458018c800484010d8018c4018580180401808018800108401058008440104401088010000460c1000000a0002a00036840401c0408404084040000409c0400002284004840048400440040000402400ca8004000044400c5800c0400ccc00c00004d800cc400c880045800c0400c080048800ca800404004c40044000400004c4004000468004040040118890002a00022400404004040040c00404404040040880400004000040400404004040040c004004040c00400004a0400484004040045800404004cc00484004cc0044c00c2000c4c00cd400ccc00c5400c600408c040080c058040080c0cc0c08c040080c09c040080c050040080c0080c0080c01c0c0940400c0c00c0c0500c00c0c0980c00000a0001600040c404000040c404000040c404000022d8004c4004440044800444004580040400408004880040005604004440040400404004580040400444004040044400404004440044400444004440044400448004c400448004c400448004c40044400490004440041000444004d00040c00400056c8004c8004c8004c8004c8004100405004050040d004010040980400c00c0c00c0c00c8c00c200048c00c8c00c8c00c8c00c0c00c9000c200048c00c18004d000c1000c1000c5000c5000c1400cd800c90004900049000490004900049800490004000160001ac8004480048c00448004c8004c8004580044800448004c80048c0046400448004c80044800454004500040c0400c0400c040240404c040900404c0400c0404c0404c040240404c0404c0404c0404c04090040900409004090040900405404000012500049c00450004940040000e18004dc004d000410004c8004100048c004480048c0044800418004d00041800490004d00048c004480048c004480048c00448004500045c0045000418040dc040100401004010040100400c0400c0400c04060040500401804050040a00405004058040d404094040600409404058040000125000494004900040000ec8004c8004c8004c800448004c8004c8004c8004c8004c8004c8004c8004c8004c80049004064040900409804090040d80400c00c0c00cd000c0c00c200040c00c0c00c0c00c0c00c2000c8c00c200048c00c180048c00c1000c1000c9400c1000c5000c9400c90004900049000490004900049800490004000160001ac800448004c80048c0045c004480045c004500045c004500040c0400c0400c0400c0404c0400c0400c0400c0400c0400c0404c0404c0401c0404c0404c0409004090040900409004090040540400001250004940040000e100040c0040c004100046000410004d40040c004d40040c00418004c800418004c8004dc0048c004480048c004480048c004480049000454004900045400490004100405004010040100401004010040d404010040d40401004018040d804018040dc040d804010040100401004010040100405804000012580040000ec8004c8004c8004c800448004c8004c8004c8004c8004c8004c8004d0004c8004d0004c8004c8004c800424004c80041c004c800450004a4004500049c004500049400490040940409004090040d40409004018040900401804090040580401404058040140401c040d4040d4040d4040d4040dc040d4040000120000e1000488004880040800488004880048800488004880048800408004880048800408004880048800488004880048800488004880044c0044c0044c0044c0044c0044c004900040000e080040c0040c0040800408004640040c00450004640048c0040800408004640048c0048c004540048c004640048c004500048c004d0004500046400450004d000450004940040000e0800488004080041000408004100048800420004880048800408004880040800488004880048800420004880048800488004880044c0044c0044c0044c0044c0044c004900040000e080040c0041400408004d80040c0040c0040c0040c0040c00408004080040800408004a0004140048c004140048c0045c0048c004d000494004d000450004a000450004940040000e0800488004080040800408004080048800408004880040800408004080040800408004080048800488004880041800488004880044c0044c0044c0044c0044c0044c004900040000e080040c0040c004080048c0040c0040c0040c0040c0040c00408004d00040c004d00040c004d400414004d400414004d8004d40040c0040c0040c0040c0040c0040c004980040000e4c004d00044c0044c004500044c004d00044c004d00044c0044c004140044c004140044c004100049400410004940041000418004d0004d0004d0004d0004d0004d8004d00040000e00002

lemma jj11_ok : ∀ e ∈ jj11, Par 11 e.1 ∧ e.2 = ents 11 e.1 := by decide +kernel

lemma dd11_ok : ∀ p q : Fin 11, p.val < q.val → (p.val, q.val) ∈ dd11 := by decide +kernel

lemma run11 : (run 11 jj11 dd11 30 [] code11).isSome = true := by decide +kernel

end HamDecomp.StongThree

namespace HamDecomp.StongThree

def jj12 : List (ℕ × List (ℕ × ℕ × ℕ)) := [(1, [(0, 12, 0), (0, 1, 24), (24, 25, 24), (12, 13, 24),
  (25, 1, 24), (13, 14, 24), (14, 26, 14), (26, 2, 24), (2, 3, 24), (3, 15, 3), (15, 27, 15), (27,
  28, 24), (16, 28, 16), (4, 16, 4), (4, 5, 24), (5, 17, 5), (17, 29, 17), (29, 30, 24), (18, 30,
  18), (6, 18, 6), (6, 7, 24), (7, 19, 7), (19, 31, 19), (31, 32, 24), (20, 32, 20), (8, 20, 8), (8,
  9, 24), (9, 21, 9), (21, 33, 21), (33, 34, 24), (22, 34, 22), (10, 22, 10), (10, 11, 24), (11, 23,
  11), (23, 35, 23), (35, 24, 24)]), (3, [(0, 12, 0), (0, 1, 24), (24, 25, 24), (12, 13, 24), (13,
  25, 13), (1, 2, 24), (2, 14, 2), (14, 26, 14), (26, 27, 24), (3, 15, 3), (27, 3, 24), (15, 16,
  24), (16, 28, 16), (28, 4, 24), (4, 5, 24), (5, 17, 5), (17, 29, 17), (29, 30, 24), (18, 30, 18),
  (6, 18, 6), (6, 7, 24), (7, 19, 7), (19, 31, 19), (31, 32, 24), (20, 32, 20), (8, 20, 8), (8, 9,
  24), (9, 21, 9), (21, 33, 21), (33, 34, 24), (22, 34, 22), (10, 22, 10), (10, 11, 24), (11, 23,
  11), (23, 35, 23), (35, 24, 24)]), (5, [(0, 12, 0), (0, 1, 24), (24, 25, 24), (12, 13, 24), (13,
  25, 13), (1, 2, 24), (2, 14, 2), (14, 26, 14), (26, 27, 24), (15, 27, 15), (3, 15, 3), (3, 4, 24),
  (4, 16, 4), (16, 28, 16), (28, 29, 24), (5, 17, 5), (29, 5, 24), (17, 18, 24), (18, 30, 18), (30,
  6, 24), (6, 7, 24), (7, 19, 7), (19, 31, 19), (31, 32, 24), (20, 32, 20), (8, 20, 8), (8, 9, 24),
  (9, 21, 9), (21, 33, 21), (33, 34, 24), (22, 34, 22), (10, 22, 10), (10, 11, 24), (11, 23, 11),
  (23, 35, 23), (35, 24, 24)]), (7, [(0, 12, 0), (0, 1, 24), (24, 25, 24), (12, 13, 24), (13, 25,
  13), (1, 2, 24), (2, 14, 2), (14, 26, 14), (26, 27, 24), (15, 27, 15), (3, 15, 3), (3, 4, 24), (4,
  16, 4), (16, 28, 16), (28, 29, 24), (17, 29, 17), (5, 17, 5), (5, 6, 24), (6, 18, 6), (18, 30,
  18), (30, 31, 24), (7, 19, 7), (31, 7, 24), (19, 20, 24), (20, 32, 20), (32, 8, 24), (8, 9, 24),
  (9, 21, 9), (21, 33, 21), (33, 34, 24), (22, 34, 22), (10, 22, 10), (10, 11, 24), (11, 23, 11),
  (23, 35, 23), (35, 24, 24)]), (9, [(0, 12, 0), (0, 1, 24), (24, 25, 24), (12, 13, 24), (13, 25,
  13), (1, 2, 24), (2, 14, 2), (14, 26, 14), (26, 27, 24), (15, 27, 15), (3, 15, 3), (3, 4, 24), (4,
  16, 4), (16, 28, 16), (28, 29, 24), (17, 29, 17), (5, 17, 5), (5, 6, 24), (6, 18, 6), (18, 30,
  18), (30, 31, 24), (19, 31, 19), (7, 19, 7), (7, 8, 24), (8, 20, 8), (20, 32, 20), (32, 33, 24),
  (9, 21, 9), (33, 9, 24), (21, 22, 24), (22, 34, 22), (34, 10, 24), (10, 11, 24), (11, 23, 11),
  (23, 35, 23), (35, 24, 24)])]

def dd12 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9),
  (0, 10), (0, 11), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1,
  11), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 4), (3, 5), (3,
  6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (4,
  11), (5, 6), (5, 7), (5, 8), (5, 9), (5, 10), (5, 11), (6, 7), (6, 8), (6, 9), (6, 10), (6, 11),
  (7, 8), (7, 9), (7, 10), (7, 11), (8, 9), (8, 10), (8, 11), (9, 10), (9, 11), (10, 11)]

def code12 : ℕ :=
  0x400404004040040400484004040040400404004040040400404004840040400484004040040c004840041900484004c4004840040c0048c0040c0048c00418004d00048c004040040800418c040800411004d000414004c80040005e4800444004c400404004040040800444004c400444004c4004040040400488004d800488004840040c00490004d0404c4004c40040c00408004cc004cc004d800458004cc00404004040048800408004880049000490004880040005e08004c8004c800468804a8804080802cc80080800808048080c80802c88048080c80804808010080c84806cc80c8480140802c4800c08015040d408098080cc0800804048040080404804014040cc040480400005284008c400890008040080400884008c400804008040088800804008040088400804008900080c008c400884008c4008840084800808008cc00815008c4808c44088c0080005e080040800448004e4004480044800448004e400448004080040800448004e4004c800448004880048800450004e4004c8004e4004c8004100041000450004e400464004e400464004e40040000e8400454404a480484004040040400404004040040400404004840040400404004840040400484004c40040c00484004c4004840048c0040c0040c0048c00424804d00048c004c800404004040040800411004d400454004c80040005e48004080040800408004080045480488004480040c0400c0400c0404c0404c0408c0408c04068040142890004a0003a8c0400c0404c0408c0400c0400c040a40404c04050440cc040cc0404c040a4040e8040680402804028040a8040d40400001248004480044800448004480040c80464004480048c0048c004e40044800458404cc4049c40458404e4804c8c045840454004584049480450004d000454804d8404584040000ed4004840040400c0400c0400c0400c8400cc400c0c00c8400cc400c8400c0c00cc440ca8c0cc440c1000c0400c0800c11004d000c5400cc800c0400484004040048400410004c8004840040004e40040c00404c040000400004040040c0040000400004044040000400004040040000404c04008040c004040040c0040400408404004040c804011040c0840c044048040000520400450804c4c04908045840404004040040400464804c4c04840040400488c04584040c00484004c40048400408004648040c0048c00460004d00048c0040400458404040040800404004d000454004c80040005e040044400404004480044400448004440040800444004c400404004040040400404004880048400484004840040c0045c004c40040c004080040c0040800418004d0004cc0040400404004040040400488004c84045c004880040005e08004c8004c800408004080049c4040c004480045000448004688049c0040c040cc040ccc408c0400c040900400c040d00404c0400c040504404c040122890004a000328c0404c0400c4404c0404c040a40404c040cc04058840e80405804018040a8040e4040e8c400001248004480040800408004480048c004c80041c00488004880048c4048c404c8004e4004c800468c040c4049c404640049c0041c00464004e40040000e080048800408004080040800408004880044800488004480044c80448004a40048c0408c0408c0400c0400c0400c0400c0400c0400c040508404c0404c0404c0400a28900042000328c040cc8404cc4068040a4040a40400cc40d4440a0040680406cc40a0040e0040d484000012480048800408004880044800408004080048800460004880048c404c8004c8004880045440460004e4004a4004240042400464004d00040000e08004c800408004080044800408004c8004c8004c8004c80044c8045040490804648040c040d00400c0400c040900400c040cc0400c040cc040cc8409c0404c040640404c040062890003a000329c0404c0409c0404c040a4040cc04020040dc04064040e0040a0040dc0409c040000120800408004880040800448004dc0048800488004880048800460004dc004c80045c00450004e40045000460004dc0045c004dc0040000e8400404004840048400484004840048c404488044c40448804840040400484004040040400484004c400484004c4004d8004840044c004580044c0041c004d800458004cc004c800404004c800404004d800418004cc004c80040005e4800408004080040800408004688040800408004688044800408004080045800448004480048800448004cc040cc040140408c0401404068040cc04054040a8040908408c0406804098040e4040280405804068040112890004a0002aa4040a4040a404014040140405404014040140405804028040000124800448c0448004a1004940049400458004944048c404e48049400414004940046400464004d8004d8004580040000e080044c0040800408004c8004080040800448004080044c0044800408004cc00488004080044800498004880048c0408c0408c0400c4401404014040cc040cc040cc04058440cc0408c040cc0408c0408c040580404cc405804009289000420002aa4040a4040e0040e804064040a4040a00405804018040000124800488004880040840488004880046000488004cc4042400494804e4004940041400464004e0004e4c040000e48004dc0044800448004480044800408004080040800408004080040800408004080044c80488004480048800448004cc040dc040cc040cc040d0440cc040cc04020040cc040e00408c040dc0408c040600406004060040680406804060040052890003a0002a9c040e0040e80409c040e00406004020040200400001248004e0c04c880488c04a4004600046000408c0450404d04045c004a4004508045c004dc004d08040000e080044c0040800408004cc004080044c004080044c0040800408004c8004080042400408004480045800448004a0004480048c0408c0408c0408c040cc0408c0408c0408c0408c0408c040dc040cc040e4040cc040dc0408c4404c8408c4404c8406884003289000320002a5c04098040d8040e00405c0409c040d804000012880045800488004580048800488004cc404d80041c004d8004a0004dc0045c004d8004580040000e04004440040400404004a0004040044400404004440040400444004440044400444004440048400484004840048400484004c4004140041400414004d800458004140041000404004040040400404004040040400454004c80040005e480041000410004c8004c80049c40448004c80046880448004c8004c800494804480044800448004c800448004480049c00448004884049c004d4040100401404050040140405004050040540406804010040500405c04098040500402804018040140405804028040984405804060440540401400c1000c1000c9000cd400c8480c1000c1000c8440c9400c6400c5800c6900c8440c0440cd800c5800c6840c6400c9c00cd800c940041400490004100041000410004940040001e940409404068040980400001294004584045500494004540041400494004940049c0041c004940041c0040000e1d00454004c800410004c8004100044800448004100046400448004c800490004480044c8044800448004a400454004e000424004a480494004a40041d040940409404010040100401004010040a0040100406c84018040d444018040a40408c840180409404014040940409444058040940405c44094040d400c5400c1000c1000c1400c0440c1000cc480c1000ca80049000c0480c9000c6400c2400ce000c9c40ca400ca8004e000c6400c100045400410004540041400460004d40040001ea004094440a00400001260004600046000410004100041000490004100041000494004140040000e48004d44044800448004480044800410004100041000410004c8004c8004c8004c80049440448004c800448004c8004480044800448c049400488c04940048400804008e0008040084800844008840084800884008040084400884008449050003e00026440085c008044088400890008c400884008dc0088440884c0890008100084800814008dc0080005e60004600045c004dc004e4004a0004600045c00494004140040000ec8004c8004c8004c8004d8004c8004a0004c8004cc404c8004dc004c80041c004c8004dc0044800448004d8004480049c004a00049cc049c004a4004a40049c004cc4408c440d8040cc440d8040cc440cc440cc440cc440680401c0401c0401c040e0040dc040980401c04098040980405c0408c8405c0409804064040640405c040a000cd800cdc00cd800cdc40cd800ca000c1040cc480ca000cdc00cdc00c0440c2400c0440cd800c9c00cd800ca000c9c00ca000458004644045800458004a00045c0041c0040001e9804000012600045c004dc004e400458004dc004600041c0041c0040000e48004c800448004480044800448004c800448004c8004480044800448004480044800448004c8004d8004c8004e0004c8004d8004488044840488804484048880464804940409404094040a8c40d40409404060040d4040d8440d40401c04018040e4040e4040dc040dc040d80401804018040200401c040940405804094040640405c0405c040d400c5400cd400cd800c9800cd400c9840c8480c9840cd400c1c00c9c00c4480c84c0c9c00cd800cd800cd800ce000ce000cd800c54004540045400454004540041c004580040001e00012540049800454004d4004dc0049800458004d40040000e44004440044400444004944044400444004440044400444004440045d00444004dcc0444004844044440484404a080444404448040c0048c0040c0048c0045800414004d0004440049000444004d800444004d0004d0004100040005e50004100040c004100040c004a88040c0048c0045000448c049c0040c004580045c404d000418004540045800448c045840448c0450004100045000494004e40048c4049400454004500040c040100400c040100400c040900400c040d00404c0400c040500400c04068040e40400c040940404c04094040a40404c040d80409004054040900401004028040e4040540400001250004584046400494004940040000e10004d0004d0004100040c00410004100048c004100048c004900048c00490004640040c004180048c00498004540048c00424004100041400410004540042400454404940045000498004500041004050040100400c0400c0400c0400c0400c0400c040584400c040d00400c04054840500404c040a00404c04050840e0040a404010040d40401004054840a004058040d4040000125000450004a4004540040000e50004d000419004500045000450004100040c004100040c004200040c0045c0040c004a8804dc00414004d040414004600044880450004140045000410004500045040494004940045000494004500040c040d00400c0400c040900400c040100400c040100400c040500400c040500400c04060040dc0404c040280404c040a00409c04090040dc040900406004090040dc04020040000125c004504045c0040000ed040444004c4004c4004e0804c4004c4004c4004c40049c00404404504049c0049c0044400491004944049c0044004000040dc04000040840408004040040840404004000040800404004022489000320001a400409804000440400404c040c004040040d80404044040c404c0400c0408404010040d804000052580044480450404e0004200048c004d8004900041000444804944049c00448804440049000410004580040005ed40049c004c8404d400448404d4004d4004c8404d4004c84049c004c8404c8404c8404a400418004180041800418004dc004d800418004540041800454004540049800448804980045800498004a0004a000498004d4040e04405c040d4040d4040d4040d4040d4040d4040d40401c0405c04064040640405c04018040d8040180401804020040d804018040d404018040d40405c040580405804000012540040000e50004d000450004500045000450004d000464c04d000450004d00049c004d0004d4404d0004140041800414004e0004e0004d8004d400414004d400424004140041c0041800454004500045400450004600049800458004d0040d0040d0040d004090040d0040d0040d0040d0040d0040d0040d0040d0040d0040d0040580401804058040600406004058040d4040d4040d4040d4040dc040dc040d4040000120000e10004080044c004cc0048800408004080044c0044c00408004cc0048800408004cc00408004080045800414004080049040408004880045000414004880048880488004d4004900044c0040c004500040c0049800498004900040000e0c004080040800408004080049c4040800408004688048c0040800408004948048c0048c0040800408004688048c0048c0048c00454004880048cc04e400458404e400458004d00040c0046880450004d0004d8004d8004d00040000e1cc044c00408004100040c00410004080040c004080044c004cc00408004cc0048800408004080048c0040800464004e000408004880045000488004500046000488004d4004900044c004900044c0040c00424004e0004900040000e0c0040c0040c0040c0048c0040c0040800408004080040800408004080040800408004944040800408004cc00408004688048c004dc004880045c004880048c804dc00460004d00040c004d00040c0044c8045c00494004d00040000e150044c0040800415004cc004080044c004080044c00408004080040c004080040c00408004080048c004080048c00408004a000488004d80048800424004880045c00458004d80044c004d80044c0049c004a0004d80041c0040000ed400454004d4004d800498004d4004cc404cc404cc404d40041c0049c004a4004a40049c004080040800408004080040800408004d400488004d40048800454004880048c4045400454004540045400454004d80044c404540040000e1800454004d000498004dc40498004a0004d0004d0004d0004d0004d0004d0004d0004d0004980041800498004a0004a000498004d400414004d400414004140041c004d4004d000414004d000414004d00049800494004980040000ecc0044c004cc004cc004cc004cc0044c004cc0044c004cc004cc004cc004cc004cc004cc004cc004cc004cc004cc004cc004cc004140049400414004940049c0049c00494004d0004d0004d0004d0004d0004d8004d8004d00040000e00002

lemma jj12_ok : ∀ e ∈ jj12, Par 12 e.1 ∧ e.2 = ents 12 e.1 := by decide +kernel

lemma dd12_ok : ∀ p q : Fin 12, p.val < q.val → (p.val, q.val) ∈ dd12 := by decide +kernel

lemma run12 : (run 12 jj12 dd12 30 [] code12).isSome = true := by decide +kernel

end HamDecomp.StongThree

namespace HamDecomp.StongThree

/-! ### the theorem -/

lemma self_inv {W : Type} (p : Equiv.Perm W) (x : W) : p (p⁻¹ x) = x := by
  rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]

lemma inv_self {W : Type} (p : Equiv.Perm W) (x : W) : p⁻¹ (p x) = x := by
  rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply]

/-- a cyclic permutation of a finite type is a rotation -/
lemma rotate {V : Type} [Fintype V] (p : Equiv.Perm V) (hp : p.IsCycleOn (Set.univ : Set V))
    {m : ℕ} (hm : Fintype.card V = m + 2) :
    ∃ e : Fin (m + 2) ≃ V, ∀ i, e (i + 1) = p (e i) := by
  classical
  have hne : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨x⟩ := hne
  have hp' : p.IsCycleOn ((Finset.univ : Finset V) : Set V) := by simpa using hp
  have key : ∀ a b : ℕ, (p ^ a) x = (p ^ b) x ↔ a ≡ b [MOD m + 2] := by
    intro a b
    have := hp'.pow_apply_eq_pow_apply (Finset.mem_univ x) (m := a) (n := b)
    rwa [Finset.card_univ, hm] at this
  let f : Fin (m + 2) → V := fun i => (p ^ i.val) x
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp [hm]⟩
    intro a b hab
    have := (key _ _).1 hab
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt this a.isLt b.isLt)
  refine ⟨Equiv.ofBijective f hf, ?_⟩
  intro i
  change (p ^ (i + 1).val) x = p ((p ^ i.val) x)
  rw [← Equiv.Perm.mul_apply, ← pow_succ', key, Fin.val_add]
  simpa using Nat.mod_modEq (i.val + 1) (m + 2)

lemma card_ge {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (h : HasHamiltonDecomp G k) : 3 ≤ Fintype.card V := by
  obtain ⟨u, c, hc, _⟩ := h
  have := (hc ⟨0, hk⟩).isCycle.three_le_length
  rwa [(hc ⟨0, hk⟩).length_eq] at this

lemma degree_bound {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {s : ℕ}
    (h3 : 3 ≤ Fintype.card V) (h : PermDecomp G s) : 2 * s + 1 ≤ Fintype.card V := by
  obtain ⟨π, hc, ha, hdis, _⟩ := h
  have hne : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨x⟩ := hne
  have hsq : ∀ i, π i x ≠ (π i)⁻¹ x := by
    intro i h
    have hp' : (π i).IsCycleOn ((Finset.univ : Finset V) : Set V) := by simpa using hc i
    have h2 : ((π i) ^ 2) x = x := by
      rw [pow_two, Equiv.Perm.mul_apply, h, self_inv]
    have := (hp'.pow_apply_eq (Finset.mem_univ x)).1 h2
    rw [Finset.card_univ] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  let f : Option (Fin s × Bool) → V := fun o => match o with
    | none => x
    | some (i, true) => π i x
    | some (i, false) => (π i)⁻¹ x
  have hx : ∀ i, (π i)⁻¹ x ≠ x := by
    intro i h
    have := ha i ((π i)⁻¹ x)
    rw [self_inv, h] at this
    exact this.ne rfl
  have hinv : ∀ i j, (π i)⁻¹ x = (π j)⁻¹ x → i = j := by
    intro i j h
    by_contra hij
    refine (hdis i j hij ((π i)⁻¹ x)).1 ?_
    rw [self_inv, h, self_inv]
  have hf : Function.Injective f := by
    rintro (_ | ⟨i, _ | _⟩) (_ | ⟨j, _ | _⟩) h
    · rfl
    · exact absurd h.symm (hx j)
    · exact absurd h (ha j x).ne
    · exact absurd h (hx i)
    · rw [hinv i j h]
    · by_cases hij : i = j
      · subst hij; exact absurd h.symm (hsq i)
      · exact absurd h.symm (hdis i j hij x).2
    · exact absurd h.symm (ha i x).ne
    · by_cases hij : i = j
      · subst hij; exact absurd h (hsq i)
      · exact absurd h (hdis j i (Ne.symm hij) x).2
    · by_cases hij : i = j
      · rw [hij]
      · exact absurd h.symm (hdis i j hij x).1
  have := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at this
  omega

open HamDecomp.Start (ringGraph ringTwo ringConnected) in
theorem goal_of_perm {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    (h3 : 3 ≤ Fintype.card V) (h : PermDecomp H 3) : Goal H := by
  have h7 := degree_bound h3 h
  obtain ⟨π, hc, ha, hdis, hcov⟩ := h
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 2 := ⟨Fintype.card V - 2, by omega⟩
  obtain ⟨e, he⟩ := rotate (π 0) (hc 0) hm
  have same : ∀ i j : Fin 3, i ≠ j → ∀ u v, (ringGraph (π i) (ha i)).Adj u v →
      ¬ (ringGraph (π j) (ha j)).Adj u v := by
    intro i j hij u v h1 h2
    have h1 : v = π i u ∨ u = π i v := h1
    have h2 : v = π j u ∨ u = π j v := h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact (hdis i j hij u).1 (h2.symm.trans h1)
    · exact (hdis i j hij v).2 (by rw [← h2, h1, inv_self])
    · exact (hdis i j hij u).2 (by rw [← h2, h1, inv_self])
    · exact (hdis i j hij v).1 (h2.symm.trans h1)
  have hn : ∀ x y : V, y = π 0 x ↔ nxt (m + 2) (e.symm x).val = (e.symm y).val := by
    intro x y
    have h1 : ((e.symm x) + 1).val = nxt (m + 2) (e.symm x).val := by
      have := (e.symm x).isLt
      rw [Fin.val_add]
      unfold nxt
      rw [Fin.val_one]
      split_ifs with h
      · rw [h, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    rw [← h1, ← Fin.ext_iff, Equiv.eq_symm_apply, he, Equiv.apply_symm_apply]
    exact eq_comm
  have ht : Tri (m + 2) H (ringGraph (π 0) (ha 0)) (ringGraph (π 1) (ha 1))
      (ringGraph (π 2) (ha 2)) e.symm := by
    refine ⟨fun u v => ⟨fun h => ?_, ?_⟩, fun u v => or_congr (hn u v) (hn v u),
      same 0 1 (by decide), same 0 2 (by decide), same 1 2 (by decide)⟩
    · obtain ⟨i, x, hx⟩ := hcov s(u, v) h
      have h1 : (ringGraph (π i) (ha i)).Adj u v := by
        rcases Sym2.eq_iff.1 hx with ⟨rfl, h⟩ | ⟨h, rfl⟩
        · exact Or.inl h
        · exact Or.inr h
      fin_cases i
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h1)
    · have : ∀ i, (ringGraph (π i) (ha i)).Adj u v → H.Adj u v := by
        rintro i (h | h)
        · rw [h]; exact ha i u
        · rw [h]; exact (ha i v).symm
      rintro (h | h | h)
      exacts [this 0 h, this 1 h, this 2 h]
  have c2 := ringConnected (π 1) (ha 1) (hc 1) h3
  have t2 := ringTwo (π 1) (ha 1) (hc 1) h3
  have c3 := ringConnected (π 2) (ha 2) (hc 2) h3
  have t3 := ringTwo (π 2) (ha 2) (hc 2) h3
  generalize e.symm = L at ht
  clear hn he e
  generalize m + 2 = n at *
  by_cases h13 : 13 ≤ n
  · exact large h13 ht c2 t2 c3 t3
  · have hc : n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by_cert (by decide) ht c2 t2 c3 t3 jj7_ok dd7_ok run7
    · exact by_cert (by decide) ht c2 t2 c3 t3 jj8_ok dd8_ok run8
    · exact by_cert (by decide) ht c2 t2 c3 t3 jj9_ok dd9_ok run9
    · exact by_cert (by decide) ht c2 t2 c3 t3 jj10_ok dd10_ok run10
    · exact by_cert (by decide) ht c2 t2 c3 t3 jj11_ok dd11_ok run11
    · exact by_cert (by decide) ht c2 t2 c3 t3 jj12_ok dd12_ok run12

/-- Stong's theorem for an odd cycle and three Hamilton cycles -/
theorem cycleCase_three :
    ∀ (m : ℕ) (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V),
      3 ≤ m → Odd m →
      HamDecomp.HasHamiltonDecomp H 3 →
      HamDecomp.HasHamiltonDecomp (boxProd (cycleGraph m) H) 4 := by
  intro m V _ _ H hm ho h
  have h3 := card_ge (by decide) h
  have hcard : 3 ≤ Fintype.card (Fin m × V) := by
    rw [Fintype.card_prod, Fintype.card_fin]; nlinarith
  exact (perm_iff _ _ hcard).2
    (goal_of_perm h3 ((perm_iff H 3 h3).1 h) m hm (Nat.odd_iff.1 ho))

end HamDecomp.StongThree
