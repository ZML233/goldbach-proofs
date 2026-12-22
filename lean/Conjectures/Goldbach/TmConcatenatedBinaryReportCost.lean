import Mathlib

namespace TmConcatenatedBinaryReportCostAux

private def data (b : Bool) : List (Bool × Bool) := [(false, false), (b, false)]

private def valid (n : ℕ) (w : List (Bool × Bool)) : Prop :=
  (∃ b, w = data b) ∨
  (∃ (a : Bool) (v : List Bool), v.length + 1 = n ∧
    w = ((a :: v).flatMap data) ++ [(true, a)])

private def fits (k : ℕ) (L : List (Bool × Bool) → Prop) : Prop :=
  ∃ (q : Fin k) (D : Fin k → Bool → Fin k) (W : Fin k → Bool → Bool),
    ∀ w, L w → ∀ i, (h : i < w.length) →
      W (((w.take i).map Prod.fst).foldl D q) w[i].1 = w[i].2

private def series (n : ℕ) (w : List (Bool × Bool)) : Prop :=
  ∃ ws : List (List (Bool × Bool)), (∀ u ∈ ws, valid n u) ∧ ws.flatten = w

private lemma fits_mono {k₁ k₂ : ℕ} {L : List (Bool × Bool) → Prop}
    (hle : k₁ ≤ k₂) (h : fits k₁ L) : fits k₂ L := by
  obtain ⟨q, D, W, hspec⟩ := h
  have hk1 : 0 < k₁ := Fin.pos q
  let emb : Fin k₁ → Fin k₂ := fun x => ⟨x.val, lt_of_lt_of_le x.isLt hle⟩
  let D' : Fin k₂ → Bool → Fin k₂ := fun x b =>
    if hx : x.val < k₁ then emb (D ⟨x.val, hx⟩ b) else emb q
  let W' : Fin k₂ → Bool → Bool := fun x b =>
    if hx : x.val < k₁ then W ⟨x.val, hx⟩ b else false
  have hfold : ∀ (bs : List Bool) (s : Fin k₁),
      bs.foldl D' (emb s) = emb (bs.foldl D s) := by
    intro bs
    induction bs with
    | nil => intro s; rfl
    | cons b bs ih =>
      intro s
      simp only [List.foldl_cons]
      have hstep : D' (emb s) b = emb (D s b) := by simp [D', emb]
      rw [hstep, ih]
  refine ⟨emb q, D', W', fun w hw i hi => ?_⟩
  rw [hfold]
  simp only [W', emb, Fin.isLt, ↓reduceDIte]
  exact hspec w hw i hi

private lemma fits_six_valid (n : ℕ) : fits 6 (valid n) := by
  let D : Fin 6 → Bool → Fin 6 := fun s b =>
    match s.val, b with
    | 0, _ => ⟨1, by decide⟩
    | 1, false => ⟨2, by decide⟩
    | 1, true => ⟨3, by decide⟩
    | 2, false => ⟨4, by decide⟩
    | 2, true => ⟨2, by decide⟩
    | 3, false => ⟨5, by decide⟩
    | 3, true => ⟨3, by decide⟩
    | 4, _ => ⟨2, by decide⟩
    | _, _ => ⟨3, by decide⟩
  let W : Fin 6 → Bool → Bool := fun s b =>
    match s.val, b with
    | 3, true => true
    | _, _ => false
  have hstep_data : ∀ (a b : Bool),
      ((data b).map Prod.fst).foldl D (if a then ⟨3, by decide⟩ else ⟨2, by decide⟩) =
        (if a then ⟨3, by decide⟩ else ⟨2, by decide⟩) := by
    intro a b; cases a <;> cases b <;> decide
  have hfold_flat : ∀ (a : Bool) (v : List Bool),
      ((v.flatMap data).map Prod.fst).foldl D (if a then ⟨3, by decide⟩ else ⟨2, by decide⟩) =
        (if a then ⟨3, by decide⟩ else ⟨2, by decide⟩) := by
    intro a v
    induction v with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.flatMap_cons, List.map_append, List.foldl_append]
      rw [hstep_data a b, ih]
  have hcheck_flat : ∀ (a : Bool) (v : List Bool) (i : ℕ) (hi : i < (v.flatMap data).length),
      W ((((v.flatMap data).take i).map Prod.fst).foldl D (if a then ⟨3, by decide⟩ else ⟨2, by decide⟩))
        ((v.flatMap data)[i].1) = (v.flatMap data)[i].2 := by
    intro a v
    induction v with
    | nil => intro i hi; simp at hi
    | cons b bs ih =>
      intro i hi
      simp only [List.flatMap_cons] at hi ⊢
      by_cases h0 : i = 0
      · subst h0; cases a <;> cases b <;> simp [data, D, W]
      · by_cases h1 : i = 1
        · subst h1; cases a <;> cases b <;> simp [data, D, W]
        · have hi2 : 2 ≤ i := by omega
          have hlen2 : (data b).length = 2 := rfl
          have hi' : i - 2 < (bs.flatMap data).length := by
            simp only [List.length_append, hlen2] at hi; omega
          have htake : (data b ++ bs.flatMap data).take i = data b ++ (bs.flatMap data).take (i - 2) := by
            rw [List.take_append, hlen2, List.take_of_length_le (by omega)]
          have hget : (data b ++ bs.flatMap data)[i] = (bs.flatMap data)[i - 2] := by
            rw [List.getElem_append_right (by rw [hlen2]; omega)]
            simp [hlen2]
          rw [htake, List.map_append, List.foldl_append, hstep_data a b, hget]
          exact ih (i - 2) hi'
  refine ⟨⟨0, by decide⟩, D, W, fun w hw i hi => ?_⟩
  rcases hw with ⟨b, rfl⟩ | ⟨a, v, _, rfl⟩
  · have hlen : (data b).length = 2 := rfl
    rw [hlen] at hi
    interval_cases i <;> cases b <;> simp [data, D, W]
  · simp only [List.flatMap_cons, List.append_assoc] at hi ⊢
    by_cases h0 : i = 0
    · subst h0; cases a <;> simp [data, D, W]
    · by_cases h1 : i = 1
      · subst h1; cases a <;> simp [data, D, W]
      · have hi2 : 2 ≤ i := by omega
        have hlen2 : (data a).length = 2 := rfl
        have hj_lt : i - 2 < (v.flatMap data ++ [(true, a)]).length := by
          simp only [List.length_append, hlen2] at hi ⊢; omega
        have htake1 : (data a ++ (v.flatMap data ++ [(true, a)])).take i =
            data a ++ (v.flatMap data ++ [(true, a)]).take (i - 2) := by
          rw [List.take_append, hlen2, List.take_of_length_le (by omega)]
        have hget1 : (data a ++ (v.flatMap data ++ [(true, a)]))[i] =
            (v.flatMap data ++ [(true, a)])[i - 2] := by
          rw [List.getElem_append_right (by rw [hlen2]; omega)]
          simp [hlen2]
        have hinit : ((data a).map Prod.fst).foldl D ⟨0, by decide⟩ =
            if a then ⟨3, by decide⟩ else ⟨2, by decide⟩ := by
          cases a <;> decide
        rw [htake1, List.map_append, List.foldl_append, hinit, hget1]
        by_cases hj : i - 2 < (v.flatMap data).length
        · have htake2 : (v.flatMap data ++ [(true, a)]).take (i - 2) = (v.flatMap data).take (i - 2) := by
            rw [List.take_append_of_le_length (le_of_lt hj)]
          have hget2 : (v.flatMap data ++ [(true, a)])[i - 2] = (v.flatMap data)[i - 2] := by
            rw [List.getElem_append_left hj]
          rw [htake2, hget2]
          exact hcheck_flat a v (i - 2) hj
        · have hjeq : i - 2 = (v.flatMap data).length := by
            simp only [List.length_append, List.length_singleton] at hj_lt; omega
          have htake2 : (v.flatMap data ++ [(true, a)]).take (i - 2) = v.flatMap data := by
            rw [hjeq, List.take_left]
          have hget2 : (v.flatMap data ++ [(true, a)])[i - 2] = (true, a) := by
            rw [List.getElem_append_right (by omega)]
            simp [hjeq]
          rw [htake2, hget2, hfold_flat a v]
          cases a <;> decide

private lemma upper_bound (n : ℕ) (hn : 1 ≤ n) :
    fits (2 ^ n + 2 ^ (n - 1) - 1) (series n) := by
  let H := 2 ^ (n - 1)
  let N := 2 ^ n
  let K := N + H - 1
  have hH_pos : 1 ≤ H := Nat.one_le_two_pow
  have hN_eq : N = 2 * H := by
    dsimp only [N, H]
    rw [← pow_succ', show n - 1 + 1 = n by omega]
  have hN_lt_K_or : ∀ x, x < N → x < K := fun x hx => by omega
  have h1_lt_K : 1 < K := by omega
  let Bstate : ℕ → Fin K := fun x => ⟨x % N, by have := Nat.mod_lt x (by omega : 0 < N); omega⟩
  let Mstate : ℕ → Fin K := fun u =>
    if h0 : u % H = 0 then ⟨0, by omega⟩
    else ⟨N + u % H - 1, by have := Nat.mod_lt u (by omega : 0 < H); omega⟩
  let D : Fin K → Bool → Fin K := fun s b =>
    if hlt : s.val < N then
      match b with
      | false => Mstate (s.val % H)
      | true => if s.val = 0 then ⟨1, h1_lt_K⟩ else ⟨0, by omega⟩
    else
      let u := s.val - N + 1
      match b with
      | false => Bstate (2 * u)
      | true => Bstate (2 * u + 1)
  let W : Fin K → Bool → Bool := fun s b =>
    if s.val < N then
      match b with
      | false => false
      | true => decide (H ≤ s.val)
    else false
  have hB_data : ∀ (x : ℕ) (hx : x < N) (b : Bool),
      ((data b).map Prod.fst).foldl D ⟨x, by omega⟩ =
        ⟨(2 * (x % H) + if b then 1 else 0), by
          have := Nat.mod_lt x (by omega : 0 < H); cases b <;> simp <;> omega⟩ := by
    intro x hx b
    simp only [data, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    have hstep1 : D ⟨x, by omega⟩ false = Mstate (x % H) := by
      simp [D, hx]
    rw [hstep1]
    by_cases h0 : x % H = 0
    · have hM0 : Mstate (x % H) = ⟨0, by omega⟩ := by simp [Mstate, h0]
      rw [hM0]
      cases b
      · apply Fin.ext; simp [D, Mstate, h0, show (0 : ℕ) < N by omega]
      · apply Fin.ext; simp [D, h0, show (0 : ℕ) < N by omega]
    · have hM : Mstate (x % H) = ⟨N + x % H - 1, by have := Nat.mod_lt x (by omega : 0 < H); omega⟩ := by
        simp [Mstate, h0, Nat.mod_mod]
      rw [hM]
      have hnotlt : ¬ (N + x % H - 1 < N) := by omega
      have hu : N + x % H - 1 - N + 1 = x % H := by omega
      cases b
      · apply Fin.ext
        have hlt2 : 2 * (x % H) < N := by have := Nat.mod_lt x (by omega : 0 < H); omega
        simp [D, Bstate, hnotlt, hu, Nat.mod_eq_of_lt hlt2]
      · apply Fin.ext
        have hlt2 : 2 * (x % H) + 1 < N := by have := Nat.mod_lt x (by omega : 0 < H); omega
        simp [D, Bstate, hnotlt, hu, Nat.mod_eq_of_lt hlt2]
  have hW_data : ∀ (x : ℕ) (hx : x < N) (b : Bool) (i : ℕ) (hi : i < (data b).length),
      W ((((data b).take i).map Prod.fst).foldl D ⟨x, by omega⟩) (data b)[i].1 = (data b)[i].2 := by
    intro x hx b i hi
    have hlen : (data b).length = 2 := rfl
    rw [hlen] at hi
    interval_cases i
    · simp [data, W, hx]
    · simp only [data, List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
        List.foldl_cons, List.foldl_nil, List.getElem_cons_succ, List.getElem_cons_zero]
      have hstep1 : D ⟨x, by omega⟩ false = Mstate (x % H) := by simp [D, hx]
      rw [hstep1]
      by_cases h0 : x % H = 0
      · have hM0 : Mstate (x % H) = ⟨0, by omega⟩ := by simp [Mstate, h0]
        rw [hM0]
        cases b
        · simp [W, show (0 : ℕ) < N by omega]
        · simp [W, show (0 : ℕ) < N by omega]; omega
      · have hM : Mstate (x % H) = ⟨N + x % H - 1, by have := Nat.mod_lt x (by omega : 0 < H); omega⟩ := by
          simp [Mstate, h0, Nat.mod_mod]
        rw [hM]
        have hnotlt : ¬ (N + x % H - 1 < N) := by omega
        simp [W, hnotlt]
  have hstep_mod : ∀ (x : ℕ) (b : Bool),
      (2 * (x % H) + if b then 1 else 0) = (2 * x + if b then 1 else 0) % N := by
    intro x b
    have hdiv : x = H * (x / H) + x % H := (Nat.div_add_mod x H).symm
    have hlt : 2 * (x % H) + (if b then 1 else 0) < N := by
      have := Nat.mod_lt x (by omega : 0 < H); cases b <;> simp <;> omega
    calc 2 * (x % H) + (if b then 1 else 0)
        = (2 * (x % H) + (if b then 1 else 0)) % N := (Nat.mod_eq_of_lt hlt).symm
      _ = (N * (x / H) + (2 * (x % H) + (if b then 1 else 0))) % N := by
          rw [Nat.mul_add_mod]
      _ = (2 * x + (if b then 1 else 0)) % N := by
          congr 1; rw [hN_eq]; linarith
  have hfold_list : ∀ (v : List Bool) (x : ℕ) (hx : x < N),
      ∃ y : ℕ, ∃ hy : y < N,
        ((v.flatMap data).map Prod.fst).foldl D ⟨x, hN_lt_K_or x hx⟩ = ⟨y, hN_lt_K_or y hy⟩ ∧
        (v.length = n → (H ≤ y ↔ v.head? = some true)) := by
    have hshift_all : ∀ (m : List Bool) (acc : ℕ),
        m.foldl (fun a d => 2 * a + if d then 1 else 0) acc =
          acc * 2 ^ m.length + m.foldl (fun a d => 2 * a + if d then 1 else 0) 0 := by
      intro m
      induction m with
      | nil => intro acc; simp
      | cons d ds ihd =>
        intro acc
        simp only [List.foldl_cons, List.length_cons, pow_succ, mul_zero, zero_add]
        rw [ihd (2 * acc + if d then 1 else 0), ihd (if d then 1 else 0)]
        ring
    have hfold_lt : ∀ (l : List Bool),
        l.foldl (fun acc c => 2 * acc + if c then 1 else 0) 0 < 2 ^ l.length := by
      intro l
      induction l with
      | nil => simp
      | cons c cs ihc =>
        simp only [List.foldl_cons, List.length_cons, pow_succ, mul_zero, zero_add]
        rw [hshift_all cs]
        cases c <;> simp <;> omega
    have hval : ∀ (v : List Bool) (x : ℕ) (hx : x < N),
        ∃ y : ℕ, ∃ hy : y < N,
          ((v.flatMap data).map Prod.fst).foldl D ⟨x, hN_lt_K_or x hx⟩ = ⟨y, hN_lt_K_or y hy⟩ ∧
          y = (x * 2 ^ v.length + v.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0) % N := by
      intro v
      induction v with
      | nil =>
        intro x hx
        exact ⟨x, hx, rfl, by simp [Nat.mod_eq_of_lt hx]⟩
      | cons b bs ih =>
        intro x hx
        simp only [List.flatMap_cons, List.map_append, List.foldl_append]
        rw [hB_data x hx b]
        let x' := 2 * (x % H) + if b then 1 else 0
        have hx' : x' < N := by
          have := Nat.mod_lt x (by omega : 0 < H); dsimp only [x']; cases b <;> simp <;> omega
        obtain ⟨y, hy, hfold, hy_eq⟩ := ih x' hx'
        refine ⟨y, hy, hfold, ?_⟩
        rw [hy_eq]
        have hx'_mod : x' = (2 * x + if b then 1 else 0) % N := hstep_mod x b
        simp only [List.length_cons, List.foldl_cons, mul_zero, zero_add]
        rw [hshift_all bs (if b then 1 else 0), hx'_mod]
        have hpow : x * 2 ^ (bs.length + 1) + ((if b then 1 else 0) * 2 ^ bs.length +
            bs.foldl (fun acc c => 2 * acc + if c then 1 else 0) 0) =
            (2 * x + if b then 1 else 0) * 2 ^ bs.length +
            bs.foldl (fun acc c => 2 * acc + if c then 1 else 0) 0 := by
          rw [pow_succ]; ring
        rw [hpow]
        rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    intro v x hx
    obtain ⟨y, hy, hfold, hy_eq⟩ := hval v x hx
    refine ⟨y, hy, hfold, fun hvlen => ?_⟩
    cases v with
    | nil => simp at hvlen; omega
    | cons a rest =>
      simp only [List.head?_cons, Option.some.injEq]
      simp only [List.length_cons] at hvlen
      simp only [List.length_cons, hvlen, List.foldl_cons, mul_zero, zero_add] at hy_eq
      rw [hshift_all rest] at hy_eq
      have hrest_len : rest.length = n - 1 := by omega
      have hrest_pow : 2 ^ rest.length = H := by rw [hrest_len]
      have hrem_lt : rest.foldl (fun acc c => 2 * acc + if c then 1 else 0) 0 < H := by
        rw [← hrest_pow]; exact hfold_lt rest
      rw [show x * 2 ^ n = N * x by rw [mul_comm], Nat.mul_add_mod] at hy_eq
      rw [hrest_pow] at hy_eq
      have hval_lt : (if a then 1 else 0) * H +
          rest.foldl (fun acc c => 2 * acc + if c then 1 else 0) 0 < N := by
        cases a <;> simp <;> omega
      rw [Nat.mod_eq_of_lt hval_lt] at hy_eq
      rw [hy_eq]
      cases a <;> simp <;> omega
  have hvalid_ok : ∀ (u : List (Bool × Bool)) (hu : valid n u) (x : ℕ) (hx : x < N),
      (∃ y : ℕ, ∃ hy : y < N, ((u.map Prod.fst).foldl D ⟨x, hN_lt_K_or x hx⟩) = ⟨y, hN_lt_K_or y hy⟩) ∧
      (∀ i (hi : i < u.length), W (((u.take i).map Prod.fst).foldl D ⟨x, hN_lt_K_or x hx⟩) u[i].1 = u[i].2) := by
    intro u hu x hx
    rcases hu with ⟨b, rfl⟩ | ⟨a, v, hvlen, rfl⟩
    · refine ⟨⟨2 * (x % H) + if b then 1 else 0, by
        have := Nat.mod_lt x (by omega : 0 < H); cases b <;> simp <;> omega, hB_data x hx b⟩,
        hW_data x hx b⟩
    · obtain ⟨y, hy, hfold, hhead⟩ := hfold_list (a :: v) x hx
      have hHy : H ≤ y ↔ a = true := by
        have := hhead (by simp [hvlen])
        simpa using this
      constructor
      · simp only [List.map_append, List.foldl_append, List.map_cons, List.map_nil, List.foldl_cons,
          List.foldl_nil]
        rw [hfold]
        by_cases hy0 : y = 0
        · refine ⟨1, by omega, ?_⟩
          apply Fin.ext; simp [D, hy0, show (0 : ℕ) < N by omega]
        · refine ⟨0, by omega, ?_⟩
          apply Fin.ext; simp [D, hy, hy0]
      · intro i hi
        by_cases hilt : i < ((a :: v).flatMap data).length
        · have htake : (((a :: v).flatMap data) ++ [(true, a)]).take i =
              ((a :: v).flatMap data).take i := List.take_append_of_le_length (le_of_lt hilt)
          have hget : (((a :: v).flatMap data) ++ [(true, a)])[i] =
              ((a :: v).flatMap data)[i] := List.getElem_append_left hilt
          rw [htake, hget]
          have hcheck_flat : ∀ (l : List Bool) (x0 : ℕ) (hx0 : x0 < N) (j : ℕ)
              (hj : j < (l.flatMap data).length),
              W ((((l.flatMap data).take j).map Prod.fst).foldl D ⟨x0, by omega⟩)
                ((l.flatMap data)[j].1) = (l.flatMap data)[j].2 := by
            intro l
            induction l with
            | nil => intro _ _ j hj; simp at hj
            | cons c cs ihc =>
              intro x0 hx0 j hj
              simp only [List.flatMap_cons] at hj ⊢
              by_cases hj2 : j < 2
              · have htake' : (data c ++ cs.flatMap data).take j = (data c).take j :=
                  List.take_append_of_le_length (by change j ≤ (data c).length; exact le_of_lt hj2)
                have hget' : (data c ++ cs.flatMap data)[j] = (data c)[j] :=
                  List.getElem_append_left hj2
                rw [htake', hget']
                exact hW_data x0 hx0 c j hj2
              · have hlen2 : (data c).length = 2 := rfl
                have hj' : j - 2 < (cs.flatMap data).length := by
                  simp only [List.length_append, hlen2] at hj; omega
                have htake' : (data c ++ cs.flatMap data).take j =
                    data c ++ (cs.flatMap data).take (j - 2) := by
                  rw [List.take_append, hlen2, List.take_of_length_le (by omega)]
                have hget' : (data c ++ cs.flatMap data)[j] = (cs.flatMap data)[j - 2] := by
                  rw [List.getElem_append_right (by rw [hlen2]; omega)]
                  simp [hlen2]
                rw [htake', List.map_append, List.foldl_append, hB_data x0 hx0 c, hget']
                exact ihc _ (by have := Nat.mod_lt x0 (by omega : 0 < H); cases c <;> simp <;> omega)
                  (j - 2) hj'
          exact hcheck_flat (a :: v) x hx i hilt
        · have hieq : i = ((a :: v).flatMap data).length := by
            simp only [List.length_append, List.length_singleton] at hi; omega
          have htake : (((a :: v).flatMap data) ++ [(true, a)]).take i = (a :: v).flatMap data := by
            rw [hieq, List.take_left]
          have hget : (((a :: v).flatMap data) ++ [(true, a)])[i] = (true, a) := by
            rw [List.getElem_append_right (by omega)]
            simp [hieq]
          rw [htake, hget, hfold]
          simp only [W, hy, ↓reduceIte]
          exact Bool.eq_iff_iff.mpr (by simpa using hHy)
  refine ⟨⟨0, by omega⟩, D, W, fun w hw i hi => ?_⟩
  obtain ⟨ws, hws, rfl⟩ := hw
  have hgen : ∀ (ws : List (List (Bool × Bool))) (x : ℕ) (hx : x < N),
      (∀ u ∈ ws, valid n u) → ∀ (i : ℕ) (hi : i < ws.flatten.length),
      W (((ws.flatten.take i).map Prod.fst).foldl D ⟨x, by omega⟩) ws.flatten[i].1 = ws.flatten[i].2 := by
    intro ws
    induction ws with
    | nil => intro _ _ _ i hi; simp at hi
    | cons u us ih =>
      intro x hx hall i hi
      simp only [List.flatten_cons] at hi ⊢
      have hu := hall u List.mem_cons_self
      have hus : ∀ u' ∈ us, valid n u' := fun u' hu' => hall u' (List.mem_cons_of_mem _ hu')
      obtain ⟨⟨y, hy, hfold⟩, hu_ok⟩ := hvalid_ok u hu x hx
      by_cases hiu : i < u.length
      · rw [List.take_append_of_le_length (le_of_lt hiu), List.getElem_append_left hiu]
        exact hu_ok i hiu
      · have hi' : i - u.length < us.flatten.length := by
          simp only [List.length_append] at hi; omega
        have htake : (u ++ us.flatten).take i = u ++ us.flatten.take (i - u.length) := by
          rw [List.take_append, List.take_of_length_le (by omega)]
        have hget : (u ++ us.flatten)[i] = us.flatten[i - u.length] := by
          rw [List.getElem_append_right (by omega)]
        rw [htake, List.map_append, List.foldl_append, hfold, hget]
        exact ih y hy hus (i - u.length) hi'
  exact hgen ws 0 (by omega) hws i hi

private lemma lower_bound (n k : ℕ) (hn : 1 ≤ n) (hfits : fits k (series n)) :
    2 ^ n + 2 ^ (n - 1) ≤ k + 1 := by
  obtain ⟨q, D, W, hspec⟩ := hfits
  let enc : List Bool → List Bool := fun v => (v.flatMap data).map Prod.fst
  let stB : List Bool → Fin k := fun v => (enc v).foldl D q
  let stM : List Bool → Fin k := fun u => ((enc u) ++ [false]).foldl D q
  -- Helper: any v of length n followed by m copies of false and then true is a valid series!
  have hvalid_data : ∀ b : Bool, valid n (data b) := fun b => Or.inl ⟨b, rfl⟩
  have hseries_probe : ∀ (v : List Bool) (j : ℕ) (a : Bool),
      v.length = n → j < n → v[j]? = some a →
      W ((enc v ++ enc (List.replicate j false)).foldl D q) true = a := by
    intro v j a hvlen hj hget
    let pref := v.take j
    let suf := v.drop j
    let tail := List.replicate j false
    let word_bits := suf ++ tail
    have hsuf_ne : suf ≠ [] := by
      intro h0
      have : suf.length = 0 := by rw [h0]; rfl
      simp [suf, hvlen] at this; omega
    cases hsuf : suf with
    | nil => exact absurd hsuf hsuf_ne
    | cons a' rest =>
      have ha' : a = a' := by
        have h1 : suf[0]? = v[j]? := by simp [suf]
        rw [hsuf] at h1
        simp only [List.getElem?_cons_zero] at h1
        exact Option.some.inj (hget.symm.trans h1.symm)
      rcases ha' with rfl
      have hlen_w : (rest ++ tail).length + 1 = n := by
        have hlen_s : suf.length = n - j := by simp [suf, hvlen]
        rw [hsuf, List.length_cons] at hlen_s
        simp [tail]; omega
      let longW : List (Bool × Bool) := ((a :: (rest ++ tail)).flatMap data) ++ [(true, a)]
      have hlong_valid : valid n longW := Or.inr ⟨a, rest ++ tail, hlen_w, rfl⟩
      let ws : List (List (Bool × Bool)) := pref.map data ++ [longW]
      have hws_valid : ∀ u ∈ ws, valid n u := by
        intro u hu
        simp only [ws, List.mem_append, List.mem_map, List.mem_singleton] at hu
        rcases hu with ⟨b, _, rfl⟩ | rfl
        · exact hvalid_data b
        · exact hlong_valid
      have hflat : ws.flatten = ((v ++ tail).flatMap data) ++ [(true, a)] := by
        simp only [ws, List.flatten_append, List.flatten_singleton, longW]
        have hpref : (pref.map data).flatten = pref.flatMap data := by
          rw [List.flatMap_def]
        rw [hpref, ← List.append_assoc, ← List.flatMap_append]
        congr 2
        have : pref ++ (a :: (rest ++ tail)) = (pref ++ suf) ++ tail := by
          rw [hsuf]; simp [List.append_assoc]
        rw [this, List.take_append_drop]
      have hser : series n (((v ++ tail).flatMap data) ++ [(true, a)]) := ⟨ws, hws_valid, hflat⟩
      let idx := ((v ++ tail).flatMap data).length
      have hlt : idx < (((v ++ tail).flatMap data) ++ [(true, a)]).length := by simp [idx]
      have hres := hspec _ hser idx hlt
      have htake : ((((v ++ tail).flatMap data) ++ [(true, a)]).take idx).map Prod.fst =
          enc v ++ enc tail := by
        rw [List.take_left]
        simp only [enc, List.flatMap_append, List.map_append]
      have hget_end : (((v ++ tail).flatMap data) ++ [(true, a)])[idx] = (true, a) := by
        rw [List.getElem_append_right (le_refl _)]
        simp [idx]
      rw [htake, hget_end] at hres
      exact hres
  have hseries_mid_false : ∀ (u : List Bool) (j : ℕ),
      W ((enc u ++ [false] ++ enc (List.replicate j false)).foldl D q) true = false := by
    intro u j
    -- Wait: enc u ++ [false] ++ enc (replicate j false) ++ [true] = enc (u ++ [false] ++ ...)??
    -- Let's check: [false] ++ (false, false)^j ++ [true] = [(false,false)]^j ++ [(false,true)]!
    -- Specifically, u followed by j copies of (false, false) and then (false, true) has inputs:
    -- enc u ++ (0,0)^j ++ [0, 1] = enc u ++ [0] ++ (0,0)^j ++ [1]!
    -- Because [0] ++ (0,0)^j = (0,0)^j ++ [0] (all zeros!!)!
    have hzeros : [false] ++ enc (List.replicate j false) = enc (List.replicate j false) ++ [false] := by
      induction j with
      | zero => rfl
      | succ j ih =>
        simp only [List.replicate_succ, enc, List.flatMap_cons, data, List.map_append,
          List.map_cons, List.map_nil] at ih ⊢
        simpa [List.append_assoc] using congrArg (fun l => [false, false] ++ l) ih
    let ws : List (List (Bool × Bool)) := (u ++ List.replicate j false ++ [true]).map data
    have hws_valid : ∀ w ∈ ws, valid n w := by
      intro w hw
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hw
      exact hvalid_data b
    have hflat : ws.flatten = ((u ++ List.replicate j false).flatMap data) ++ data true := by
      simp only [ws, ← List.flatMap_def, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
    have hser : series n (((u ++ List.replicate j false).flatMap data) ++ data true) :=
      ⟨ws, hws_valid, hflat⟩
    let idx := ((u ++ List.replicate j false).flatMap data).length + 1
    have hlt : idx < (((u ++ List.replicate j false).flatMap data) ++ data true).length := by
      dsimp only [idx]; rw [List.length_append]; simp [data]
    have hres := hspec _ hser idx hlt
    have htake : ((((u ++ List.replicate j false).flatMap data) ++ data true).take idx).map Prod.fst =
        enc u ++ [false] ++ enc (List.replicate j false) := by
      rw [List.take_append, List.take_of_length_le (by omega),
        show idx - ((u ++ List.replicate j false).flatMap data).length = 1 by omega]
      simp only [data, List.take_succ_cons, List.take_zero, List.flatMap_append, List.map_append,
        List.map_cons, List.map_nil, enc, List.append_assoc]
      rw [hzeros]
    have hget_end : (((u ++ List.replicate j false).flatMap data) ++ data true)[idx] = (true, false) := by
      rw [List.getElem_append_right (by omega)]
      simp [idx, data]
    rw [htake, hget_end] at hres
    exact hres
  have hB_inj : ∀ v₁ v₂ : List Bool, v₁.length = n → v₂.length = n → stB v₁ = stB v₂ → v₁ = v₂ := by
    intro v₁ v₂ h1 h2 heq
    apply List.ext_getElem (h1.trans h2.symm)
    intro j hj1 hj2
    have hlt : j < n := by omega
    have hp1 := hseries_probe v₁ j v₁[j] h1 hlt (List.getElem?_eq_getElem hj1)
    have hp2 := hseries_probe v₂ j v₂[j] h2 hlt (List.getElem?_eq_getElem hj2)
    simp only [List.foldl_append] at hp1 hp2
    change W ((enc (List.replicate j false)).foldl D (stB v₁)) true = v₁[j] at hp1
    change W ((enc (List.replicate j false)).foldl D (stB v₂)) true = v₂[j] at hp2
    rw [heq] at hp1
    exact hp1.symm.trans hp2
  have hM_inj : ∀ u₁ u₂ : List Bool, u₁.length = n - 1 → u₂.length = n - 1 → stM u₁ = stM u₂ → u₁ = u₂ := by
    intro u₁ u₂ h1 h2 heq
    have hB_eq : stB (u₁ ++ [false]) = stB (u₂ ++ [false]) := by
      have h1' : enc (u₁ ++ [false]) = (enc u₁ ++ [false]) ++ [false] := by
        simp [enc, data, List.flatMap_append, List.append_assoc]
      have h2' : enc (u₂ ++ [false]) = (enc u₂ ++ [false]) ++ [false] := by
        simp [enc, data, List.flatMap_append, List.append_assoc]
      simp only [stB, h1', h2', List.foldl_append]
      dsimp only [stM] at heq
      rw [List.foldl_append, List.foldl_append] at heq
      exact congrArg (fun s => [false].foldl D s) heq
    have hcat := hB_inj (u₁ ++ [false]) (u₂ ++ [false]) (by simp [h1]; omega) (by simp [h2]; omega) hB_eq
    exact List.append_cancel_right hcat
  have hBM_unique : ∀ (v u : List Bool), v.length = n → u.length = n - 1 →
      stB v = stM u → v = List.replicate n false ∧ u = List.replicate (n - 1) false := by
    intro v u hv hu heq
    constructor
    · apply List.ext_getElem (by simp [hv])
      intro j hj1 hj2
      simp only [List.getElem_replicate]
      have hlt : j < n := by omega
      have hp1 := hseries_probe v j v[j] hv hlt (List.getElem?_eq_getElem hj1)
      have hp2 := hseries_mid_false u j
      rw [List.foldl_append] at hp1
      rw [List.foldl_append] at hp2
      change W ((enc (List.replicate j false)).foldl D (stB v)) true = v[j] at hp1
      change W ((enc (List.replicate j false)).foldl D (stM u)) true = false at hp2
      rw [heq] at hp1
      exact hp1.symm.trans hp2
    · apply List.ext_getElem (by simp [hu])
      intro j hj1 hj2
      simp only [List.getElem_replicate]
      have hlt : j < n - 1 := by omega
      have h1' : enc (u ++ [false]) = (enc u ++ [false]) ++ [false] := by
        simp [enc, data, List.flatMap_append, List.append_assoc]
      have hp1 := hseries_probe (u ++ [false]) j u[j] (by simp [hu]; omega) (by omega)
        (by rw [List.getElem?_append_left hj1, List.getElem?_eq_getElem hj1])
      have hp2 := hseries_mid_false v j
      rw [h1', List.foldl_append, List.foldl_append] at hp1
      rw [List.foldl_append, List.foldl_append] at hp2
      have hstep1 : [false].foldl D (stM u) = [false].foldl D (stB v) := congrArg (fun s => [false].foldl D s) heq.symm
      change W ((enc (List.replicate j false)).foldl D ([false].foldl D (stM u))) true = u[j] at hp1
      change W ((enc (List.replicate j false)).foldl D ([false].foldl D (stB v))) true = false at hp2
      rw [hstep1] at hp1
      exact hp1.symm.trans hp2
  -- Now count the two images in Fin k!
  let words : (m : ℕ) → Finset (List Bool) := fun m =>
    (Finset.univ : Finset (Fin (2 ^ m))).image (fun i => List.ofFn fun j : Fin m => i.val.testBit j.val)
  have hwords_len : ∀ m, ∀ v ∈ words m, v.length = m := by
    intro m v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    simp
  have hwords_card : ∀ m, (words m).card = 2 ^ m := by
    intro m
    rw [Finset.card_image_of_injective]
    · simp
    · intro i j hij
      apply Fin.ext
      apply Nat.eq_of_testBit_eq
      intro r
      by_cases hr : r < m
      · have hget := congrArg (fun l => l[r]?) hij
        simp only [List.getElem?_ofFn, hr, ↓reduceDIte, Option.some.injEq] at hget
        exact hget
      · have hi : i.val < 2 ^ r := lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by norm_num) (by omega))
        have hj : j.val < 2 ^ r := lt_of_lt_of_le j.isLt (Nat.pow_le_pow_right (by norm_num) (by omega))
        rw [Nat.testBit_lt_two_pow hi, Nat.testBit_lt_two_pow hj]
  let SB : Finset (Fin k) := (words n).image stB
  let SM : Finset (Fin k) := (words (n - 1)).image stM
  have hSB_card : SB.card = 2 ^ n := by
    rw [Finset.card_image_of_injOn (fun v₁ h1 v₂ h2 h => hB_inj v₁ v₂ (hwords_len n v₁ h1) (hwords_len n v₂ h2) h),
      hwords_card]
  have hSM_card : SM.card = 2 ^ (n - 1) := by
    rw [Finset.card_image_of_injOn (fun u₁ h1 u₂ h2 h => hM_inj u₁ u₂ (hwords_len (n - 1) u₁ h1) (hwords_len (n - 1) u₂ h2) h),
      hwords_card]
  have hinter_le : (SB ∩ SM).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    obtain ⟨vx, hvx, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx).1
    obtain ⟨ux, hux, hxe⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx).2
    obtain ⟨vy, hvy, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hy).1
    obtain ⟨uy, huy, hye⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hy).2
    have h1 := (hBM_unique vx ux (hwords_len n vx hvx) (hwords_len (n - 1) ux hux) hxe.symm).1
    have h2 := (hBM_unique vy uy (hwords_len n vy hvy) (hwords_len (n - 1) uy huy) hye.symm).1
    rw [h1, h2]
  have hunion : (SB ∪ SM).card ≤ k := by
    calc (SB ∪ SM).card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
      _ = k := by simp
  have hinc := Finset.card_union_add_card_inter SB SM
  omega

end TmConcatenatedBinaryReportCostAux

theorem Conjectures.Goldbach.TmConcatenatedBinaryReportCost : (by
  exact
    ∀ n : ℕ, 1 ≤ n →
      let data := fun b : Bool => [(false,false),(b,false)]
      let valid := fun w : List (Bool × Bool) =>
        (∃ b, w = data b) ∨
        (∃ (a : Bool) (v : List Bool), v.length+1 = n ∧
          w = ((a::v).flatMap data) ++ [(true,a)])
      let fits := fun (k : ℕ) (L : List (Bool × Bool) → Prop) =>
        ∃ (q : Fin k) (D : Fin k → Bool → Fin k) (W : Fin k → Bool → Bool),
          ∀ w, L w → ∀ i, (h : i < w.length) →
            W (((w.take i).map Prod.fst).foldl D q) w[i].1 = w[i].2
      let series := fun w => ∃ ws : List (List (Bool × Bool)),
        (∀ u ∈ ws, valid u) ∧ ws.flatten = w
      fits 6 valid ∧ (∀ k, fits k series ↔ 2^n + 2^(n-1) ≤ k+1)) := by
  intro n hn
  refine ⟨TmConcatenatedBinaryReportCostAux.fits_six_valid n, fun k => ?_⟩
  constructor
  · exact TmConcatenatedBinaryReportCostAux.lower_bound n k hn
  · intro hle
    exact TmConcatenatedBinaryReportCostAux.fits_mono (by omega)
      (TmConcatenatedBinaryReportCostAux.upper_bound n hn)
