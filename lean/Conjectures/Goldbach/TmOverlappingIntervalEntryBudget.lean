import Mathlib


namespace Tm4
abbrev State (k : ℕ) := Fin k × ℤ × (ℤ → Bool)
abbrev Move (k : ℕ) := Bool × Bool × Fin k
abbrev Machine (k : ℕ) := Fin k → Option (Move k) × Option (Move k)

variable {k P : ℕ}

def stepAt (M : Machine k) (c : State k) : Option (State k) :=
  let x := c.2.1
  let f := c.2.2
  let row := M c.1
  ((if f x then row.2 else row.1)).map fun (w, right, q) =>
    (q, x + (if right then (1 : ℤ) else -1), fun i : ℤ => if i = x then w else f i)

def valid (M : Machine k) (z : ℕ → State k) (T : ℕ) :=
  (∀ t, t < T → stepAt M (z t) = some (z (t+1))) ∧ stepAt M (z T) = none

def enters (l h x y : ℤ) : Bool := decide ((x=l-1 ∧ y=l) ∨ (x=h+1 ∧ y=h))

def num (l h : ℤ) (z : ℕ → State k) (T : ℕ) :=
  ((List.range T).filter (fun s => enters l h (z s).2.1 (z (s+1)).2.1)).length

def Good (l h : ℤ) (z : ℕ → State k) (T : ℕ) (c : Fin P → Fin k) :=
  ∀ t, t < T → enters l h (z t).2.1 (z (t+1)).2.1 = true →
    ∀ b : Fin P, b.val = num l h z t → c b = (z (t+1)).1

def agree (l h : ℤ) (x y : State k) := ∀ i, l ≤ i ∧ i ≤ h → x.2.2 i = y.2.2 i

def matchAt (l h : ℤ) (x y : State k) := x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ agree l h x y

lemma num_succ (l h : ℤ) (z : ℕ → State k) (u : ℕ) :
    num l h z (u+1) = num l h z u + if enters l h (z u).2.1 (z (u+1)).2.1 then 1 else 0 := by
  simp only [num, List.range_succ, List.filter_append, List.length_append]
  cases he : enters l h (z u).2.1 (z (u+1)).2.1 <;> simp [he]

lemma num_mono (l h : ℤ) (z : ℕ → State k) : Monotone (num l h z) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [num_succ]
  omega

lemma good_ext {l h : ℤ} {z : ℕ → State k} {T : ℕ} {c d : Fin P → Fin k}
    (hc : Good l h z T c) (hd : ∀ b : Fin P, b.val < num l h z T → c b = d b) :
    Good l h z T d := by
  intro t ht he b hb
  have hh := num_mono l h z (show t+1 ≤ T from ht)
  rw [num_succ,ite_eq_left he] at hh
  exact (hd b (by omega)).symm.trans (hc t ht he b hb)

lemma mk_code (l h : ℤ) (z : ℕ → State k) (T : ℕ) (hk : 2 ≤ k) :
    ∃ c : Fin P → Fin k, Good l h z T c := by
  classical
  let Q := fun (b : Fin P) (s : ℕ) => s < T ∧
    enters l h (z s).2.1 (z (s+1)).2.1 = true ∧ b.val = num l h z s
  let c := fun b : Fin P => if hh : ∃ s, Q b s then (z (hh.choose+1)).1 else (⟨0,by omega⟩ : Fin k)
  refine ⟨c,?_⟩
  intro t ht hcross b hb
  have he : ∃ s, Q b s := ⟨t,ht,hcross,hb⟩
  unfold c
  rw [dite_eq_left he]
  obtain ⟨_,hc,hn⟩ := he.choose_spec
  have hh : he.choose = t := by
    rcases Nat.lt_trichotomy he.choose t with ht'|ht'|ht'
    · have hh := num_mono l h z (show he.choose + 1 ≤ t from ht')
      rw [num_succ,ite_eq_left hc] at hh
      omega
    · exact ht'
    · have hh := num_mono l h z (show t + 1 ≤ he.choose from ht')
      rw [num_succ,ite_eq_left hcross] at hh
      omega
  rw [hh]

lemma outside_step {M : Machine k} {x y : State k} {l h : ℤ} (hx : stepAt M x = some y)
    (hp : ¬ (l ≤ x.2.1 ∧ x.2.1 ≤ h)) :
    (x.2.1 - 1 ≤ y.2.1 ∧ y.2.1 ≤ x.2.1 + 1) ∧ agree l h x y := by
  unfold stepAt at hx
  dsimp only at hx
  cases hv : (if x.2.2 x.2.1 then (M x.1).2 else (M x.1).1) with
  | none => rw [hv] at hx; contradiction
  | some m =>
    obtain ⟨w,b,q⟩ := m
    rw [hv, Option.map_some] at hx
    obtain rfl := Option.some.inj hx
    constructor
    · dsimp only; split <;> omega
    · intro i hi
      dsimp only
      rw [ite_eq_right (show i ≠ x.2.1 by omega)]

lemma match_stop {M : Machine k} {l h : ℤ} {x y : State k}
    (hp : l ≤ x.2.1 ∧ x.2.1 ≤ h) (he : matchAt l h x y) :
    stepAt M x = none ↔ stepAt M y = none := by
  obtain ⟨hq,hp',ha⟩ := he
  simp only [stepAt, Option.map_eq_none_iff]
  rw [← hp', ← hq, ← ha _ hp]

lemma match_step {l h : ℤ} {M : Machine k} {x y x' y' : State k}
    (hx : stepAt M x = some x') (hy : stepAt M y = some y')
    (hp : l ≤ x.2.1 ∧ x.2.1 ≤ h) (he : matchAt l h x y) : matchAt l h x' y' := by
  obtain ⟨hq,hp',ha⟩ := he
  unfold stepAt at hx hy
  dsimp only at hx hy
  rw [← hp', ← hq, ← ha _ hp] at hy
  cases hv : (if x.2.2 x.2.1 then (M x.1).2 else (M x.1).1) with
  | none => rw [hv] at hx; contradiction
  | some m =>
    obtain ⟨w,b,q⟩ := m
    rw [hv,Option.map_some] at hx hy
    obtain rfl := Option.some.inj hx
    obtain rfl := Option.some.inj hy
    refine ⟨rfl,rfl,?_⟩
    intro i hi
    dsimp only
    rw [ha i hi]

end Tm4



namespace Tm4
variable {k P : ℕ}

lemma next_inside {M : Machine k} {l h : ℤ} (hl : l ≤ h)
    (z : ℕ → State k) {T : ℕ} (hs : valid M z T)
    (hf : l ≤ (z T).2.1 ∧ (z T).2.1 ≤ h)
    (u : ℕ) (hu : u ≤ T) (ho : ¬ (l ≤ (z u).2.1 ∧ (z u).2.1 ≤ h)) :
    ∃ v, u ≤ v ∧ v < T ∧ num l h z v = num l h z u ∧
      enters l h (z v).2.1 (z (v+1)).2.1 = true ∧
      (z (v+1)).2.1 = (if (z u).2.1 < l then l else h) ∧ agree l h (z u) (z (v+1)) := by
  have ht : u < T := by
    by_contra hn
    have : u = T := by omega
    subst u
    contradiction
  obtain ⟨hm,ha⟩ := outside_step (hs.1 u ht) ho
  by_cases hp : l ≤ (z (u+1)).2.1 ∧ (z (u+1)).2.1 ≤ h
  · refine ⟨u,le_rfl,ht,rfl,?_,?_,ha⟩
    · simp only [enters,decide_eq_true_eq]
      omega
    · split <;> omega
  · obtain ⟨v,hv,hvT,hn,hc,hpos,ha'⟩ := next_inside hl z hs hf (u+1) ht hp
    refine ⟨v,by omega,hvT,?_,hc,?_,?_⟩
    · have hh : ¬enters l h (z u).2.1 (z (u+1)).2.1 = true := by
        simp only [enters,decide_eq_true_eq]
        omega
      rw [hn,num_succ,ite_eq_right hh,Nat.add_zero]
    · rw [hpos]
      split <;> split <;> omega
    · exact fun i hi => (ha i hi).trans (ha' i hi)
termination_by T - u
decreasing_by omega

lemma num_inside {z : ℕ → State k} {u : ℕ} {l h : ℤ}
    (hi : l ≤ (z u).2.1 ∧ (z u).2.1 ≤ h) :
    num l h z (u+1) = num l h z u := by
  have hh : ¬enters l h (z u).2.1 (z (u+1)).2.1 = true := by
    simp only [enters,decide_eq_true_eq]
    omega
  rw [num_succ,ite_eq_right hh,Nat.add_zero]

end Tm4



namespace Tm4

lemma simulation {k P : ℕ} (M : Machine k) (l h : ℤ) (hl : l ≤ 0 ∧ 0 ≤ h)
    (z w : ℕ → State k) (S T : ℕ) (c : Fin P → Fin k) (hz : valid M z S) (hw : valid M w T)
    (hq : (z 0).1 = (w 0).1) (hx : (z 0).2.1 = 0) (hy : (w 0).2.1 = 0)
    (hf : l ≤ (z S).2.1 ∧ (z S).2.1 ≤ h) (hg : l ≤ (w T).2.1 ∧ (w T).2.1 ≤ h)
    (ha : ∀ x, l ≤ x ∧ x ≤ h → (z 0).2.2 x = (w 0).2.2 x)
    (hp : num l h z S ≤ P) (_hr : num l h w T ≤ P)
    (hc : Good l h z S c) (hd : Good l h w T c) :
    ∀ x, l ≤ x ∧ x ≤ h → (z S).2.2 x = (w T).2.2 x := by
  have aux (b s t : ℕ) (hb : S ≤ s + b) (hi : s ≤ S) (hj : t ≤ T)
      (hn : num l h z s = num l h w t)
      (hin : l ≤ (z s).2.1 ∧ (z s).2.1 ≤ h) (he : matchAt l h (z s) (w t)) :
      agree l h (z S) (w T) := by
    induction b generalizing s t with
    | zero =>
      have heq : s = S := by omega
      subst s
      have ht : t = T := by
        by_contra hne
        have hstop := (match_stop hin he).mp hz.2
        rw [hw.1 _ (by omega)] at hstop
        contradiction
      subst t
      exact he.2.2
    | succ b ih =>
      by_cases hs : s = S
      · subst s
        have ht : t = T := by
          by_contra hne
          have hstop := (match_stop hin he).mp hz.2
          rw [hw.1 _ (by omega)] at hstop
          contradiction
        subst t
        exact he.2.2
      have hs' : s < S := by omega
      have ht' : t < T := by
        by_contra hne
        have ht : t = T := by omega
        subst t
        have hstop := (match_stop hin he).mpr hw.2
        rw [hz.1 _ hs'] at hstop
        contradiction
      have hin' : l ≤ (w t).2.1 ∧ (w t).2.1 ≤ h := by rw [← he.2.1]; exact hin
      have he' := match_step (hz.1 s hs') (hw.1 t ht') hin he
      have hn' : num l h z (s+1) = num l h w (t+1) := by
        rw [num_inside hin,num_inside hin',hn]
      by_cases hinz : l ≤ (z (s+1)).2.1 ∧ (z (s+1)).2.1 ≤ h
      · exact ih (s+1) (t+1) (by omega) hs' ht' hn' hinz he'
      have hinw : ¬(l ≤ (w (t+1)).2.1 ∧ (w (t+1)).2.1 ≤ h) := by
        rw [← he'.2.1]
        exact hinz
      obtain ⟨u,hsu,hu,hnu,hue,hux,hua⟩ :=
        next_inside (hl.1.trans hl.2) z hz hf (s+1) hs' hinz
      obtain ⟨v,htv,hv,hnv,hve,hvx,hva⟩ :=
        next_inside (hl.1.trans hl.2) w hw hg (t+1) ht' hinw
      have hnvw : num l h z u = num l h w v := hnu.trans (hn'.trans hnv.symm)
      have hnP := (num_mono l h z (show u+1 ≤ S from hu)).trans hp
      rw [num_succ,ite_eq_left hue] at hnP
      let a : Fin P := ⟨num l h z u,hnP⟩
      have hq' : (z (u+1)).1 = (w (v+1)).1 :=
        (hc u hu hue a rfl).symm.trans (hd v hv hve a hnvw)
      refine ih (u+1) (v+1) (by omega) hu hv ?_ ?_ ⟨hq',?_,?_⟩
      · rw [num_succ,num_succ,ite_eq_left hue,ite_eq_left hve,hnvw]
      · rw [hux]; split <;> omega
      · rw [hux,hvx,he'.2.1]
      · exact fun x h => (hua x h).symm.trans ((he'.2.2 x h).trans (hva x h))
  exact aux S 0 0 (by omega) (Nat.zero_le _) (Nat.zero_le _) rfl (by rw [hx]; exact hl)
    ⟨hq,hx.trans hy.symm,ha⟩

end Tm4


namespace Tm4
open Finset

lemma codec {n k P u : ℕ} (cost : Fin n → ℕ)
    (G : Fin n → (Fin P → Fin k) → Prop)
    (hex : ∀ i, ∃ c, G i c)
    (hext : ∀ i c d, G i c → (∀ b : Fin P, b.val < cost i → c b = d b) → G i d)
    (hgroup : ∀ i, ∃ group : List (Fin n), group.length ≤ u ∧
      ∀ l, (∃ c, G i c ∧ G l c) → l ∈ group) :
    ∑ i, k^(P-cost i) ≤ u * k^P := by
  classical
  let W := Fin P → Fin k
  let rows := fun i => (univ : Finset W).filter (G i)
  have hrow (i : Fin n) : k^(P-cost i) ≤ (rows i).card := by
    obtain ⟨c,hc⟩ := hex i
    let W' := Fin (P - cost i) → Fin k
    let ins (x : W') : W := fun b =>
      if h : b.val < cost i then c b else x ⟨b.val-cost i, by omega⟩
    have hin (x : W') : ins x ∈ rows i := by
      exact mem_filter.mpr ⟨mem_univ _, hext i c (ins x) hc (fun b hb => by
        simp only [ins, dite_eq_left hb])⟩
    have hf : Function.Injective ins := by
      intro x y h
      funext a
      let b : Fin P := ⟨a.val + cost i, by omega⟩
      have he := congrFun h b
      have hn : ¬ b.val < cost i := by dsimp [b]; omega
      dsimp only [ins] at he
      rw [dite_eq_right hn, dite_eq_right hn] at he
      have hb : (⟨b.val-cost i, by omega⟩ : Fin (P-cost i)) = a := by
        apply Fin.ext
        dsimp [b]
        omega
      simpa only [hb] using he
    have hlt := Finset.card_le_card_of_injOn ins (s := univ) (t := rows i)
      (fun x _ => hin x) hf.injOn
    simpa [W'] using hlt
  have hcol (c : W) : #{i | G i c} ≤ u := by
    by_cases h : ∃ i, G i c
    · obtain ⟨i,hi⟩ := h
      obtain ⟨g,hg,hc⟩ := hgroup i
      have hsub : univ.filter (fun j => G j c) ⊆ g.toFinset := by
        intro j hj
        exact List.mem_toFinset.mpr (hc j ⟨c,hi,(mem_filter.mp hj).2⟩)
      exact (card_le_card hsub).trans ((List.toFinset_card_le _).trans hg)
    · push Not at h
      simp [h]
  calc
    _ ≤ ∑ i, (rows i).card := sum_le_sum fun i _ => hrow i
    _ = ∑ i, ∑ c : W, if G i c then (1:ℕ) else 0 := by
      simp [rows]
    _ = ∑ c : W, ∑ i, if G i c then (1:ℕ) else 0 := sum_comm
    _ ≤ ∑ _ : W, u := by
      refine sum_le_sum fun c _ => ?_
      simpa only [← sum_filter, sum_const, smul_eq_mul, mul_one] using hcol c
    _ = _ := by simp [W, mul_comm]

end Tm4


namespace Tm4

lemma aggregate {n m k P : ℕ} (cost : Fin n → Fin m → ℕ) (u : Fin m → ℕ)
    (hk : 2 ≤ k) (hs : ∀ i, ∑ j, cost i j ≤ P)
    (hw : ∀ j, ∑ i, k^(P-cost i j) ≤ u j * k^P) :
    n ^ m ≤ (List.ofFn u).prod * k ^ P := by
  rw [Fin.prod_ofFn]
  have hk' : 0 < k := by omega
  by_cases hn : n = 0
  · subst n
    cases m with
    | zero => simpa using (Nat.one_le_pow P k hk')
    | succ m => simp
  have amgm (z : Fin n → ℕ) : (∏ i, z i) * n ^ n ≤ (∑ i, z i) ^ n := by
    have hr : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hh := Real.geom_mean_le_arith_mean Finset.univ
      (fun _ : Fin n => (1 : ℝ)) (fun i => (z i : ℝ))
      (by intros; norm_num) (by simpa using hr) (by intros; positivity)
    simp only [Real.rpow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, one_mul] at hh
    have hh' := pow_le_pow_left₀ (by positivity) ((le_div_iff₀ hr).mp hh) n
    rw [mul_pow, Real.rpow_inv_natCast_pow (by positivity) hn] at hh'
    exact_mod_cast hh'
  have hc (i : Fin n) (j : Fin m) : cost i j ≤ P :=
    (Finset.single_le_sum (f := cost i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (hs i)
  have hcol (j : Fin m) : n^n ≤ (u j)^n * ∏ i, k^(cost i j) := by
    have hh := (amgm (fun i => k^(P-cost i j))).trans
      (Nat.pow_le_pow_left (hw j) n)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (k^P)^n by positivity)
    have he : (k^P)^n = (∏ i, k^(P-cost i j)) * ∏ i, k^(cost i j) := by
      rw [← Finset.prod_mul_distrib]
      simp only [← pow_add, Nat.sub_add_cancel (hc _ j), Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    calc
      (k^P)^n * n^n = ((∏ i, k^(P-cost i j)) * n^n) * ∏ i, k^(cost i j) := by
        rw [he, mul_right_comm]
      _ ≤ (u j * k^P)^n * ∏ i, k^(cost i j) := Nat.mul_le_mul_right _ hh
      _ = _ := by rw [mul_pow]; ac_rfl
  have all := Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => Nat.zero_le _)
    (fun j _ => hcol j)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_mul_distrib,
    Finset.prod_pow, Finset.prod_comm] at all
  apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) hn).mp
  rw [mul_pow, ← pow_mul, mul_comm m n, pow_mul]
  refine all.trans (Nat.mul_le_mul_left _ ?_)
  calc
    (∏ i, ∏ j, k ^ cost i j) ≤ ∏ _i : Fin n, k^P := by
      apply Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
      intro i _
      rw [Finset.prod_pow_eq_pow_sum]
      exact Nat.pow_le_pow_right hk' (hs i)
    _ = _ := by simp

end Tm4


namespace Tm4
open Finset

def hits {m : ℕ} (lo hi : Fin m → ℤ) (x y : ℤ) :=
  (List.finRange m).filter (fun j =>
    decide ((x = lo j - 1 ∧ y = lo j) ∨ (x = hi j + 1 ∧ y = hi j)))

def count4 (l h : ℤ) (x : ℕ → ℤ) (T : ℕ) :=
  ((List.range T).filter (fun t =>
    decide ((x t = l - 1 ∧ x (t+1) = l) ∨ (x t = h + 1 ∧ x (t+1) = h)))).length

private lemma count_eq_sum4 {α : Type*} [DecidableEq α]
    (s : List α) (hs : s.Nodup) (p : α → Bool) :
    (s.filter p).length = ∑ a ∈ s.toFinset, if p a then 1 else 0 := by
  rw [← List.toFinset_card_of_nodup (hs.filter p), List.toFinset_filter, ← sum_filter]
  simp

lemma cost_bound {m L R : ℕ} (lo hi : Fin m → ℤ) (x : ℕ → ℤ) (T : ℕ)
    (hL : ∀ s t, (hits lo hi s t).length ≤ L)
    (hR : ((List.range T).filter (fun t =>
      !(hits lo hi (x t) (x (t+1))).isEmpty)).length ≤ R) :
    ∑ j : Fin m, count4 (lo j) (hi j) x T ≤ L*R := by
  let H := fun t => hits lo hi (x t) (x (t+1))
  have eq : ∑ j : Fin m, count4 (lo j) (hi j) x T =
      ∑ t ∈ (List.range T).toFinset, (H t).length := by
    simp only [count4, H, hits, count_eq_sum4 _ List.nodup_range,
      count_eq_sum4 _ (List.nodup_finRange _), List.toFinset_finRange]
    exact sum_comm
  rw [count_eq_sum4 _ List.nodup_range] at hR
  rw [eq]
  refine le_trans ?_ (Nat.mul_le_mul_left L hR)
  rw [mul_sum]
  apply sum_le_sum
  intro t _
  change (H t).length ≤ L * (if !(H t).isEmpty then 1 else 0)
  have h : (H t).length ≤ L := hL _ _
  cases he : H t with
  | nil => simp
  | cons a s => simp [he] at h ⊢; exact h

end Tm4

open Tm4

theorem Conjectures.Goldbach.TmOverlappingIntervalEntryBudget : (by
  exact
    let Config := fun k : ℕ => Fin k × (ℤ → Bool)
    let Move := fun k : ℕ => Bool × Bool × Fin k
    let Row := fun k : ℕ => Option (Move k) × Option (Move k)
    let Machine := fun k : ℕ => Fin k → Row k
    ∀ (k : ℕ) (M : Machine k),
      let State := Fin k × ℤ × (ℤ → Bool)
      let stepAt := fun c : State =>
        let x := c.2.1
        let f := c.2.2
        let row := M c.1
        ((if f x then row.2 else row.1)).map fun (w, right, q) =>
          (q, x + (if right then (1 : ℤ) else -1),
            fun i : ℤ => if i = x then w else f i)
      let valid := fun (z : ℕ → State) (T : ℕ) =>
        (∀ t : ℕ, t < T → stepAt (z t) = some (z (t + 1))) ∧
        stepAt (z T) = none
      ∀ (n m R L : ℕ) (a : Fin n → ℕ → State) (T : Fin n → ℕ)
        (lo hi : Fin m → ℤ) (u : Fin m → ℕ),
        let inside := fun (j : Fin m) (x : ℤ) => lo j ≤ x ∧ x ≤ hi j
        let hits := fun (x y : ℤ) => (List.finRange m).filter (fun j =>
          decide ((x = lo j - 1 ∧ y = lo j) ∨ (x = hi j + 1 ∧ y = hi j)))
        2 ≤ k → 0 < m →
        (∀ j, lo j ≤ 0 ∧ 0 ≤ hi j) →
        (∀ i, valid (a i) (T i)) →
        (∀ i l, (a i 0).1 = (a l 0).1) →
        (∀ i, (a i 0).2.1 = 0) →
        (∀ i j, inside j (a i (T i)).2.1) →
        (∀ i l j x, inside j x → (a i 0).2.2 x = (a l 0).2.2 x) →
        (∀ j i, ∃ group : List (Fin n), group.length ≤ u j ∧
          ∀ l, (∀ x, inside j x → (a i (T i)).2.2 x = (a l (T l)).2.2 x) → l ∈ group) →
        (∀ x y, (hits x y).length ≤ L) →
        (∀ i, ((List.range (T i)).filter (fun t =>
          !(hits (a i t).2.1 (a i (t + 1)).2.1).isEmpty)).length ≤ R) →
        n ^ m ≤ (List.ofFn u).prod * k ^ (L * R)) := by
  intro _ _ _ _ k M _ _ _ n m R L a T lo hi u _ _ hk _ hz hv hq hx ht ha hg hL hR
  let cost : Fin n → Fin m → ℕ := fun i j => num (lo j) (hi j) (a i) (T i)
  have hs (i : Fin n) : ∑ j, cost i j ≤ L * R :=
    cost_bound lo hi (fun t => (a i t).2.1) (T i) hL (hR i)
  have hl (i : Fin n) (j : Fin m) : cost i j ≤ L * R :=
    (Finset.single_le_sum (f := cost i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (hs i)
  refine aggregate cost u hk hs ?_
  intro j
  refine codec (fun i => cost i j) (fun i c => Good (lo j) (hi j) (a i) (T i) c)
    (fun i => mk_code _ _ _ _ hk) (fun i c d hc hd => good_ext hc hd) ?_
  intro i
  obtain ⟨g, hlen, hmem⟩ := hg j i
  refine ⟨g, hlen, ?_⟩
  rintro l ⟨c,hi',hl'⟩
  exact hmem l (simulation M (lo j) (hi j) (hz j) (a i) (a l) (T i) (T l) c
    (hv i) (hv l) (hq i l) (hx i) (hx l) (ht i j) (ht l j) (ha i l j) (hl i j) (hl l j) hi' hl')
