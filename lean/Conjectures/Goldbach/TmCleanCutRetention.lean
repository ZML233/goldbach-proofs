import Mathlib.NumberTheory.LSeries.PrimesInAP

namespace CleanTrace

private abbrev Cfg (k : ℕ) := Fin k × ℤ × (ℤ → Bool)
private abbrev Table (k : ℕ) := Fin k → Bool → Option (Bool × Bool × Fin k)
variable {k : ℕ} {T : Table k} {g : ℤ → Bool} {b n m i j x y d t H K : ℕ}
  {w v : ℕ → Cfg k}

private def tick (T : Table k) (z : Cfg k) : Option (Cfg k) :=
  (T z.1 (z.2.2 z.2.1)).map fun (a,r,s) =>
    (s,z.2.1 + (if r then 1 else -1 : ℤ), fun i => if i = z.2.1 then a else z.2.2 i)

private def ray (g : ℤ → Bool) (n : ℕ) (i : ℤ) : Bool :=
  if i < 0 then g i else decide (i < n)

private structure Run (T : Table k) (b H : ℕ) (w : ℕ → Cfg k) : Prop where
  last : (w H).2.1 = -(b : ℤ)
  steps : ∀ i < H, -(b : ℤ) < (w i).2.1 ∧ tick T (w i) = some (w (i+1))

private structure Cut (w : ℕ → Cfg k) (H x i : ℕ) : Prop where
  bound : i ≤ H
  pos : (w i).2.1 = x
  earlier : ∀ u < i, (x : ℤ) < (w u).2.1
  blank : ∀ l : ℤ, (x : ℤ) < l → (w i).2.2 l = false

private lemma move (hw : Run T b H w) (hi : i < H) :
    ((w (i+1)).2.1 = (w i).2.1 + 1 ∨ (w (i+1)).2.1 = (w i).2.1 - 1) ∧
    ∀ l, l ≠ (w i).2.1 → (w (i+1)).2.2 l = (w i).2.2 l := by
  have he := (hw.steps i hi).2
  unfold tick at he
  obtain ⟨⟨a,r,s⟩,_,hs⟩ := Option.map_eq_some_iff.mp he
  rw [← hs]
  exact ⟨by cases r <;> simp [sub_eq_add_neg], fun _ hl => ite_eq_right hl⟩

private lemma sameEnd (hw : Run T b H w) (hv : Run T b K v)
    (hi : i ≤ H) (hj : j ≤ K) (eq : w i = v j) : w H = v K := by
  induction hi using Nat.decreasingInduction generalizing j with
  | self =>
    have : j = K := by
      by_contra hn
      have h := (hv.steps j (by omega)).1
      rw [← eq, hw.last] at h
      omega
    exact eq.trans (congrArg v this)
  | of_succ i hi ih =>
    have hj' : j < K := by
      by_contra hn
      have h := (hw.steps i hi).1
      rw [eq, show j = K by omega, hv.last] at h
      omega
    apply ih hj'
    have h := (hw.steps i hi).2
    rw [eq, (hv.steps j hj').2] at h
    exact (Option.some.inj h).symm

-- Translate only the part strictly to the right of the cut.
private structure MatchAt (g : ℤ → Bool) (x d : ℕ) (c z : Cfg k) : Prop where
  state : z.1 = c.1
  pos : z.2.1 = c.2.1 + d
  right : ∀ l : ℤ, (x : ℤ) < l → z.2.2 (l+d) = c.2.2 l
  left : ∀ l : ℤ, l ≤ (x : ℤ) + d → z.2.2 l = if l < 0 then g l else true

private lemma shiftStep {c z c' z' : Cfg k}
    (he : MatchAt g x d c z) (hc : (x : ℤ) < c.2.1)
    (h1 : tick T c = some c') (h2 : tick T z = some z') :
    MatchAt g x d c' z' := by
  unfold tick at h1 h2
  rw [he.state, he.pos, he.right _ hc] at h2
  obtain ⟨⟨a,r,s⟩,hr,hs⟩ := Option.map_eq_some_iff.mp h1
  rw [hr, Option.map_some, Option.some.injEq] at h2
  rw [← hs, ← h2]
  constructor
  · rfl
  · dsimp only
    omega
  · intro l hl
    dsimp only
    simp only [add_left_inj, he.right l hl]
  · intro l hl
    dsimp only
    rw [ite_eq_right (by omega), he.left l hl]

private def cleanCfg (g : ℤ → Bool) (s : Fin k) (x : ℕ) : Cfg k :=
  (s,x,fun l => if l < 0 then g l else decide (l ≤ x))

private lemma simulate (hw : Run T b H w) (hv : Run T b K v)
    (cut : Cut w H x j) (hi : i ≤ j) (ht : t ≤ K) (he : MatchAt g x d (w i) (v t)) :
    ∃ u ≤ K, v u = cleanCfg g (w j).1 (x+d) := by
  have aux (a : ℕ) (ha : i ≤ a) (hb : a ≤ j) :
      ∃ u ≤ K, MatchAt g x d (w a) (v u) := by
    induction a, ha using Nat.le_induction with
    | base => exact ⟨t,ht,he⟩
    | succ a ha ih =>
      obtain ⟨u,hu,hm⟩ := ih (by omega)
      have hp := cut.earlier a hb
      have hlt : u < K := by
        have h := hm.pos
        by_contra hn
        rw [show u = K by omega, hv.last] at h
        omega
      exact ⟨u+1,hlt,shiftStep hm hp (hw.steps a (lt_of_lt_of_le hb cut.bound)).2
        (hv.steps u hlt).2⟩
  obtain ⟨u,hu,hm⟩ := aux j hi le_rfl
  refine ⟨u,hu,Prod.ext hm.state (Prod.ext ?_ ?_)⟩
  · simp [cleanCfg,hm.pos,cut.pos]
  · funext l
    dsimp only [cleanCfg]
    by_cases hl : l ≤ (x : ℤ) + d
    · rw [hm.left l hl, Nat.cast_add, decide_eq_true hl]
    · have hr := hm.right (l-d) (by omega)
      rw [sub_add_cancel, cut.blank _ (by omega)] at hr
      rw [hr, ite_eq_right (by omega), decide_eq_false (by omega)]

private lemma cutEq (hw : Run T b H w) (cut : Cut w H x i)
    (h0 : (w 0).2.2 = ray g n) (hx : x < n) :
    w i = cleanCfg g (w i).1 x := by
  refine Prod.ext rfl (Prod.ext cut.pos ?_)
  funext l
  dsimp only [cleanCfg]
  by_cases hl : l ≤ x
  · have keep (u : ℕ) (hu : u ≤ i) : (w u).2.2 l = ray g n l := by
      induction u with
      | zero => rw [h0]
      | succ u ih =>
        have hp := cut.earlier u hu
        rw [(move hw (lt_of_lt_of_le hu cut.bound)).2 l (by omega), ih (by omega)]
    rw [keep i le_rfl, decide_eq_true hl]
    unfold ray
    rw [decide_eq_true (show l < (n : ℤ) by omega)]
  · rw [cut.blank l (by omega), ite_eq_right (by omega), decide_eq_false hl]

private lemma collide {e : Fin k} {a : ℕ}
    (hw : Run T b H w) (hv : Run T b K v)
    (w0 : w 0 = (e,(n:ℤ)+a,ray g n)) (v0 : v 0 = (e,(m:ℤ)+a,ray g m))
    (cx : Cut w H x i) (cy : Cut w H y j) (xy : x < y) (yn : y < n)
    (eq : (w i).1 = (w j).1) (hm : n ≤ m) (hd : y-x ∣ m-n) :
    w H = v K := by
  have hx := cutEq hw cx (show (w 0).2.2 = ray g n by rw [w0]) (by omega)
  have hy := cutEq hw cy (show (w 0).2.2 = ray g n by rw [w0]) yn
  have ji : j ≤ i := by
    by_contra hn
    have h := cy.earlier i (by omega)
    rw [cx.pos] at h
    omega
  have st : MatchAt g x (m-n) (w 0) (v 0) := by
    rw [w0,v0]
    constructor
    · rfl
    · dsimp only
      omega
    · intro l hl
      dsimp only [ray]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), decide_eq_decide]
      omega
    · intro l hl
      dsimp only [ray]
      rw [decide_eq_true (show l < (m : ℤ) by omega)]
  have base := simulate hw hv cx (Nat.zero_le i) (Nat.zero_le K) st
  have reduce (q : ℕ) (hq : ∃ u ≤ K, v u = cleanCfg g (w i).1 (x+(y-x)*q)) :
      ∃ u ≤ K, v u = w i := by
    induction q with
    | zero => simpa only [Nat.mul_zero, Nat.add_zero, ← hx] using hq
    | succ q ih =>
      obtain ⟨u,hu,he⟩ := hq
      let D := (y-x)*q
      have hy' : x+(y-x)*(q+1) = y+D := by unfold D; rw [Nat.mul_succ]; omega
      rw [hy',eq] at he
      apply ih
      apply simulate hw hv cx ji hu (d := D)
      rw [he]
      constructor
      · rfl
      · dsimp only [cleanCfg]
        rw [cy.pos, Nat.cast_add]
      · intro l hl
        have hc := congrArg (fun z : Cfg k => z.2.2 l) hy
        dsimp only [cleanCfg] at hc ⊢
        rw [hc, ite_eq_right (by omega), ite_eq_right (by omega), decide_eq_decide]
        omega
      · intro l hl
        dsimp only [cleanCfg]
        rw [decide_eq_true (show l ≤ ((y+D:ℕ) : ℤ) by omega)]
  obtain ⟨q,hq⟩ := hd
  rw [hq] at base
  obtain ⟨u,hu,he⟩ := reduce q base
  exact sameEnd hw hv cx.bound hu he.symm

private def rights (w : ℕ → Cfg k) (H : ℕ) :=
  (Finset.range H).filter fun i => (w (i+1)).2.1 = (w i).2.1 + 1

private lemma elapsed (hw : Run T b H w) (t : ℕ) (ht : t ≤ H) :
    (w t).2.1 + t = (w 0).2.1 + 2 * ((rights w t).card : ℤ) := by
  induction t with
  | zero => simp [rights]
  | succ t ih =>
    specialize ih (by omega)
    have h := (move hw ht).1
    unfold rights at *
    rw [Finset.range_add_one, Finset.filter_insert]
    split
    · rw [Finset.card_insert_of_notMem (by simp)]
      omega
    · omega

private lemma crossing (hw : Run T b H w) (hs : (x : ℤ) < (w 0).2.1)
    (hf : ∀ l : ℤ, (x : ℤ) < l → (w H).2.2 l = false) :
    (∃ i, Cut w H x i) ∨ x ∈ (rights w H).image (fun u => (w u).2.1.toNat) := by
  classical
  have ex : ∃ i, (w i).2.1 ≤ (x : ℤ) := ⟨H, by rw [hw.last]; omega⟩
  let i := Nat.find ex
  have hi : i ≤ H := Nat.find_min' ex (by rw [hw.last]; omega)
  have hle : (w i).2.1 ≤ (x : ℤ) := Nat.find_spec ex
  have early (u : ℕ) (hu : u < i) : (x : ℤ) < (w u).2.1 :=
    lt_of_not_ge (Nat.find_min ex hu)
  have hp : (w i).2.1 = x := by
    have h0 : i ≠ 0 := by intro h; rw [h] at hle; omega
    have h := early (i-1) (by omega)
    have hm := (move hw (show i-1 < H by omega)).1
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at hm
    omega
  by_cases hit : x ∈ (rights w H).image (fun u => (w u).2.1.toNat)
  · exact Or.inr hit
  left
  refine ⟨i,hi,hp,early,?_⟩
  intro l hl
  have keep (u : ℕ) (hu : i ≤ u) (ht : u ≤ H) :
      (w u).2.1 ≤ (x : ℤ) ∧ (w u).2.2 l = (w i).2.2 l := by
    induction u, hu using Nat.le_induction with
    | base => exact ⟨hle,rfl⟩
    | succ u hu ih =>
      obtain ⟨hpos,hcell⟩ := ih (by omega)
      obtain ⟨hm,he⟩ := move hw ht
      refine ⟨?_, (he l (by omega)).trans hcell⟩
      by_contra hn
      apply hit
      refine Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht,?_⟩,?_⟩ <;>
        omega
  exact (keep H hi le_rfl).2.symm.trans (hf l hl)


end CleanTrace


open CleanTrace

theorem Conjectures.Goldbach.TmCleanCutRetention : (by
  classical
  exact
    ∀ (k : ℕ) (T : Fin k → Bool → Option (Bool × Bool × Fin k))
      (e : Fin k) (g : ℤ → Bool) (a b : ℕ),
    let Z := Fin k × ℤ × (ℤ → Bool)
    let tick := fun z : Z =>
      (T z.1 (z.2.2 z.2.1)).map fun (v,r,s) =>
        (s,z.2.1 + (if r then 1 else -1 : ℤ), fun i => if i = z.2.1 then v else z.2.2 i)
    let ray := fun n : ℕ => fun i : ℤ => if i < 0 then g i else decide (i < n)
    let start := fun n : ℕ => ((e,(n:ℤ)+a,ray n) : Z)
    ∀ (h : ℕ → ℕ) (w : ℕ → ℕ → Z),
    (∀ n : ℕ, Nat.Prime n → 5 ≤ n →
      w n 0 = start n ∧ (w n (h n)).2.1 = -(b:ℤ) ∧
        ∀ i < h n, -(b:ℤ) < (w n i).2.1 ∧ tick (w n i) = some (w n (i+1))) →
    (∀ n m : ℕ, Nat.Prime n → 5 ≤ n → Nat.Prime m → 5 ≤ m →
      w n (h n) = w m (h m) → n=m) →
    ∀ n : ℕ, Nat.Prime n → 5 ≤ n →
    let clean := fun j : ℕ => ∃ i ≤ h n,
      (w n i).2.1 = j ∧ (∀ u < i, (j:ℤ) < (w n u).2.1) ∧
        ∀ x : ℤ, (j:ℤ) < x → (w n i).2.2 x = false
    ((Finset.range n).filter clean).card ≤ k ∧
    ∀ r : ℕ, (∀ x : ℤ, (r:ℤ) < x → (w n (h n)).2.2 x = false) →
      n+a+b+2*(n-r-k) ≤ h n) := by
  classical
  intro k T e g a b Z tick ray start h w runs inject n pn hn clean
  have hw : Run T b (h n) (w n) := ⟨(runs n pn hn).2.1, (runs n pn hn).2.2⟩
  have w0 := (runs n pn hn).1
  let time := fun x => if p : clean x then Classical.choose p else 0
  have spec (x : ℕ) (hx : clean x) : Cut (w n) (h n) x (time x) := by
    unfold time
    rw [dite_eq_left hx]
    obtain ⟨hi,hp,he,hb⟩ := Classical.choose_spec hx
    exact ⟨hi,hp,he,hb⟩
  let S := (Finset.range n).filter clean
  let state := fun x => (w n (time x)).1
  have distinct (x y : ℕ) (hx : x ∈ S) (hy : y ∈ S) (hxy : x < y) : state x ≠ state y := by
    intro eq
    have yn := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
    have hc : n.Coprime (y-x) := pn.coprime_iff_not_dvd.mpr (fun hd =>
      (by have := Nat.le_of_dvd (by omega : 0 < y-x) hd; omega))
    obtain ⟨m,hm,pm,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq n (by omega) hc
    have hm5 : 5 ≤ m := by omega
    obtain ⟨v0,vf,vs⟩ := runs m pm hm5
    have hv : Run T b (h m) (w m) := ⟨vf,vs⟩
    have eqend := collide (g := g) (a := a) (e := e) (n := n) (m := m) hw hv w0 v0
      (spec x (Finset.mem_filter.mp hx).2) (spec y (Finset.mem_filter.mp hy).2)
      hxy yn eq hm.le ((Nat.modEq_iff_dvd' hm.le).mp hmod.symm)
    exact hm.ne (inject n m pn hn pm hm5 eqend)
  have bound : S.card ≤ k := by
    have hinj : Set.InjOn state (↑S : Set ℕ) := by
      intro x hx y hy he
      rcases lt_trichotomy x y with hlt|heq|hgt
      · exact (distinct x y hx hy hlt he).elim
      · exact heq
      · exact (distinct y x hy hx hgt he.symm).elim
    simpa using Finset.card_le_card_of_injOn (t := Finset.univ) state
      (fun _ _ => Finset.mem_univ _) hinj
  refine ⟨bound,?_⟩
  intro r hr
  let R := rights (w n) (h n)
  let cells := R.image (fun u => (w n u).2.1.toNat)
  have hs : (w n 0).2.1 = (n : ℤ) + a := by rw [w0]
  have cover : Finset.Ico r n ⊆ S ∪ cells := by
    intro x hx
    obtain ⟨rx,xn⟩ := Finset.mem_Ico.mp hx
    rcases crossing hw (show (x : ℤ) < (w n 0).2.1 by omega)
        (fun l hl => hr l (by omega)) with ⟨i,cut⟩|hit
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr xn, i, cut.bound, cut.pos, cut.earlier, cut.blank⟩)
    · exact Finset.mem_union_right _ hit
  have count := (Finset.card_le_card cover).trans (Finset.card_union_le S cells)
  rw [Nat.card_Ico] at count
  have hc : cells.card ≤ R.card := Finset.card_image_le
  have ht := elapsed hw (h n) le_rfl
  rw [hw.last, hs] at ht
  change -(b : ℤ) + h n = _ + 2 * (R.card : ℤ) at ht
  omega
