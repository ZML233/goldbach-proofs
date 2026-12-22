import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

namespace CubicWitness

variable {A : Type}

abbrev Trans (A : Type) := A → Bool → Bool → A → Prop

def Path (E : Trans A) (u : A) (x : List Bool) (z : ℕ → A) (b : ℕ → Bool) : Prop :=
  z 0 = u ∧ ∀ i, (h : i < x.length) → E (z i) x[i] (b i) (z (i+1))

structure Run (E : Trans A) (u : A) (x : List Bool) where
  z : ℕ → A
  b : ℕ → Bool
  valid : Path E u x z b

def Cost (b : ℕ → Bool) (n : ℕ) : ℕ := ((List.range n).filter b).length

theorem cost_add (b : ℕ → Bool) (m n : ℕ) :
    Cost b (m+n) = Cost b m + Cost (fun i => b (m+i)) n := by
  simp [Cost, List.range_add, List.filter_map, Function.comp_def]

theorem cost_succ (b : ℕ → Bool) (n : ℕ) :
    Cost b (n+1) = Cost b n + (if b n then 1 else 0) := by
  rw [cost_add]
  cases h : b n <;> simp [Cost, h]

theorem cost_congr (b c : ℕ → Bool) (n : ℕ) (h : ∀ i < n, b i = c i) :
    Cost b n = Cost c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cost_succ, cost_succ, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem cost_le (b : ℕ → Bool) (n : ℕ) : Cost b n ≤ n := by
  calc
    Cost b n ≤ (List.range n).length := List.length_filter_le _ _
    _ = n := List.length_range

theorem cost_not_add (b : ℕ → Bool) (n : ℕ) :
    Cost (fun i => ! b i) n + Cost b n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cost_succ, cost_succ]
    cases h : b n <;> simp <;> omega

namespace Run

variable {E : Trans A} {u v : A} {x y : List Bool}

def take (R : Run E u x) (j : ℕ) : Run E u (x.take j) where
  z := R.z
  b := R.b
  valid := by
    refine ⟨R.valid.1,?_⟩
    intro i hi
    rw [List.getElem_take]
    exact R.valid.2 i (by simp only [List.length_take] at hi; omega)

def drop (R : Run E u x) (j : ℕ) : Run E (R.z j) (x.drop j) where
  z i := R.z (j+i)
  b i := R.b (j+i)
  valid := by
    refine ⟨by simp,?_⟩
    intro i hi
    have h : j+i < x.length := by simp only [List.length_drop] at hi; omega
    simpa [List.getElem_drop, Nat.add_assoc] using R.valid.2 (j+i) h

def append (R : Run E u x) (S : Run E v y) (link : R.z x.length = S.z 0) : Run E u (x++y) where
  z i := if i ≤ x.length then R.z i else S.z (i-x.length)
  b i := if i < x.length then R.b i else S.b (i-x.length)
  valid := by
    refine ⟨by simpa using R.valid.1,?_⟩
    intro i hi
    by_cases h : i < x.length
    · simp only [ite_eq_left (Nat.le_of_lt h), ite_eq_left h, ite_eq_left (Nat.succ_le_of_lt h),
        List.getElem_append_left h]
      exact R.valid.2 i h
    · have hi' : i-x.length < y.length := by simp only [List.length_append] at hi; omega
      rw [List.getElem_append_right (by omega)]
      simp only [ite_eq_right h, ite_eq_right (show ¬ i+1 ≤ x.length by omega)]
      have hh : i+1-x.length = (i-x.length)+1 := by omega
      rw [hh]
      by_cases heq : i = x.length
      · simp only [heq, ite_eq_left (Nat.le_refl _), Nat.sub_self]
        rw [link]
        exact S.valid.2 0 (by omega)
      · rw [ite_eq_right (by omega)]
        exact S.valid.2 _ hi'

theorem append_z_right (R : Run E u x) (S : Run E v y) (link : R.z x.length = S.z 0) (i : ℕ) :
    (R.append S link).z (x.length+i) = S.z i := by
  cases i with
  | zero => simpa [append] using link
  | succ i =>
    simp [append, show ¬ x.length+(i+1) ≤ x.length by omega]

theorem append_z_end (R : Run E u x) (S : Run E v y) (link : R.z x.length = S.z 0) :
    (R.append S link).z (x++y).length = S.z y.length := by
  simp only [List.length_append]
  exact append_z_right R S link _

theorem append_cost_pre (R : Run E u x) (S : Run E v y) (link : R.z x.length = S.z 0) (neg : Bool) :
    Cost (fun i => (R.append S link).b i != neg) x.length =
    Cost (fun i => R.b i != neg) x.length := by
  apply cost_congr
  intro i hi
  simp [append,hi]

theorem append_cost_post (R : Run E u x) (S : Run E v y) (link : R.z x.length = S.z 0) (neg : Bool) (k : ℕ) :
    Cost (fun i => (R.append S link).b i != neg) (x.length+k) =
    Cost (fun i => R.b i != neg) x.length + Cost (fun i => S.b i != neg) k := by
  rw [cost_add, append_cost_pre R S link neg]
  congr 1
  exact cost_congr _ _ _ (fun i _ => by simp [append, show ¬ x.length+i < x.length by omega])

theorem append_cost (R : Run E u x) (S : Run E v y) (link : R.z x.length = S.z 0) (neg : Bool) :
    Cost (fun i => (R.append S link).b i != neg) (x++y).length =
    Cost (fun i => R.b i != neg) x.length + Cost (fun i => S.b i != neg) y.length := by
  simp only [List.length_append]
  exact append_cost_post R S link neg _

def splice (R : Run E u x) (a b : ℕ) (ha : a ≤ x.length) (he : R.z a = R.z b) :
    Run E u (x.take a ++ x.drop b) :=
  (R.take a).append (R.drop b) (by
    have hl : (x.take a).length = a := by simp [Nat.min_eq_left ha]
    simpa [take,drop,hl] using he)

theorem splice_z_end (R : Run E u x) (a b : ℕ) (ha : a ≤ x.length) (hb : b ≤ x.length)
    (he : R.z a = R.z b) :
    (R.splice a b ha he).z (x.take a ++ x.drop b).length = R.z x.length := by
  rw [splice,append_z_end]
  change R.z (b+(x.drop b).length) = _
  congr 1
  simp
  omega

theorem splice_cost (R : Run E u x) (a b : ℕ) (ha : a ≤ x.length)
    (he : R.z a = R.z b) (neg : Bool) (k : ℕ) :
    Cost (fun i => (R.splice a b ha he).b i != neg) (a+k) =
    Cost (fun i => R.b i != neg) a + Cost (fun i => R.b (b+i) != neg) k := by
  have hl : (x.take a).length = a := by simp [Nat.min_eq_left ha]
  have h := append_cost_post (R.take a) (R.drop b)
    (show (R.take a).z (x.take a).length = (R.drop b).z 0 by
      simpa [take,drop,hl] using he) neg k
  change Cost (fun i => (R.splice a b ha he).b i != neg) ((x.take a).length+k) =
    Cost (fun i => R.b i != neg) (x.take a).length + Cost (fun i => R.b (b+i) != neg) k at h
  simpa only [hl] using h

end Run


theorem cost_mono (b : ℕ → Bool) {m n : ℕ} (h : m ≤ n) : Cost b m ≤ Cost b n := by
  have h' : n = m+(n-m) := by omega
  conv_rhs => rw [h',cost_add]
  omega

def Tail (E : Trans A) (T : A → Prop) (neg : Bool) (u : A) (m c : ℕ) : Prop :=
    ∃ (x : List Bool) (R : Run E u x),
      x.length = m ∧ T (R.z x.length) ∧ Cost (fun i => R.b i != neg) x.length = c

theorem tail_cost_le {E : Trans A} {T : A → Prop} {neg : Bool} {u : A} {m c : ℕ}
    (h : Tail E T neg u m c) : c ≤ m := by
  obtain ⟨x,R,hm,_,hc⟩ := h
  rw [← hc, ← hm]
  exact cost_le _ _

theorem short_tail {n : ℕ} {E : Trans (Fin n)} {T : Fin n → Prop}
    {neg : Bool} {u : Fin n} {m c : ℕ} (h : Tail E T neg u m c) :
    ∃ m' < n, ∃ c' ≤ c, Tail E T neg u m' c' := by
  classical
  let Q := fun j => ∃ c' ≤ c, Tail E T neg u j c'
  have hex : ∃ j, Q j := ⟨m,c,Nat.le_refl _,h⟩
  obtain ⟨c₀,hc₀,x,R,hL,hT,hCost⟩ := Nat.find_spec hex
  have hsmall : Nat.find hex < n := by
    by_contra! hbig
    have hcard : Fintype.card (Fin n) < Fintype.card (Fin (x.length+1)) := by
      simp only [Fintype.card_fin]
      omega
    obtain ⟨a,b,hab,he⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun j : Fin (x.length+1) => R.z j.val) hcard
    have shorter (a b : ℕ) (hab : a < b) (hb : b ≤ x.length) (he : R.z a = R.z b) :
        False := by
      have ha : a ≤ x.length := by omega
      let X := x.take a ++ x.drop b
      let S := R.splice a b ha he
      have hX : X.length = a + (x.length-b) := by
        simp [X,Nat.min_eq_left ha]
      have hSX := R.splice_z_end a b ha hb he
      have hCS := R.splice_cost a b ha he neg (x.length-b)
      have hCostS : Cost (fun i => S.b i != neg) X.length ≤ c := by
        rw [hX]
        change Cost (fun i => (R.splice a b ha he).b i != neg) (a+(x.length-b)) ≤ c
        rw [hCS]
        have hmC := cost_mono (fun i => R.b i != neg) (show a ≤ b by omega)
        have hAdd := cost_add (fun i => R.b i != neg) b (x.length-b)
        rw [show b+(x.length-b) = x.length by omega, hCost] at hAdd
        omega
      have hQ : Q X.length :=
        ⟨_,hCostS,X,S,rfl,hSX.symm ▸ hT,rfl⟩
      have hmin := Nat.find_min' hex hQ
      omega
    have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact shorter _ _ hlt (by have := b.isLt; omega) he
    · exact shorter _ _ hlt (by have := a.isLt; omega) he.symm
  exact ⟨_,hsmall,c₀,hc₀,x,R,hL,hT,hCost⟩

def Trimmed (E : Trans A) (s : A) (T : A → Prop) : Prop :=
  ∀ v, (∃ x z b, Path E s x z b ∧ z x.length = v) ∧
        (∃ x z b, Path E v x z b ∧ T (z x.length))

theorem exists_short_tail {n : ℕ} {E : Trans (Fin n)} {s : Fin n}
    {T : Fin n → Prop} (h : Trimmed E s T) (neg : Bool) (u : Fin n) :
    ∃ m < n, ∃ c, Tail E T neg u m c := by
  obtain ⟨x,z,b,hRun,hT⟩ := (h u).2
  have hh : Tail E T neg u x.length (Cost (fun i => b i != neg) x.length) :=
    ⟨x,⟨z,b,hRun⟩,rfl,hT,rfl⟩
  obtain ⟨m,hm,c,_,hTail⟩ := short_tail hh
  exact ⟨m,hm,c,hTail⟩

def SharedBad (E : Trans A) (s : A) (T : A → Prop) (r : ℕ) : Prop :=
  ∃ (a : List Bool) (L R : Run E s a) (ml mr cl cr : ℕ),
    Tail E T true (L.z a.length) ml cl ∧ Tail E T false (R.z a.length) mr cr ∧
    Cost R.b a.length + cl + cr < Cost L.b a.length ∧
    max (a.length+ml) (a.length+mr) = r

theorem prefix_high_short {n : ℕ} {E : Trans (Fin n)} {s : Fin n}
    {T : Fin n → Prop} (h : Trimmed E s T) {a : List Bool} (L R : Run E s a)
    (i : ℕ) (hi : i ≤ a.length) (hG : Cost R.b i + 2*n ≤ Cost L.b i) :
    ∃ r, SharedBad E s T r ∧ r < i+n := by
  have hl : (a.take i).length = i := by simp [Nat.min_eq_left hi]
  obtain ⟨ml,hml,cl,hL⟩ := exists_short_tail h true (L.z i)
  obtain ⟨mr,hmr,cr,hR⟩ := exists_short_tail h false (R.z i)
  have hcl := tail_cost_le hL
  have hcr := tail_cost_le hR
  refine ⟨max (i+ml) (i+mr), ⟨a.take i,L.take i,R.take i,ml,mr,cl,cr,?_,?_,?_,?_⟩,?_⟩
  · simpa [Run.take,hl] using hL
  · simpa [Run.take,hl] using hR
  · change Cost R.b (a.take i).length + cl + cr < Cost L.b (a.take i).length
    rw [hl]
    omega
  · rw [hl]
  · omega

theorem splice_preserves_bad {A : Type} {E : Trans A} {s : A} {T : A → Prop}
    {w : List Bool} (L R : Run E s w)
    {ml mr cl cr : ℕ}
    (hL : Tail E T true (L.z w.length) ml cl)
    (hR : Tail E T false (R.z w.length) mr cr)
    (hG : Cost R.b w.length + cl + cr < Cost L.b w.length)
    {a b : ℕ} (hab : a < b) (hb : b ≤ w.length)
    (hLz : L.z a = L.z b) (hRz : R.z a = R.z b)
    (hB : Cost L.b a + Cost R.b b = Cost L.b b + Cost R.b a) :
    ∃ r, SharedBad E s T r ∧ r < max (w.length+ml) (w.length+mr) := by
  have ha : a ≤ w.length := by omega
  let w' := w.take a ++ w.drop b
  have hl : w'.length = a+(w.length-b) := by simp [w',Nat.min_eq_left ha]
  let L' := L.splice a b ha hLz
  let R' := R.splice a b ha hRz
  have hLz' := L.splice_z_end a b ha hb hLz
  have hRz' := R.splice_z_end a b ha hb hRz
  have hLc := L.splice_cost a b ha hLz false (w.length-b)
  have hRc := R.splice_cost a b ha hRz false (w.length-b)
  simp only [Bool.bne_false] at hLc hRc
  change Cost (L.splice a b ha hLz).b (a+(w.length-b)) =
    Cost L.b a + Cost (fun i => L.b (b+i)) (w.length-b) at hLc
  change Cost (R.splice a b ha hRz).b (a+(w.length-b)) =
    Cost R.b a + Cost (fun i => R.b (b+i)) (w.length-b) at hRc
  have hLA := cost_add L.b b (w.length-b)
  have hRA := cost_add R.b b (w.length-b)
  rw [show b+(w.length-b) = w.length by omega] at hLA hRA
  refine ⟨max (w'.length+ml) (w'.length+mr),⟨w',L',R',ml,mr,cl,cr,hLz'.symm ▸ hL,hRz'.symm ▸ hR,?_,rfl⟩,?_⟩
  · rw [hl]
    change Cost (R.splice a b ha hRz).b _ + cl + cr < Cost (L.splice a b ha hLz).b _
    omega
  · omega

theorem cubic_size (n : ℕ) (hn : 0 < n) :
    n*n*(4*n+1)+n ≤ 8*n^3 := by
  have h₁ : n ≤ n*n := by simpa using Nat.mul_le_mul_left n (show 1 ≤ n by omega)
  have h₂ : n*n ≤ n*n*n := by simpa using Nat.mul_le_mul_left (n*n) (show 1 ≤ n by omega)
  calc
    n*n*(4*n+1)+n = 4*(n*n*n)+n*n+n := by ring
    _ ≤ 8*(n*n*n) := by omega
    _ = 8*n^3 := by ring

theorem shared_upper {n : ℕ} {E : Trans (Fin n)} {s : Fin n}
    {T : Fin n → Prop} (h : Trimmed E s T) {r : ℕ} (hb : SharedBad E s T r)
    (hmin : ∀ j, SharedBad E s T j → r ≤ j) : r ≤ 8*n^3 := by
  classical
  let K := n*n*(4*n+1)
  apply le_trans _ (cubic_size n (by have := s.isLt; omega))
  change r ≤ K+n
  by_contra! hbig
  obtain ⟨w,L,R,ml,mr,cl,cr,hL,hR,hG,hLen⟩ := hb
  obtain ⟨ml',hml',cl',hcl',hL'⟩ := short_tail hL
  obtain ⟨mr',hmr',cr',hcr',hR'⟩ := short_tail hR
  have hw : K ≤ w.length := by
    have hShort : SharedBad E s T (max (w.length+ml') (w.length+mr')) :=
      ⟨w,L,R,ml',mr',cl',cr',hL',hR',by omega,rfl⟩
    have hMin := hmin _ hShort
    omega
  have hsmall (i : ℕ) (hi : i ≤ K) :
      Cost L.b i < Cost R.b i + 2*n ∧ Cost R.b i < Cost L.b i + 2*n := by
    have avoid (X Y : Run E s w) : Cost X.b i < Cost Y.b i + 2*n := by
      by_contra! hBig
      obtain ⟨j,hj,hji⟩ := prefix_high_short h X Y i (hi.trans hw) hBig
      have hm := hmin _ hj
      omega
    exact ⟨avoid L R,avoid R L⟩
  let f (i : Fin (K+1)) : Fin n × Fin n × Fin (4*n+1) :=
    (L.z i.val,R.z i.val,
      ⟨Cost L.b i.val + 2*n - Cost R.b i.val, by
        have hC := (hsmall i.val (by have := i.isLt; omega)).1
        omega⟩)
  have hcard : Fintype.card (Fin n × Fin n × Fin (4*n+1)) < Fintype.card (Fin (K+1)) := by
    simp [K,Nat.mul_assoc]
  obtain ⟨a,b,hab,hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have haK : a.val ≤ K := by have := a.isLt; omega
  have hbK : b.val ≤ K := by have := b.isLt; omega
  have hA : L.z a.val = L.z b.val := congrArg Prod.fst hf
  have hB : R.z a.val = R.z b.val := congrArg (fun p => p.2.1) hf
  have hC : Cost L.b a.val + 2*n - Cost R.b a.val =
      Cost L.b b.val + 2*n - Cost R.b b.val :=
    congrArg (fun p => p.2.2.val) hf
  have hCa := (hsmall a.val haK).2
  have hCb := (hsmall b.val hbK).2
  have hD : Cost L.b a.val + Cost R.b b.val = Cost L.b b.val + Cost R.b a.val := by omega
  have fail (i j : ℕ) (hij : i < j) (hj : j ≤ w.length) (h₁ : L.z i = L.z j)
      (h₂ : R.z i = R.z j)
      (h₃ : Cost L.b i + Cost R.b j = Cost L.b j + Cost R.b i) : False := by
    obtain ⟨j,hj',hj⟩ := splice_preserves_bad L R hL hR hG hij hj h₁ h₂ h₃
    exact (Nat.not_lt_of_ge (hmin _ hj')) (hLen ▸ hj)
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · exact fail _ _ hlt (hbK.trans hw) hA hB hD
  · exact fail _ _ hlt (haK.trans hw) hA.symm hB.symm hD.symm


def Run.relabel {E : Trans A} {u : A} {x y : List Bool} (R : Run E u x) (h : x = y) :
    Run E u y where
  z := R.z
  b := R.b
  valid := h ▸ R.valid

def RawBad (E : Trans A) (s : A) (T : A → Prop) (r : ℕ) : Prop :=
  ∃ (x y : List Bool) (z t : ℕ → A) (b c : ℕ → Bool) (j : ℕ),
    (Path E s x z b ∧ T (z x.length)) ∧ (Path E s y t c ∧ T (t y.length)) ∧
    j ≤ x.length ∧ j ≤ y.length ∧ x.take j = y.take j ∧
    Cost b x.length + j > Cost c y.length + x.length ∧
    max x.length y.length = r

theorem raw_iff_shared {E : Trans A} {s : A} {T : A → Prop} (r : ℕ) :
    RawBad E s T r ↔ SharedBad E s T r := by
  constructor
  · rintro ⟨x,y,z,t,b,c,j,⟨hX,hXT⟩,⟨hY,hYT⟩,hjx,hjy,hXY,hCost,hLen⟩
    let L : Run E s x := ⟨z,b,hX⟩
    let R : Run E s y := ⟨t,c,hY⟩
    let a := x.take j
    have ha : a.length = j := by simp [a,Nat.min_eq_left hjx]
    have hxadd := cost_add b j (x.length-j)
    have hyadd := cost_add c j (y.length-j)
    rw [show j+(x.length-j) = x.length by omega] at hxadd
    rw [show j+(y.length-j) = y.length by omega] at hyadd
    have hnot := cost_not_add (fun i => b (j+i)) (x.length-j)
    refine ⟨a,L.take j,(R.take j).relabel hXY.symm,x.length-j,y.length-j,
      Cost (fun i => !b (j+i)) (x.length-j), Cost (fun i => c (j+i)) (y.length-j),
      ?_,?_,?_,?_⟩
    · change Tail E T true (z a.length) (x.length-j) _
      rw [ha]
      refine ⟨x.drop j,L.drop j,by simp,?_,?_⟩
      · change T (z (j+(x.drop j).length))
        rwa [show j+(x.drop j).length = x.length by simp; omega]
      · simp [Run.drop,L]
    · change Tail E T false (t a.length) (y.length-j) _
      rw [ha]
      refine ⟨y.drop j,R.drop j,by simp,?_,?_⟩
      · change T (t (j+(y.drop j).length))
        rwa [show j+(y.drop j).length = y.length by simp; omega]
      · simp [Run.drop,R]
    · change Cost c a.length + _ + _ < Cost b a.length
      rw [ha]
      omega
    · omega
  · rintro ⟨a,L,R,ml,mr,cl,cr,⟨x,X,hx,hXT,hxc⟩,⟨y,Y,hy,hYT,hyc⟩,hCost,hLen⟩
    let X' := L.append X X.valid.1.symm
    let Y' := R.append Y Y.valid.1.symm
    have hX'z := L.append_z_end X X.valid.1.symm
    have hY'z := R.append_z_end Y Y.valid.1.symm
    have hX'c := L.append_cost X X.valid.1.symm false
    have hY'c := R.append_cost Y Y.valid.1.symm false
    simp only [Bool.bne_false] at hX'c hY'c hyc
    simp only [Bool.bne_true] at hxc
    have hxNot := cost_not_add X.b x.length
    change Cost X'.b (a++x).length = Cost L.b a.length + Cost X.b x.length at hX'c
    change Cost Y'.b (a++y).length = Cost R.b a.length + Cost Y.b y.length at hY'c
    change Cost Y.b y.length = cr at hyc
    refine ⟨a++x,a++y,X'.z,Y'.z,X'.b,Y'.b,a.length,
      ⟨X'.valid,hX'z.symm ▸ hXT⟩,⟨Y'.valid,hY'z.symm ▸ hYT⟩,?_,?_,?_,?_,?_⟩
    · simp
    · simp
    · simp
    · rw [hX'c,hY'c,List.length_append]
      omega
    · simpa [hx,hy] using hLen

theorem raw_upper {n : ℕ} {E : Trans (Fin n)} {s : Fin n}
    {T : Fin n → Prop} (h : Trimmed E s T) {r : ℕ}
    (hr : RawBad E s T r) (hm : ∀ j, RawBad E s T j → r ≤ j) : r ≤ 8*n^3 :=
  shared_upper h ((raw_iff_shared r).1 hr) (fun j hj => hm j ((raw_iff_shared j).2 hj))


end CubicWitness

namespace CubicWitness.Lower

def period (p : ℕ) (a : Bool) : ℕ := p + if a then 1 else 0

theorem period_pos {p : ℕ} (hp : 0 < p) (a : Bool) : 0 < period p a := by
  cases a <;> simp [period, hp]

abbrev State (p : ℕ) :=
  Unit ⊕ ((Σ a : Bool, Fin (period p a)) ⊕ (Bool × Fin (p+1)))

def start (p : ℕ) : State p := Sum.inl ()

def loop {p : ℕ} (a : Bool) (i : Fin (period p a)) : State p := Sum.inr (Sum.inl ⟨a,i⟩)

def tail {p : ℕ} (a : Bool) (i : Fin (p+1)) : State p := Sum.inr (Sum.inr (a,i))

def atLoop {p : ℕ} (hp : 0 < p) (a : Bool) (m : ℕ) : State p :=
  loop a ⟨m % period p a, Nat.mod_lt _ (period_pos hp a)⟩

def atTail (p : ℕ) (a : Bool) (i : ℕ) : State p :=
  tail a ⟨min i p, by omega⟩

def pulse (d i : ℕ) : Bool := decide (i % d+1=d)

def E (p : ℕ) (hp : 0 < p) : Trans (State p) := fun u ch b v =>
  match u with
  | Sum.inl _ => ch = false ∧ b = false ∧ ∃ a, v = atLoop hp a 0
  | Sum.inr (Sum.inl ⟨a,i⟩) =>
    if ch then b = false ∧ v = atTail p a 0
    else b = pulse (period p a) i.val ∧ v = atLoop hp a (i.val+1)
  | Sum.inr (Sum.inr (a,i)) =>
    i.val < p ∧ ch = a ∧ b = a ∧ v = atTail p a (i.val+1)

def T (p : ℕ) (u : State p) : Prop := ∃ a, u = atTail p a p

theorem pulse_mod (d i : ℕ) : pulse d (i % d) = pulse d i := by
  simp [pulse]

theorem step_start {p : ℕ} {hp : 0 < p} {ch b : Bool} {v : State p}
    (h : E p hp (start p) ch b v) : ch = false ∧ b = false ∧ ∃ a, v=atLoop hp a 0 := h

theorem step_loop_zero {p : ℕ} {hp : 0 < p} {a : Bool} {i : ℕ} {b : Bool} {v : State p} :
    E p hp (atLoop hp a i) false b v ↔
    b = pulse (period p a) i ∧ v = atLoop hp a (i+1) := by
  simp [E,atLoop,loop,pulse]

theorem step_loop_one {p : ℕ} {hp : 0 < p} {a : Bool} {i : ℕ} {b : Bool} {v : State p} :
    E p hp (atLoop hp a i) true b v ↔ b = false ∧ v=atTail p a 0 := Iff.rfl

theorem step_tail {p : ℕ} {hp : 0 < p} {a : Bool} {i : ℕ} {ch b : Bool} {v : State p}
    (hi : i ≤ p) :
    E p hp (atTail p a i) ch b v ↔
      i<p ∧ ch=a ∧ b=a ∧ v=atTail p a (i+1) := by
  simp [E,atTail,tail,Nat.min_eq_left hi]

theorem start_not_final (p : ℕ) : ¬ T p (start p) := by
  rintro ⟨a,h⟩
  simp [start,atTail,tail] at h

theorem loop_not_final {p : ℕ} (hp : 0 < p) (a : Bool) (i : ℕ) :
    ¬ T p (atLoop hp a i) := by
  rintro ⟨b,h⟩
  simp [atLoop,loop,atTail,tail] at h

theorem tail_final_iff {p : ℕ} (a : Bool) (i : ℕ) (hi : i ≤ p) :
    T p (atTail p a i) ↔ i = p := by
  constructor
  · rintro ⟨b,h⟩
    simp [atTail,tail,Nat.min_eq_left hi] at h
    exact h.2
  · rintro rfl
    exact ⟨a,rfl⟩

theorem end_loop {p : ℕ} {hp : 0 < p} {a : Bool} {x : List Bool}
    (R : Run (E p hp) (start p) x) {m : ℕ}
    (hfirst : R.z 1 = atLoop hp a 0) (hm : 1+m ≤ x.length)
    (hzero : ∀ i, (hi : i<m) → x[1+i]'(by omega) = false) :
    R.z (1+m) = atLoop hp a m := by
  induction m with
  | zero => simpa using hfirst
  | succ m ih =>
    have hprev := ih (by omega) (fun i hi => hzero i (by omega))
    have hedge := R.valid.2 (1+m) (by omega)
    rw [hprev, hzero m (by omega)] at hedge
    exact ((step_loop_zero).1 hedge).2

theorem tail_states {p : ℕ} {hp : 0 < p} {a : Bool} {x : List Bool}
    {u : State p} (R : Run (E p hp) u x) {j : ℕ}
    (hstart : R.z j = atTail p a 0) (i : ℕ) (hi : j+i ≤ x.length) :
    i ≤ p ∧ R.z (j+i) = atTail p a i := by
  induction i with
  | zero => simpa
  | succ i ih =>
    obtain ⟨hip,hprev⟩ := ih (by omega)
    have hedge := R.valid.2 (j+i) (by omega)
    rw [hprev] at hedge
    have h := (step_tail hip).1 hedge
    exact ⟨by omega, by simpa [Nat.add_assoc] using h.2.2.2⟩

theorem div_succ (d i : ℕ) (hd : 1 < d) :
    (i+1)/d = i/d + if pulse d i then 1 else 0 := by
  have hm := Nat.mod_lt i (show 0 < d by omega)
  rw [Nat.add_div (show 0 < d by omega), Nat.div_eq_of_lt hd, Nat.mod_eq_of_lt hd, Nat.add_zero]
  by_cases h : i % d+1=d
  · simp [pulse,h]
  · have hn : ¬ d ≤ i % d+1 := by omega
    simp [pulse,h,hn]

theorem loop_count {p : ℕ} {hp : 0 < p} {a : Bool} {x : List Bool}
    (hd : 1 < period p a) (R : Run (E p hp) (start p) x)
    (hfirst : R.z 1 = atLoop hp a 0) (hb : R.b 0 = false) {m : ℕ}
    (hm : 1+m ≤ x.length) (hzero : ∀ i, (hi : i<m) → x[1+i]'(by omega) = false) :
    Cost R.b (1+m) = m/(period p a) := by
  induction m with
  | zero => simp [Cost, hb]
  | succ m ih =>
    have hprev := end_loop R hfirst (show 1+m≤x.length by omega) (fun i hi => hzero i (by omega))
    have hedge := R.valid.2 (1+m) (by omega)
    rw [hprev,hzero m (by omega)] at hedge
    have hmB := (step_loop_zero.1 hedge).1
    rw [show 1+(m+1) = (1+m)+1 by omega,cost_succ,ih (by omega) (fun i hi => hzero i (by omega)),
      hmB, div_succ _ _ hd]


def Word (p : ℕ) (a : Bool) (m : ℕ) : List Bool :=
  List.replicate (m+1) false ++ true :: List.replicate p a

theorem word_length (p : ℕ) (a : Bool) (m : ℕ) :
    (Word p a m).length = m+2+p := by simp [Word]; omega

theorem word_get {p : ℕ} {a : Bool} {m i : ℕ} (hi : i < (Word p a m).length) :
    (Word p a m)[i] = (if i < m+1 then false else if i=m+1 then true else a) := by
  simp only [Word] at hi ⊢
  by_cases h : i < m+1
  · have hh : i < (List.replicate (m+1) false).length := by simpa using h
    rw [List.getElem_append_left hh,List.getElem_replicate,ite_eq_left h]
  · have hh : (List.replicate (m+1) false).length ≤ i := by simpa using Nat.le_of_not_gt h
    rw [List.getElem_append_right hh,ite_eq_right h]
    simp only [List.length_replicate]
    by_cases hh : i=m+1
    · simp [hh]
    · have hsub : 0 < i-(m+1) := by omega
      have hsub' : i-(m+1) = (i-(m+2))+1 := by omega
      simp [hh,hsub']

def stateAt {p : ℕ} (hp : 0 < p) (a : Bool) (m i : ℕ) : State p :=
  if i=0 then start p else if i≤m+1 then atLoop hp a (i-1) else atTail p a (i-(m+2))

def bitAt (p : ℕ) (a : Bool) (m i : ℕ) : Bool :=
  if i=0 then false else if i<m+1 then pulse (period p a) (i-1)
    else if i=m+1 then false else a

theorem cost_const (a : Bool) (n : ℕ) : Cost (fun _ => a) n = if a then n else 0 := by
  cases a <;> simp [Cost]

theorem classify {p : ℕ} (hp : 1 < p) (hpos : 0 < p) {x : List Bool}
    (R : Run (E p hpos) (start p) x) (hAcc : T p (R.z x.length)) :
    ∃ a m, x = Word p a m ∧
      (∀ i, i ≤ x.length → R.z i = stateAt hpos a m i) ∧
      (∀ i, i < x.length → R.b i = bitAt p a m i) ∧
      Cost R.b x.length = m/(period p a) + if a then p else 0 := by
  classical
  have hx : 0 < x.length := by
    by_contra! h
    have hh : x.length=0 := by omega
    rw [hh,R.valid.1] at hAcc
    exact start_not_final p hAcc
  have he0 := R.valid.2 0 hx
  rw [R.valid.1] at he0
  obtain ⟨hletter0,hbit0,a,hfirst⟩ := step_start he0
  have hfirst : R.z 1=atLoop hpos a 0 := hfirst
  let Q (j : ℕ) : Prop := ∃ h : 1+j<x.length, x[1+j] = true
  have hex : ∃ j, Q j := by
    by_contra hh
    have hzero (i : ℕ) (hi : i<x.length-1) : x[1+i]'(by omega) = false := by
      by_cases hB : x[1+i]'(by omega) = false
      · exact hB
      · have hT : x[1+i]'(by omega) = true := Bool.eq_true_of_not_eq_false hB
        exact (hh ⟨i,by omega,hT⟩).elim
    have hend := end_loop R hfirst (m := x.length-1) (by omega) hzero
    rw [show 1+(x.length-1) = x.length by omega] at hend
    exact loop_not_final hpos a (x.length-1) (hend ▸ hAcc)
  let m := Nat.find hex
  obtain ⟨hmarker,hmarktrue⟩ := Nat.find_spec hex
  change 1+m < x.length at hmarker
  have hmarktrue : x[1+m] = true := hmarktrue
  have hzero (i : ℕ) (hi : i<m) : x[1+i]'(by omega) = false := by
    by_cases hB : x[1+i]'(by omega) = false
    · exact hB
    · have hT : x[1+i]'(by omega) = true := Bool.eq_true_of_not_eq_false hB
      have hmin := Nat.find_min' hex (show Q i from ⟨by omega,hT⟩)
      change m ≤ i at hmin
      omega
  have hloops (i : ℕ) (hi : i≤m) : R.z (1+i) = atLoop hpos a i :=
    end_loop R hfirst (by omega) (fun j hj => hzero j (by omega))
  have heM := R.valid.2 (1+m) hmarker
  rw [hloops m le_rfl,hmarktrue] at heM
  obtain ⟨hmarkerB,hstarttail⟩ := step_loop_one.1 heM
  have hcut : R.z (m+2) = atTail p a 0 := by simpa [Nat.add_comm 1 m,Nat.add_assoc] using hstarttail
  have htlen : m+2 ≤ x.length := by omega
  have hTend := tail_states R hcut (x.length-(m+2)) (by omega)
  have hfz : R.z x.length = atTail p a (x.length-(m+2)) := by
    rw [show x.length = (m+2)+(x.length-(m+2)) by omega]
    simpa only [show (m+2)+(x.length-(m+2))-(m+2) = x.length-(m+2) by omega] using hTend.2
  have htEq := (tail_final_iff a _ hTend.1).1 (hfz ▸ hAcc)
  have hlen : x.length = m+2+p := by omega
  have htstate (i : ℕ) (hi : i≤p) : R.z (m+2+i) = atTail p a i :=
    (tail_states R hcut i (by omega)).2
  have htstep (i : ℕ) (hi : i<p) :
      x[m+2+i]'(by omega) = a ∧ R.b (m+2+i) = a := by
    have hedge := R.valid.2 (m+2+i) (by omega)
    rw [htstate i (by omega)] at hedge
    exact ⟨((step_tail (Nat.le_of_lt hi)).1 hedge).2.1,
      ((step_tail (Nat.le_of_lt hi)).1 hedge).2.2.1⟩
  have hLoopBit (i : ℕ) (hi : i<m) :
      R.b (1+i) = pulse (period p a) i := by
    have he := R.valid.2 (1+i) (by omega)
    rw [hloops i (Nat.le_of_lt hi),hzero i hi] at he
    exact (step_loop_zero.1 he).1
  refine ⟨a,m,?_,?_,?_,?_⟩
  · apply List.ext_getElem (by rw [word_length,hlen])
    intro i hi _
    rw [word_get]
    split
    · rename_i h
      by_cases h0 : i=0
      · simpa [h0] using hletter0
      · have hI : 1+(i-1)=i := by omega
        simpa [hI] using hzero (i-1) (by omega)
    · split
      · rename_i h _h
        simpa [_h,Nat.add_comm] using hmarktrue
      · rename_i h hh
        have hI : m+2+(i-(m+2))=i := by omega
        simpa [hI] using (htstep (i-(m+2)) (by omega)).1
  · intro i hi
    unfold stateAt
    split
    · rename_i h
      simpa [h] using R.valid.1
    · split
      · rename_i h hh
        have hI : 1+(i-1)=i := by omega
        simpa [hI] using hloops (i-1) (by omega)
      · rename_i h hh
        have hI : m+2+(i-(m+2))=i := by omega
        simpa [hI] using htstate (i-(m+2)) (by omega)
  · intro i hi
    unfold bitAt
    split
    · rename_i h
      simpa [h] using hbit0
    · split
      · rename_i h hh
        have hI : 1+(i-1)=i := by omega
        simpa [hI] using hLoopBit (i-1) (by omega)
      · split
        · rename_i h hh hM
          simpa [hM,Nat.add_comm] using hmarkerB
        · rename_i h hh hM
          have hI : m+2+(i-(m+2))=i := by omega
          simpa [hI] using (htstep (i-(m+2)) (by omega)).2
  · have hper : 1 < period p a := by cases a <;> simp [period] <;> omega
    have hC := loop_count hper R hfirst hbit0 (m:=m) (by omega) hzero
    have hTailC := cost_congr (fun i => R.b (m+2+i)) (fun _ => a) p (fun i hi => (htstep i hi).2)
    rw [cost_const] at hTailC
    rw [hlen,cost_add, hTailC, show m+2 = (1+m)+1 by omega,cost_succ,hC,hmarkerB]
    simp



def canonical {p : ℕ} (hp : 0 < p) (a : Bool) (m : ℕ) :
    Run (E p hp) (start p) (Word p a m) where
  z := stateAt hp a m
  b := bitAt p a m
  valid := by
    refine ⟨by simp [stateAt],?_⟩
    intro i hi
    have hi' : i < m+2+p := by rwa [word_length] at hi
    rw [word_get]
    by_cases h0 : i=0
    · subst i
      cases a <;> simp [stateAt,bitAt,E,start,show 1≤m+1 by omega]
    · by_cases hL : i<m+1
      · have he : i+1-1=i := by omega
        have ht : i-1+1=i := by omega
        simp only [stateAt,bitAt,ite_eq_right h0,ite_eq_left (Nat.le_of_lt hL),ite_eq_left hL,
          ite_eq_right (show i+1 ≠ 0 by omega),ite_eq_left (show i+1 ≤ m+1 by omega),he]
        exact step_loop_zero.2 ⟨rfl, by rw [ht]⟩
      · by_cases hM : i=m+1
        · subst i
          have h1 : m+1-1=m := by omega
          have h2 : m+1+1-(m+2)=0 := by omega
          simp only [stateAt,bitAt,ite_eq_right (show m+1≠0 by omega),
            ite_eq_right (show m+1+1≠0 by omega),ite_eq_right (show ¬m+1+1≤m+1 by omega),
            ite_eq_right (show ¬m+1<m+1 by omega),ite_eq_left (le_rfl : m+1≤m+1),h1,h2]
          exact step_loop_one.2 ⟨rfl,rfl⟩
        · have hM' : ¬ i ≤ m+1 := by omega
          have hM'' : ¬ i+1 ≤ m+1 := by omega
          have hI : i-(m+2)<p := by omega
          have hIS : i+1-(m+2)=i-(m+2)+1 := by omega
          simp only [stateAt,bitAt,ite_eq_right h0,ite_eq_right hL,ite_eq_right hM,
            ite_eq_right hM',ite_eq_right hM'',ite_eq_right (show i+1≠0 by omega),hIS]
          exact (step_tail (Nat.le_of_lt hI)).2 ⟨hI,rfl,rfl,rfl⟩

theorem canonical_final {p : ℕ} (hp : 0 < p) (a : Bool) (m : ℕ) :
    T p ((canonical hp a m).z (Word p a m).length) := by
  refine ⟨a,?_⟩
  change stateAt hp a m (Word p a m).length = _
  rw [word_length]
  simp [stateAt, show ¬m+2+p≤m+1 by omega]

theorem word_eq_params {p : ℕ} (hp : 0 < p) {a b : Bool} {m k : ℕ}
    (h : Word p a m = Word p b k) : m=k ∧ a=b := by
  have hlen := congrArg List.length h
  simp only [word_length] at hlen
  have hm : m=k := by omega
  subst k
  have hi : m+2 < (Word p a m).length := by rw [word_length]; omega
  have hh := List.getElem_of_eq h hi
  rw [word_get,word_get] at hh
  simp [show ¬m+2<m+1 by omega] at hh
  exact ⟨rfl,hh⟩

theorem canonical_cost {p : ℕ} (hp : 1 < p) (hpos : 0 < p) (a : Bool) (m : ℕ) :
    Cost (canonical hpos a m).b (Word p a m).length =
      m/(period p a) + if a then p else 0 := by
  obtain ⟨a',m',he,_,_,hc⟩ := classify hp hpos (canonical hpos a m) (canonical_final hpos a m)
  obtain ⟨hm,ha⟩ := word_eq_params hpos he
  simpa [← hm,← ha] using hc

theorem useful {p : ℕ} (hp : 0 < p) {a : Bool} {m i : ℕ} (hi : i ≤ (Word p a m).length) :
    let v := (canonical hp a m).z i
    (∃ x z b, Path (E p hp) (start p) x z b ∧ z x.length = v) ∧
      (∃ x z b, Path (E p hp) v x z b ∧ T p (z x.length)) := by
  let R := canonical hp a m
  let w := Word p a m
  change i ≤ w.length at hi
  change (∃ x z b, Path (E p hp) (start p) x z b ∧ z x.length = R.z i) ∧
      (∃ x z b, Path (E p hp) (R.z i) x z b ∧ T p (z x.length))
  constructor
  · refine ⟨w.take i,(R.take i).z,(R.take i).b,(R.take i).valid,?_⟩
    change R.z (w.take i).length = R.z i
    rw [List.length_take,Nat.min_eq_left hi]
  · refine ⟨w.drop i,(R.drop i).z,(R.drop i).b,(R.drop i).valid,?_⟩
    change T p (R.z (i+(w.drop i).length))
    rw [show i+(w.drop i).length=w.length by simp; omega]
    exact canonical_final hp a m

theorem trimmed {p : ℕ} (hp : 0 < p) : Trimmed (E p hp) (start p) (T p) := by
  intro v
  have hu (a : Bool) (m i : ℕ) (hi : i≤m+2+p) :=
    useful hp (a:=a) (m:=m) (i:=i) (by rwa [word_length])
  cases v with
  | inl v =>
    cases v
    simpa [canonical,stateAt,start] using hu false 0 0 (by omega)
  | inr v =>
    cases v with
    | inl v =>
      obtain ⟨a,i⟩ := v
      have h : (canonical hp a i.val).z (1+i.val) = loop a i := by
        change stateAt hp a i.val (1+i.val) = _
        simp [stateAt,atLoop,show 1+i.val ≤ i.val+1 by omega,show 1+i.val-1=i.val by omega,Nat.mod_eq_of_lt i.isLt]
      rw [← show (canonical hp a i.val).z (1+i.val) = Sum.inr (Sum.inl ⟨a,i⟩) from h]
      exact hu a i.val (1+i.val) (by omega)
    | inr v =>
      obtain ⟨a,i⟩ := v
      have hi : i.val≤p := by have := i.isLt; omega
      have h : (canonical hp a 0).z (2+i.val) = tail a i := by
        change stateAt hp a 0 (2+i.val) = _
        simp [stateAt,atTail,show ¬2+i.val≤1 by omega,
          show 2+i.val-2 = i.val by omega,Nat.min_eq_left hi]
      rw [← show (canonical hp a 0).z (2+i.val) = Sum.inr (Sum.inr (a,i)) from h]
      exact hu a 0 (2+i.val) (by omega)

def Unambiguous {A : Type} (E : Trans A) (s : A) (T : A → Prop) : Prop :=
  ∀ x z t b c, (Path E s x z b ∧ T (z x.length)) → (Path E s x t c ∧ T (t x.length)) →
    (∀ i, i ≤ x.length → z i = t i) ∧ (∀ i, i < x.length → b i = c i)

theorem unambiguous {p : ℕ} (hp : 1 < p) (hpos : 0 < p) :
    Unambiguous (E p hpos) (start p) (T p) := by
  intro x z t b c hz ht
  let R : Run (E p hpos) (start p) x := ⟨z,b,hz.1⟩
  let S : Run (E p hpos) (start p) x := ⟨t,c,ht.1⟩
  obtain ⟨a,m,ha,hz',hb',_⟩ := classify hp hpos R hz.2
  obtain ⟨a',m',ha',ht',hc',_⟩ := classify hp hpos S ht.2
  obtain ⟨hm,hab⟩ := word_eq_params hpos (ha.symm.trans ha')
  subst m'
  subst a'
  exact ⟨fun i hi => (hz' i hi).trans (ht' i hi).symm,
    fun i hi => (hb' i hi).trans (hc' i hi).symm⟩



theorem take_get_eq {x y : List Bool} {j i : ℕ} (h : x.take j = y.take j)
    (hjx : j≤x.length) (hjy : j≤y.length) (hi : i<j) :
    x[i]'(by omega) = y[i]'(by omega) := by
  have hix : i < (x.take j).length := by simp [Nat.min_eq_left hjx,hi]
  have hh := List.getElem_of_eq h hix
  simpa only [List.getElem_take] using hh

theorem common_bound {p : ℕ} (_hp : 0 < p) {a b : Bool} {m k j : ℕ}
    (h : (Word p a m).take j = (Word p b k).take j)
    (hx : j≤(Word p a m).length) (hy : j≤(Word p b k).length)
    (hne : m≠k ∨ a≠b) : j ≤ min m k+2 := by
  have unequal (a b : Bool) (m k j : ℕ) (hmk : m<k)
      (h : (Word p a m).take j = (Word p b k).take j)
      (hx : j≤(Word p a m).length) (hy : j≤(Word p b k).length) : j≤m+1 := by
    by_contra! hc
    have he := take_get_eq h hx hy (i:=m+1) (by omega)
    rw [word_get,word_get] at he
    simp [show m+1<k+1 by omega] at he
  by_cases hm : m=k
  · subst k
    simp only [Nat.min_self]
    by_contra! hc
    have he := take_get_eq h hx hy (i:=m+2) (by omega)
    rw [word_get,word_get] at he
    simp [show ¬m+2<m+1 by omega] at he
    exact hne.elim (fun hh => hh rfl) (fun hh => hh he)
  · rcases lt_or_gt_of_ne hm with hlt|hlt
    · have hh := unequal a b m k j hlt h hx hy
      omega
    · have hh := unequal b a k m j hlt h.symm hy hx
      omega

theorem div_lip (d : ℕ) (hd : 1<d) (m k : ℕ) (hm : m≤k) :
    k/d ≤ m/d + (k-m) := by
  have aux (j : ℕ) : (m+j)/d ≤ m/d+j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show m+(j+1) = (m+j)+1 by omega, div_succ d (m+j) hd]
      split <;> omega
  have hh := aux (k-m)
  simpa [show m+(k-m)=k by omega] using hh

theorem floor_close {p l : ℕ} (hp : 0<p) (hl : l<p^3) :
    l/p ≤ l/(p+1)+p := by
  let q := l/(p+1)
  have hq : q < p^2 := by
    apply (Nat.div_lt_iff_lt_mul (show 0<p+1 by omega)).2
    calc
      l < p^3 := hl
      _ = p^2*p := by ring
      _ ≤ p^2*(p+1) := Nat.mul_le_mul_left _ (by omega)
  have hmod := Nat.mod_lt l (show 0<p+1 by omega)
  have hdec := Nat.mod_add_div l (p+1)
  change l % (p+1)+(p+1)*q=l at hdec
  have hnext : l/p < q+p+1 := by
    apply (Nat.div_lt_iff_lt_mul hp).2
    calc
      l = l % (p+1)+(p+1)*q := hdec.symm
      _ = p*q+q+l % (p+1) := by ring
      _ < p*q+p^2+p := by omega
      _ = (q+p+1)*p := by ring
  omega

theorem no_short {p : ℕ} (hp : 1<p) (hpos : 0 < p) {r : ℕ}
    (hr : RawBad (E p hpos) (start p) (T p) r) : p^3 ≤ r := by
  by_contra! hshort
  obtain ⟨x,y,z,t,b,c,j,⟨hz,hzT⟩,⟨ht,htT⟩,hjx,hjy,hxy,hcost,hlen⟩ := hr
  let X : Run (E p hpos) (start p) x := ⟨z,b,hz⟩
  let Y : Run (E p hpos) (start p) y := ⟨t,c,ht⟩
  obtain ⟨ax,m,hx,_,_,hbc⟩ := classify hp hpos X hzT
  obtain ⟨ay,k,hy,_,_,hcc⟩ := classify hp hpos Y htT
  change Cost b x.length = _ at hbc
  change Cost c y.length = _ at hcc
  have hxL : x.length = m+2+p := by rw [hx,word_length]
  have hyL : y.length = k+2+p := by rw [hy,word_length]
  have hab : m≠k ∨ ax≠ay := by
    by_contra! hh
    obtain ⟨hm,ha⟩ := hh
    rw [← hm,← ha] at hcc
    rw [← hm] at hyL
    omega
  rw [hx,hy] at hxy
  have hj := common_bound hpos hxy (by simpa [← hx] using hjx)
    (by simpa [← hy] using hjy) hab
  let l := min m k
  change j ≤ l+2 at hj
  have hlm : l≤m := Nat.min_le_left _ _
  have hlk : l≤k := Nat.min_le_right _ _
  have hper (a : Bool) : 1<period p a := by cases a <;> simp [period] <;> omega
  have hmx := div_lip (period p ax) (hper ax) l m hlm
  have hmy : l/(period p ay) ≤ k/(period p ay) := Nat.div_le_div_right hlk
  have hclose := floor_close hpos (l:=l) (by omega)
  have hrev : l/(p+1) ≤ l/p := Nat.div_le_div_left (by omega) hpos
  simp only [hxL,hyL] at hlen
  have hnecessary : l/(period p ay) + (if ax then 0 else p) + (if ay then p else 0) <
      l/(period p ax) := by
    rw [hbc,hcc,hxL] at hcost
    cases ax <;> cases ay <;> simp_all <;> omega
  cases ax <;> cases ay <;> simp [period] at hnecessary <;> omega

theorem word_take_marker (p : ℕ) (a : Bool) (m : ℕ) :
    (Word p a m).take (m+2) = List.replicate (m+1) false ++ [true] := by
  let as := List.replicate (m+1) false ++ [true]
  have hlen : as.length = m+2 := by simp [as]
  have he : Word p a m = as ++ List.replicate p a := by simp [as,Word,List.append_assoc]
  rw [he, ← hlen, List.take_left]

theorem exists_bad {p : ℕ} (hp : 1<p) (hpos : 0<p) :
    ∃ r, RawBad (E p hpos) (start p) (T p) r := by
  let m := (2*p+1)*p*(p+1)
  let X := canonical hpos false m
  let Y := canonical hpos true m
  have hx := canonical_cost hp hpos false m
  have hy := canonical_cost hp hpos true m
  change Cost X.b (Word p false m).length = _ at hx
  change Cost Y.b (Word p true m).length = _ at hy
  have hm1 : m/p = (2*p+1)*(p+1) := by
    unfold m
    rw [show (2*p+1)*p*(p+1) = (2*p+1)*(p+1)*p by ring, Nat.mul_div_cancel _ hpos]
  have hm2 : m/(p+1) = (2*p+1)*p := Nat.mul_div_cancel _ (by omega)
  simp [period,hm1] at hx
  simp [period,hm2] at hy
  refine ⟨m+2+p,Word p false m,Word p true m,X.z,Y.z,X.b,Y.b,m+2,
    ⟨X.valid,canonical_final hpos false m⟩,⟨Y.valid,canonical_final hpos true m⟩,?_,?_,?_,?_,?_⟩
  · rw [word_length]; omega
  · rw [word_length]; omega
  · rw [word_take_marker,word_take_marker]
  · rw [hx,hy,word_length, show (2*p+1)*(p+1) = (2*p+1)*p+(2*p+1) by ring]
    omega
  · simp [word_length]


end CubicWitness.Lower

namespace CubicWitness

open Lower (Unambiguous)

variable {A B : Type}

def mapE (e : A ≃ B) (E : Trans A) : Trans B :=
  fun u a b v => E (e.symm u) a b (e.symm v)

def mapT (e : A ≃ B) (T : A → Prop) (v : B) : Prop := T (e.symm v)

theorem path_map_iff (e : A ≃ B) {E : Trans A} {s : A} {x : List Bool}
    {z : ℕ → B} {b : ℕ → Bool} :
    Path (mapE e E) (e s) x z b ↔ Path E s x (fun i => e.symm (z i)) b := by
  simp only [Path,mapE,Equiv.symm_apply_eq]

theorem path_map (e : A ≃ B) {E : Trans A} {s : A} {x : List Bool}
    {z : ℕ → A} {b : ℕ → Bool} (h : Path E s x z b) :
    Path (mapE e E) (e s) x (fun i => e (z i)) b :=
  (path_map_iff e).2 (by simpa only [Equiv.symm_apply_apply] using h)

theorem trim_map (e : A ≃ B) {E : Trans A} {s : A} {T : A → Prop}
    (h : Trimmed E s T) : Trimmed (mapE e E) (e s) (mapT e T) := by
  intro v
  obtain ⟨⟨x,z,b,hp,he⟩,⟨y,t,c,hq,ht⟩⟩ := h (e.symm v)
  refine ⟨⟨x,fun i => e (z i),b,path_map e hp,by simp [he]⟩,
    ⟨y,fun i => e (t i),c,?_,?_⟩⟩
  · simpa only [Equiv.apply_symm_apply] using path_map e hq
  · simpa [mapT] using ht

theorem unamb_map (e : A ≃ B) {E : Trans A} {s : A} {T : A → Prop}
    (h : Unambiguous E s T) : Unambiguous (mapE e E) (e s) (mapT e T) := by
  intro x z t b c hz ht
  obtain ⟨hS,hB⟩ := h x (fun i => e.symm (z i)) (fun i => e.symm (t i)) b c
    ⟨(path_map_iff e).1 hz.1,hz.2⟩ ⟨(path_map_iff e).1 ht.1,ht.2⟩
  exact ⟨fun i hi => e.symm.injective (hS i hi),hB⟩

theorem bad_map (e : A ≃ B) {E : Trans A} {s : A} {T : A → Prop} {r : ℕ} :
    RawBad (mapE e E) (e s) (mapT e T) r ↔ RawBad E s T r := by
  constructor
  · rintro ⟨x,y,z,t,b,c,j,⟨hz,hZ⟩,⟨ht,hT⟩,hr⟩
    exact ⟨x,y,fun i => e.symm (z i),fun i => e.symm (t i),b,c,j,
      ⟨(path_map_iff e).1 hz,hZ⟩,⟨(path_map_iff e).1 ht,hT⟩,hr⟩
  · rintro ⟨x,y,z,t,b,c,j,⟨hz,hZ⟩,⟨ht,hT⟩,hr⟩
    exact ⟨x,y,fun i => e (z i),fun i => e (t i),b,c,j,
      ⟨path_map e hz,by simpa [mapT] using hZ⟩,⟨path_map e ht,by simpa [mapT] using hT⟩,hr⟩

def Task (n : ℕ) (s : Fin n) (E : Trans (Fin n)) (T : Fin n → Prop)
    (bound : ℕ → Prop) (unique : Bool) : Prop :=
  Trimmed E s T ∧ (unique = true → Unambiguous E s T) ∧
    ∃ r, RawBad E s T r ∧ bound r ∧ ∀ j, RawBad E s T j → r ≤ j

theorem upper_part (n : ℕ) (s : Fin n) (E : Trans (Fin n)) (T : Fin n → Prop)
    (h : Task n s E T (fun _ => True) false) :
    Task n s E T (fun r => r ≤ 8*n^3) false := by
  obtain ⟨hT,hU,r,hr,_,hmin⟩ := h
  exact ⟨hT,hU,r,hr,raw_upper hT hr hmin,hmin⟩

theorem lower_part (p : ℕ) (hp : 2 ≤ p) : ∃ (n : ℕ) (s : Fin n), ∃ E T, n ≤ 6*p ∧
      Task n s E T (fun r => p^3 ≤ r) true := by
  classical
  have hp1 : 1<p := by omega
  have hpos : 0<p := by omega
  let n := Fintype.card (Lower.State p)
  let e : Lower.State p ≃ Fin n := Fintype.equivFin _
  have hn : n ≤ 6*p := by
    have hNC : n = 4*p+4 := by
      change Fintype.card
        (Unit ⊕ ((Σ a : Bool, Fin (Lower.period p a)) ⊕ (Bool × Fin (p+1)))) = _
      rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_sigma,Fintype.sum_bool]
      simp [Lower.period]
      omega
    omega
  let s := Lower.start p
  let E := Lower.E p hpos
  let T := Lower.T p
  have hGood : ∃ r, RawBad E s T r := Lower.exists_bad hp1 hpos
  have hr := Nat.find_spec hGood
  have hrl := Lower.no_short hp1 hpos hr
  refine ⟨n,e s,mapE e E,mapT e T,hn,
    trim_map e (Lower.trimmed hpos),fun _ => unamb_map e (Lower.unambiguous hp1 hpos),
    Nat.find hGood,(bad_map e).2 hr,hrl,?_⟩
  intro j hj
  exact Nat.find_min' hGood ((bad_map e).1 hj)

end CubicWitness

theorem Conjectures.Goldbach.TmCubicWitnessLabelledWalks : (by
  exact
    let task := fun (n : ℕ) (s : Fin n) (E : Fin n → Bool → Bool → Fin n → Prop)
        (T : Fin n → Prop) (bound : ℕ → Prop) (unique : Bool) =>
      let path := fun (u : Fin n) (x : List Bool) (z : ℕ → Fin n) (b : ℕ → Bool) =>
        z 0 = u ∧ ∀ i, (h : i < x.length) → E (z i) x[i] (b i) (z (i+1))
      let endPath := fun x z b => path s x z b ∧ T (z x.length)
      let cost := fun (x : List Bool) (b : ℕ → Bool) => ((List.range x.length).filter b).length
      let bad := fun r : ℕ =>
        ∃ (x y : List Bool) (z t : ℕ → Fin n) (b c : ℕ → Bool) (j : ℕ),
          endPath x z b ∧ endPath y t c ∧ j ≤ x.length ∧ j ≤ y.length ∧
          x.take j = y.take j ∧ cost x b + j > cost y c + x.length ∧
          max x.length y.length = r
      let trimmed := ∀ v, (∃ x z b, path s x z b ∧ z x.length = v) ∧
        (∃ x z b, path v x z b ∧ T (z x.length))
      let unamb := ∀ x z t b c, endPath x z b → endPath x t c →
        (∀ i, i ≤ x.length → z i = t i) ∧ (∀ i, i < x.length → b i = c i)
      trimmed ∧ (unique = true → unamb) ∧ ∃ r, bad r ∧ bound r ∧ ∀ j, bad j → r ≤ j
    (∀ (n : ℕ) (s : Fin n) E T, task n s E T (fun _ => True) false →
      task n s E T (fun r => r ≤ 8*n^3) false) ∧
    (∀ p : ℕ, 2 ≤ p → ∃ (n : ℕ) (s : Fin n), ∃ E T, n ≤ 6*p ∧
      task n s E T (fun r => p^3 ≤ r) true)) := by
  exact ⟨CubicWitness.upper_part,CubicWitness.lower_part⟩
