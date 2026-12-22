import Mathlib

/- Prove exact binary predecessor coding and compress certified traces via their first visits. -/

section
namespace BC
variable {k : ℕ}
abbrev C (k : ℕ) := Fin k × (ℤ → Bool)
abbrev S (k : ℕ) := Fin k × Bool
abbrev A (k : ℕ) := Bool × Bool × Fin k
abbrev M (k : ℕ) := S k → Option (A k)
abbrev X (k : ℕ) := Fin k × ℕ × ℕ
abbrev P (k : ℕ) := Finset (S k × A k)
def decode (x : X k) : C k :=
  (x.1,fun i : ℤ => if i < 0 then x.2.1.testBit (-i-1).toNat else x.2.2.testBit i.toNat)
def act (z : X k) (r : Bool) : A k :=
  (if r then z.2.1.testBit 0 else z.2.2.testBit 1,r,z.1)
def prev (z : X k) (u : S k) (r : Bool) : X k :=
  let l := z.2.1
  let m := z.2.2
  let a := u.2.toNat
  if r then (u.1,l/2,2*m+a) else (u.1,2*l+m % 2,2*(m/4)+a)
def step (T : M k) (x : C k) :=
  (T (x.1,x.2 0)).map fun (b,r,s) =>
    let d : ℤ := if r then 1 else -1
    (s,fun i : ℤ => if i+d = 0 then b else x.2 (i+d))
def run (T : M k) (x : C k) (t : ℕ) :=
  Nat.rec (motive := fun _ => Option (C k)) (some x) (fun _ z => z.bind (step T)) t
def sees (T : M k) (U : P k) := ∀ v ∈ U, T v.1 = some v.2
def small (L : S k → Finset (A k)) (u : S k) (a : A k) (V : P k) :=
  if (L u).card = 1 then V else insert (u,a) V
theorem first (T : M k) (x : C k) (j : ℕ) :
    run T x (j+1) = (step T x).bind (fun z => run T z j) := by
  induction j with
  | zero => change step T x = _; cases step T x <;> rfl
  | succ j ih =>
    change (run T x (j+1)).bind _ = _
    rw [ih]
    cases step T x <;> rfl
theorem front (T : M k) (x y : C k) (j : ℕ) :
    run T x (j+1) = some y ↔ ∃ z, step T x = some z ∧ run T z j = some y := by
  rw [first]
  cases step T x <;> simp
end BC
end

section
namespace BC
variable {k : ℕ}

private lemma tail_bit (n i : ℕ) (b : Bool) :
    (2*n+b.toNat).testBit (i+1) = n.testBit i := by
  rw [Nat.testBit_add_one,show (2*n+b.toNat)/2 = n by cases b <;> simp; omega]

theorem tape (z : X k) (u : S k) (r : Bool) :
    decode (prev z u r) = (u.1,fun i : ℤ => if i = 0 then u.2 else
      (decode z).2 (i-(if r then 1 else -1 : ℤ))) := by
  cases r <;> refine Prod.ext rfl (funext fun i => ?_) <;> simp only [prev,decode,Bool.false_eq_true,ite_false,ite_true]
  · by_cases hi : i = 0
    · subst i; simp; cases u.2 <;> decide
    by_cases hu : i = -1
    · subst i; norm_num [Nat.testBit_zero]
    by_cases hn : i < 0
    · rw [ite_eq_right hi,ite_eq_left hn,ite_eq_left (by omega : i- -1 < 0),
        show (-i-1).toNat = (-(i- -1)-1).toNat+1 by omega,Nat.testBit_add_one,
        show (2*z.2.1+z.2.2 % 2)/2 = z.2.1 by omega]
    · rw [ite_eq_right hi,ite_eq_right hn,ite_eq_right (by omega : ¬i- -1 < 0),
        show i.toNat = (i.toNat-1)+1 by omega,tail_bit,
        show (i- -1).toNat = ((i.toNat-1)+1)+1 by omega,
        Nat.testBit_add_one,Nat.testBit_add_one,Nat.div_div_eq_div_mul]
  · by_cases hi : i = 0
    · subst i; simp; cases u.2 <;> decide
    by_cases hn : i < 0
    · rw [ite_eq_right hi,ite_eq_left hn,ite_eq_left (by omega : i-1 < 0),
        Nat.testBit_div_two, show (-i-1).toNat+1 = (-(i-1)-1).toNat by omega]
    · rw [ite_eq_right hi,ite_eq_right hn,ite_eq_right (by omega : ¬i-1 < 0),
        show i.toNat = (i-1).toNat+1 by omega,tail_bit]
end BC
end

section
namespace BC
variable {k : ℕ}
theorem inj : Function.Injective (@decode k) := by
  intro x y h
  have hf := congrArg Prod.fst h
  have ht : ∀ i, (decode x).2 i = (decode y).2 i := fun i => congrArg (fun c : C k => c.2 i) h
  refine Prod.ext hf (Prod.ext ?_ ?_) <;> apply Nat.eq_of_testBit_eq <;> intro i
  · have he := ht (-(i:ℤ)-1)
    simp only [decode, ite_eq_left (show -(i:ℤ)-1 < 0 by omega), show (-(-(i:ℤ)-1)-1).toNat = i by omega] at he
    exact he
  simpa only [decode,ite_eq_right (show ¬ (i:ℤ)<0 by omega),Int.toNat_natCast] using ht i
theorem stepEquiv
    (tape : ∀ (z : X k) (u : S k) (r : Bool), decode (prev z u r) =
      (u.1,fun i : ℤ => if i = 0 then u.2 else (decode z).2 (i-(if r then 1 else -1 : ℤ))))
    (x : C k) (z : X k) (T : M k) :
    step T x = some (decode z) ↔
      ∃ u r, T u = some (act z r) ∧ x = decode (prev z u r) := by
  have ha : ∀ r : Bool, act z r = ((decode z).2 (-(if r then 1 else -1 : ℤ)),r,(decode z).1) := by
    intro r; cases r <;> norm_num [decode,act]
  simp_rw [ha,tape]
  generalize decode z = w
  constructor
  · intro hs
    unfold step at hs
    obtain ⟨⟨b,r,s⟩,ht,rfl⟩ := Option.map_eq_some_iff.mp hs
    refine ⟨(x.1,x.2 0),r,?_,?_⟩
    · simpa using ht
    refine Prod.ext rfl ?_
    funext i
    by_cases hi : i = 0 <;> simp [hi]
  · rintro ⟨u,r,ht,rfl⟩
    let d : ℤ := if r then 1 else -1
    unfold step
    simp only [ite_true,Prod.mk.eta,ht,Option.map_some]
    refine congrArg some (Prod.ext rfl ?_)
    funext i
    change (if i+d = 0 then w.2 (-d) else (if i+d = 0 then u.2 else w.2 (i+d-d))) = w.2 i
    by_cases hi : i+d = 0
    · rw [ite_eq_left hi,show -d = i by omega]
    simp [hi]
end BC
end

section
namespace BC
variable {k : ℕ}

private lemma radd (T : M k) (x : C k) (i j : ℕ) :
    run T x (i+j) = (run T x i).bind (fun z => run T z j) := by
  induction j with
  | zero => simp [show ∀ z, run T z 0 = some z from fun _ => rfl]
  | succ j ih =>
    change (run T x (i+j)).bind _ = _
    rw [ih]
    cases run T x i <;> rfl

theorem short (T : M k) (x y : C k) (D : Finset (X k)) (t : ℕ) (ht : run T x t = some y)
    (hc : ∀ w i, run T w i = some y → ∃ z ∈ D, w = decode z) :
    ∃ j ≤ t, j < D.card ∧ run T x j = some y := by
  classical
  have he : ∃ j, run T x j = some y := ⟨t,ht⟩
  let j := Nat.find he
  have hj : run T x j = some y := Nat.find_spec he
  refine ⟨j,Nat.find_min' he ht,?_,hj⟩
  have hrep (i : Fin (j+1)) :
      ∃ z : ↥D, run T x i = some (decode z.val) ∧ run T (decode z.val) (j-i) = some y := by
    have h := hj
    rw [show j = i.val + (j-i.val) by omega,radd] at h
    obtain ⟨w,hi,hw⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z,hz,rfl⟩ := hc w _ hw
    exact ⟨⟨z,hz⟩,hi,hw⟩
  choose f h1 h2 using hrep
  have hin (i l : Fin (j+1)) (eq : f i = f l) : l.val ≤ i.val := by
    have h : run T x (i.val + (j-l.val)) = some y := by
      rw [radd,h1,eq,Option.bind_some,h2]
    have hmin : j ≤ i.val + (j-l.val) := Nat.find_min' he h
    omega
  have hf : Function.Injective f := fun i l eq => Fin.ext (le_antisymm (hin l i eq.symm) (hin i l eq))
  simpa using Fintype.card_le_of_injective f hf

end BC
end

section
namespace BC
variable {k : ℕ}
theorem reach (L : S k → Finset (A k)) (Y : X k) (W : Finset (X k × P k))
    (hY : (Y,∅) ∈ W)
    (hW : ∀ z V, (z,V) ∈ W → ∀ (u : S k) (r : Bool),
      let a := act z r
      a ∈ L u → (∀ c, (u,c) ∈ V → c = a) →
      ∃ U, (prev z u r,U) ∈ W ∧ U ⊆ small L u a V)
    (he : ∀ (x : C k) (z : X k) (T : M k), step T x = some (decode z) ↔
      ∃ u r, T u = some (act z r) ∧ x = decode (prev z u r))
    (T : M k) (hT : ∀ u a, T u = some a → a ∈ L u) :
    ∀ (x : C k) (t : ℕ), run T x t = some (decode Y) →
      ∃ z U, (z,U) ∈ W ∧ x = decode z ∧ sees T U := by
  intro x t
  induction t generalizing x with
  | zero =>
    intro h
    exact ⟨Y,∅,hY,Option.some.inj h,by simp [sees]⟩
  | succ t ih =>
    intro h
    obtain ⟨y,hs,hr⟩ := (front _ _ _ _).mp h
    obtain ⟨z,V,hv,rfl,hc⟩ := ih y hr
    obtain ⟨u,r,hu,hx⟩ := (he _ _ _).mp hs
    obtain ⟨U,hU,hsu⟩ := hW z V hv u r (hT _ _ hu)
      (fun c hcv => Option.some.inj ((hc _ hcv).symm.trans hu))
    refine ⟨_,U,hU,hx,?_⟩
    intro v hvi
    have hsm := hsu hvi
    unfold small at hsm
    split at hsm
    · exact hc _ hsm
    rcases Finset.mem_insert.mp hsm with rfl|hh
    · exact hu
    exact hc _ hh
end BC
end

section
theorem Conjectures.Goldbach.TmBinaryConeCertificate : (by
  classical
  exact
    ∀ (k : ℕ),
    let S := Fin k × Bool
    let A := Bool × Bool × Fin k
    let X := Fin k × ℕ × ℕ
    let P := Finset (S × A)
    let C := Fin k × (ℤ → Bool)
    let decode := fun x : X =>
      (x.1,fun i : ℤ => if i < 0 then x.2.1.testBit (-i-1).toNat else x.2.2.testBit i.toNat)
    let act := fun (z : X) (r : Bool) =>
      (if r then z.2.1.testBit 0 else z.2.2.testBit 1,r,z.1)
    let prev := fun (z : X) (u : S) (r : Bool) =>
      let l := z.2.1
      let m := z.2.2
      let a := u.2.toNat
      if r then (u.1,l/2,2*m+a) else (u.1,2*l+m % 2,2*(m/4)+a)
    let step := fun (T : S → Option A) (x : C) =>
      (T (x.1,x.2 0)).map fun (b,r,s) =>
        let d : ℤ := if r then 1 else -1
        (s,fun i : ℤ => if i+d = 0 then b else x.2 (i+d))
    let run := fun (T : S → Option A) (x : C) (t : ℕ) =>
      Nat.rec (motive := fun _ => Option C) (some x) (fun _ y => y.bind (step T)) t
    ∀ (L : S → Finset A) (Y : X) (W : Finset (X × P)),
    let ok := fun (T : S → Option A) => ∀ u a, T u = some a → a ∈ L u
    let sees := fun (T : S → Option A) (U : P) => ∀ v ∈ U, T v.1 = some v.2
    let small := fun (u : S) (a : A) (V : P) =>
      if (L u).card = 1 then V else insert (u,a) V
    (Y,∅) ∈ W →
    (∀ z V, (z,V) ∈ W → ∀ (u : S) (r : Bool),
      let a := act z r
      a ∈ L u → (∀ c, (u,c) ∈ V → c = a) →
      ∃ U, (prev z u r,U) ∈ W ∧ U ⊆ small u a V) →
    (Function.Injective decode ∧
      (∀ (x : C) (z : X) (T : S → Option A),
        step T x = some (decode z) ↔
          ∃ u r, T u = some (act z r) ∧ x = decode (prev z u r)) ∧
      ∀ (T : S → Option A), ok T → ∀ (x : C) (t : ℕ),
        run T x t = some (decode Y) →
        (∃ z U, (z,U) ∈ W ∧ x = decode z ∧ sees T U) ∧
        ∃ j ≤ t, j < (W.image Prod.fst).card ∧ run T x j = some (decode Y))) := by
  classical
  intro k S A X P C decode act prev step run L Y W ok sees small hY hW
  have he := @BC.stepEquiv k BC.tape
  refine ⟨BC.inj,he,?_⟩
  intro T hT x t hr
  have hh := BC.reach L Y W hY hW he T hT
  refine ⟨hh x t hr, BC.short T x (decode Y) (W.image Prod.fst) t hr ?_⟩
  intro w i hw
  obtain ⟨z,U,hU,hz,_⟩ := hh w i hw
  exact ⟨z,Finset.mem_image.mpr ⟨(z,U),hU,rfl⟩,hz⟩
end
