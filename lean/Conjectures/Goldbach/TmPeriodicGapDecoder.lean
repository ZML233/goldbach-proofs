import Mathlib
lemma traceInit (n : ℕ) (hn : 2 ≤ n) : let d := n.minFac; let k := (n-d)/2; 2 ≤ d ∧ d+2*k=n ∧ (k=0 ↔ n.Prime) := by
  have h := (Nat.minFac_prime (show n ≠ 1 by omega)).two_le
  have l := Nat.minFac_le (show 0 < n by omega)
  have ev : n.minFac = 2 ↔ 2 ∣ n := Nat.minFac_eq_two_iff n
  have par : 2 ∣ n.minFac → 2 ∣ n := fun e => dvd_trans e (Nat.minFac_dvd n)
  dsimp only
  refine ⟨h,by omega,?_,?_⟩
  · intro g
    have e : n.minFac = n := by omega
    exact e ▸ Nat.minFac_prime (show n ≠ 1 by omega)
  · intro p
    rw [Nat.Prime.minFac_eq p];simp
namespace PGap
abbrev notch := fun (n : ℕ) (y : ℤ) =>
      (n.minFac : ℤ)-1 ≤ y ∧ y ≤ (n:ℤ)-3 ∧ (y-((n.minFac:ℤ)-1)) % 2 = 0
def tape := fun (l : ℤ) (p q : ℕ) (i : ℤ) =>
      let t := i-l
      decide (0 ≤ t ∧ t ≤ (p:ℤ)+q+2 ∧ t ≠ (p:ℤ)+1 ∧
        ¬ notch p t ∧ ¬ notch q (t-((p:ℤ)+2)))
def hole := fun (f : ℤ → Bool) (i : ℤ) =>
      f i = false ∧ f (i-1) = true ∧ f (i+1) = true
def four := fun (f : ℤ → Bool) (i : ℤ) =>
      hole f i ∧ f (i-4) = false ∧ f (i-3) = true ∧ f (i-2) = true
def candidate := fun (f : ℤ → Bool) (i : ℤ) =>
      four f i ∨ (hole f i ∧ ∀ j, hole f j → i ≤ j)
def sep := fun (f : ℤ → Bool) (i : ℤ) =>
      candidate f i ∧ ∀ j, candidate f j → j ≤ i
private lemma props (p : ℕ) (hp : 2 ≤ p) :
    2 ≤ p.minFac ∧ (p.minFac = 2 ∨ 5 ≤ p.minFac ∨ p.minFac = 3) ∧
    (p.Prime ↔ p.minFac = p) ∧ (p-p.minFac) % 2 = 0 ∧ p.minFac ≤ p := by
  have h := traceInit p hp
  dsimp only at h
  have ne : p.minFac ≠ 4 := by
    have t := Nat.minFac_prime (show p ≠ 1 by omega)
    intro e;rw [e] at t;exact (by decide : ¬Nat.Prime 4) t
  exact ⟨h.1,by omega,by rw [Nat.prime_def_minFac];omega,by omega,by omega⟩

variable {p q : ℕ} {l : ℤ}
set_option maxHeartbeats 2000000 in
lemma holes (l : ℤ) (hp : 2 ≤ p) (hq : 2 ≤ q) (i : ℤ) :
    hole (tape l p q) i ↔ i=l+p+1 ∨ notch p (i-l) ∨ notch q (i-l-(p+2)) := by
  have a := (props p hp).1
  have b := (props q hq).1
  simp only [hole,tape,notch,decide_eq_true_eq,decide_eq_false_iff_not]
  omega
set_option maxHeartbeats 4000000 in
lemma fours (l : ℤ) (hp : 2 ≤ p) (hq : 2 ≤ q) (i : ℤ) :
    four (tape l p q) i ↔ i=l+p+1 ∧ (p=2 ∨ ¬p.Prime) := by
  obtain ⟨a,_,e,r,h⟩ := props p hp
  obtain ⟨b,t,_,_,_⟩ := props q hq
  rw [four,holes l hp hq,e]
  simp only [tape,notch,decide_eq_true_eq,decide_eq_false_iff_not]
  constructor
  · rintro ⟨g,k,m,n⟩
    rcases g with g|g|g <;> omega
  · rintro ⟨g,k⟩
    exact ⟨Or.inl g,by omega,by omega,by omega⟩
lemma seps (l : ℤ) (hp : 2 ≤ p) (hq : 2 ≤ q) (i : ℤ) :
    sep (tape l p q) i ↔ i=l+p+1 := by
  have b := (props q hq).1
  have hb : candidate (tape l p q) (l+p+1) := by
    by_cases e : p.Prime
    · refine Or.inr ⟨(holes l hp hq _).mpr (Or.inl rfl),?_⟩
      intro j hj
      rw [holes l hp hq] at hj
      simp only [notch,e.minFac_eq] at hj
      omega
    · exact Or.inl ((fours l hp hq _).mpr ⟨rfl,Or.inr e⟩)
  have le (j) (hj : candidate (tape l p q) j) : j ≤ l+p+1 := by
    rcases hj with h|h
    · exact ((fours l hp hq _).mp h).1.le
    · exact h.2 _ ((holes l hp hq _).mpr (Or.inl rfl))
  exact ⟨fun h => le_antisymm (le i h.1) (h.2 _ hb),fun e => e.symm ▸ (show sep (tape l p q) (l+p+1) from ⟨hb,le⟩)⟩
lemma edges (l : ℤ) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    tape l p q l = true ∧ tape l p q (l+p+q+2) = true := by
  have a := (props p hp).1
  have b := (props q hq).1
  simp only [tape,notch,decide_eq_true_eq]
  constructor <;> omega

set_option maxHeartbeats 2500000 in
lemma exampleP (m : ℕ) (pm : m.Prime) (hm : 5 ≤ m) :
      let f := tape (-2) m (m^2-m)
      let g := tape 0 (m^2) 3
      let b := (m:ℤ)-1
      sep f b ∧ hole g b ∧ ¬ sep g b ∧
      (∀ i, 0 ≤ i → i ≤ (m:ℤ)^2+1 → f i = g i) ∧
      f (-1) ≠ g (-1) ∧ f ((m:ℤ)^2+2) ≠ g ((m:ℤ)^2+2) := by
  have big : 2*m+5 ≤ m^2 := by nlinarith
  have ev : 2 ∣ m^2-m := by
    rw [sq,show m*m-m = m*(m-1) by rw [Nat.mul_sub,Nat.mul_one]]
    rcases Nat.even_or_odd m with e|e
    · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp e) _
    · obtain ⟨k,g⟩ := e
      exact dvd_mul_of_dvd_right (by omega) _
  have mf := (Nat.minFac_eq_two_iff _).mpr ev
  have mf' : (m^2).minFac = m := (Nat.pow_minFac (by decide : 2 ≠ 0)).trans pm.minFac_eq
  have cast : (m:ℤ)^2 = (↑(m^2:ℕ) : ℤ) := by simp
  dsimp only
  rw [seps _ (by omega) (by omega),holes _ (by omega) (by omega),seps _ (by omega) (by omega)]
  refine ⟨by omega,Or.inr (Or.inl ?_),by omega,?_,?_,?_⟩
  · unfold notch;rw [mf'];omega
  · intro i hi hi'
    simp only [tape,notch,mf,mf',pm.minFac_eq,decide_eq_decide]
    omega
  · simp only [tape,notch,mf,mf',Nat.prime_three.minFac_eq,pm.minFac_eq,ne_eq,decide_eq_decide]
    omega
  · rw [cast]
    have v : tape (-2) m (m^2-m) ((↑(m^2:ℕ):ℤ)+2) = false := by
      simp only [tape,decide_eq_false_iff_not]
      omega
    have w : tape 0 (m^2) 3 ((↑(m^2:ℕ):ℤ)+2) = true := by
      simp only [tape,notch,decide_eq_true_eq,Nat.prime_three.minFac_eq]
      omega
    rw [v,w];decide
end PGap
open PGap
set_option maxHeartbeats 3500000 in
theorem Conjectures.Goldbach.TmPeriodicGapDecoder : (by
  classical
  exact
    let notch := fun (n : ℕ) (y : ℤ) =>
      (n.minFac : ℤ)-1 ≤ y ∧ y ≤ (n:ℤ)-3 ∧ (y-((n.minFac:ℤ)-1)) % 2 = 0
    let tape := fun (l : ℤ) (p q : ℕ) (i : ℤ) =>
      let t := i-l
      decide (0 ≤ t ∧ t ≤ (p:ℤ)+q+2 ∧ t ≠ (p:ℤ)+1 ∧
        ¬ notch p t ∧ ¬ notch q (t-((p:ℤ)+2)))
    let hole := fun (f : ℤ → Bool) (i : ℤ) =>
      f i = false ∧ f (i-1) = true ∧ f (i+1) = true
    let four := fun (f : ℤ → Bool) (i : ℤ) =>
      hole f i ∧ f (i-4) = false ∧ f (i-3) = true ∧ f (i-2) = true
    let candidate := fun (f : ℤ → Bool) (i : ℤ) =>
      four f i ∨ (hole f i ∧ ∀ j, hole f j → i ≤ j)
    let sep := fun (f : ℤ → Bool) (i : ℤ) =>
      candidate f i ∧ ∀ j, candidate f j → j ≤ i
    (∀ (l : ℤ) (p q : ℕ), 2 ≤ p → 2 ≤ q →
      let f := tape l p q
      let b := l+p+1
      let e := b+q+1
      (∀ i, four f i ↔ i=b ∧ (p=2 ∨ ¬ p.Prime)) ∧
      (∀ i, sep f i ↔ i=b) ∧
      (p.Prime ↔ ¬ ∃ i < b, hole f i) ∧
      (q.Prime ↔ ¬ ∃ i > b, hole f i) ∧
      (¬ q.Prime ↔ f (e-3) = false ∧ f (e-5) = false) ∧
      (∀ (r : ℤ) (u v : ℕ), 2 ≤ u → 2 ≤ v →
        tape r u v = f → r=l ∧ u=p ∧ v=q)) ∧
    (∀ m : ℕ, m.Prime → 5 ≤ m →
      let f := tape (-2) m (m^2-m)
      let g := tape 0 (m^2) 3
      let b := (m:ℤ)-1
      sep f b ∧ hole g b ∧ ¬ sep g b ∧
      (∀ i, 0 ≤ i → i ≤ (m:ℤ)^2+1 → f i = g i) ∧
      f (-1) ≠ g (-1) ∧ f ((m:ℤ)^2+2) ≠ g ((m:ℤ)^2+2)) ∧
    (∀ R : ℕ, ¬ ∃ D : (ℤ → Bool) → ℤ → Prop,
      (∀ f g i, (∀ j : ℤ, i-R ≤ j → j ≤ i+R → f j = g j) → (D f i ↔ D g i)) ∧
      ∀ (l : ℤ) (p q : ℕ), 2 ≤ p → 2 ≤ q → ∀ i, (D (tape l p q) i ↔ i=l+p+1))) := by
  intro no ta ho fo ca se
  refine ⟨?_,exampleP,?_⟩
  · intro l p q hp hq f b e
    refine ⟨fours l hp hq,seps l hp hq,?_,?_,?_,?_⟩
    · change p.Prime ↔ ¬ ∃ i < l+p+1, hole (tape l p q) i
      obtain ⟨a,_,eq,r,h⟩ := props p hp
      have g := (props q hq).1
      rw [eq]
      constructor
      · rintro ep ⟨i,hi,hh⟩
        rw [holes l hp hq] at hh
        simp only [notch] at hh
        omega
      · contrapose!
        intro np
        refine ⟨l+p-3,by omega,(holes l hp hq _).mpr (Or.inr (Or.inl ?_))⟩
        unfold notch;omega
    · change q.Prime ↔ ¬ ∃ i > l+p+1, hole (tape l p q) i
      obtain ⟨a,_,eq,r,h⟩ := props q hq
      rw [eq]
      constructor
      · rintro ep ⟨i,hi,hh⟩
        rw [holes l hp hq] at hh
        simp only [notch] at hh
        omega
      · contrapose!
        intro np
        refine ⟨l+p+q-1,by omega,(holes l hp hq _).mpr (Or.inr (Or.inr ?_))⟩
        unfold notch;omega
    · change ¬ q.Prime ↔ tape l p q (l+p+1+q+1-3) = false ∧ tape l p q (l+p+1+q+1-5) = false
      obtain ⟨a,_,eq,r,h⟩ := props q hq
      have g := (props p hp).1
      rw [eq]
      have g4 : q.minFac ≠ q → q = 4 ∨ q.minFac+4 ≤ q := by
        intro ne
        have sq := Nat.minFac_sq_le_self (show 0 < q by omega) (mt eq.mp ne)
        by_cases u : q.minFac = 2
        · omega
        · right;nlinarith [show 3 ≤ q.minFac by omega]
      simp only [tape,notch,decide_eq_false_iff_not]
      omega
    · intro r u v hu hv h
      change tape r u v = tape l p q at h
      have a := (edges l hp hq).1
      have t := (edges r hu hv).1
      have c := (edges l hp hq).2
      have d := (edges r hu hv).2
      have s := (seps r hu hv _).mpr rfl
      rw [h,seps l hp hq] at s
      rw [← h] at a c
      rw [h] at t d
      simp only [tape,decide_eq_true_eq] at a t c d
      omega
  · rintro R ⟨D,loc,ok⟩
    obtain ⟨m,hm,pm⟩ := Nat.exists_infinite_primes (R+5)
    have big : 2*m+5 ≤ m^2 := by nlinarith
    have cast : (m:ℤ)^2 = (↑(m^2:ℕ) : ℤ) := by simp
    have eq := (exampleP m pm (by omega)).2.2.2.1
    have e := loc (tape (-2) m (m^2-m)) (tape 0 (m^2) 3) ((m:ℤ)-1)
      (fun j hj hj' => eq j (by omega) (by omega))
    have o : ∀ l p q, 2 ≤ p → 2 ≤ q → ∀ i, D (tape l p q) i ↔ i=l+p+1 := ok
    rw [o _ _ _ (by omega) (by omega),o _ _ _ (by omega) (by omega)] at e
    omega
