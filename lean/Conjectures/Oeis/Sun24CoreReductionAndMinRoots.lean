import Mathlib
namespace SunCore
def valid (n : ℕ) : Prop :=
  ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ z ≤ w ∧ IsSquare x ∧ IsSquare (x + 24 * y)

def uniqueRoot (N a0 : ℕ) : Prop :=
  valid N ∧ ∀ x y z w : ℕ, N = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 → z ≤ w →
    IsSquare x → IsSquare (x + 24 * y) → x = a0 ^ 2

def checkRoot (N a0 : ℕ) : Prop :=
  ∀ a : Fin 7, a.val ≠ a0 → ∀ b : Fin 33,
    let x := a.val ^ 2
    let y := (b.val ^ 2 - x) / 24
    x + 24 * y = b.val ^ 2 →
    ∀ z : Fin 30, let m := x ^ 2 + y ^ 2 + z.val ^ 2
    N ≠ m + (Nat.sqrt (N - m)) ^ 2

instance (N a0 : ℕ) : Decidable (checkRoot N a0) := by unfold checkRoot; infer_instance


theorem rootChecks : checkRoot 8 0 ∧ checkRoot 12 1 ∧ checkRoot 24 2 ∧
      checkRoot 191 3 ∧ checkRoot 1752 4 ∧ checkRoot 1724 5 := by
  decide +kernel

lemma residues (x : ℕ) :
    (x^2 % 16 = 0 ∧ 4 ∣ x) ∨ x^2 % 16 = 1 ∨ x^2 % 16 = 4 ∨ x^2 % 16 = 9 := by
  rw [Nat.pow_mod]
  have h : x % 16 < 16 := Nat.mod_lt _ (by decide)
  interval_cases r : x % 16 <;> norm_num <;> omega

lemma fourth (a : ℕ) : (a*a)^2 % 16 = 0 ∨ (a*a)^2 % 16 = 1 := by
  rw [← sq,← pow_mul,Nat.pow_mod]
  have h : a % 16 < 16 := Nat.mod_lt _ (by decide)
  interval_cases r : a % 16 <;> norm_num

lemma divfour {n x y z w : ℕ} (h : 16*n = x^2+y^2+z^2+w^2) (hx : IsSquare x) :
    4 ∣ x ∧ 4 ∣ y ∧ 4 ∣ z ∧ 4 ∣ w := by
  obtain ⟨a,rfl⟩ := hx
  have h1 := residues (a*a)
  have h2 := residues y
  have h3 := residues z
  have h4 := residues w
  have h5 := fourth a
  omega

lemma sqdiv {x : ℕ} (h : IsSquare (4*x)) : IsSquare x := by
  obtain ⟨a,ha⟩ := h
  have hb : 2 ∣ a := by
    have hh : 2 ∣ a*a := by omega
    exact (Nat.prime_two.dvd_mul.mp hh).elim id id
  obtain ⟨b,rfl⟩ := hb
  exact ⟨b,by nlinarith⟩

lemma shrink {n x y z w : ℕ} (h : 16*n = x^2+y^2+z^2+w^2)
    (hx : IsSquare x) (hy : IsSquare (x+24*y)) :
    ∃ a b c d, x = 4*a ∧ y = 4*b ∧ z = 4*c ∧ w = 4*d ∧
      n = a^2+b^2+c^2+d^2 ∧ IsSquare a ∧ IsSquare (a+24*b) := by
  obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩,⟨d,rfl⟩⟩ := divfour h hx
  refine ⟨a,b,c,d,rfl,rfl,rfl,rfl,by nlinarith,sqdiv hx,sqdiv ?_⟩
  rwa [show 4*(a+24*b)=4*a+24*(4*b) by ring]


lemma scaling (k n : ℕ) (h : valid n) : valid (k^4*n) := by
  obtain ⟨x,y,z,w,rfl,hz,⟨a,ha⟩,⟨b,hb⟩⟩ := h
  refine ⟨k^2*x,k^2*y,k^2*z,k^2*w,by ring,Nat.mul_le_mul_left _ hz,
    ⟨k*a,by rw [ha]; ring⟩,⟨k*b,?_⟩⟩
  calc
    _ = k^2*(x+24*y) := by ring
    _ = _ := by rw [hb]; ring

lemma reduce (n : ℕ) : valid (16*n) ↔ valid n := by
  constructor
  · rintro ⟨x,y,z,w,h,hz,hx,hy⟩
    obtain ⟨a,b,c,d,_,_,hz',hw,h',ha,hb⟩ := shrink h hx hy
    exact ⟨a,b,c,d,h',by omega,ha,hb⟩
  · exact scaling 2 n

lemma assemble (h : ∀ n : ℕ, 1 ≤ n → ¬ 16 ∣ n → valid n) (n : ℕ) : valid n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      exact ⟨0,0,0,0,rfl,le_rfl,⟨0,rfl⟩,⟨0,rfl⟩⟩
    by_cases hd : 16 ∣ n
    · obtain ⟨m,rfl⟩ := hd
      exact (reduce m).mpr (ih m (by omega))
    exact h n (by omega) hd

lemma obstruction (k : ℕ) : ¬ ∃ x y z w : ℕ,
      16 ^ k = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare x ∧ IsSquare (x + 24 * y) ∧ 0 < y := by
  induction k with
  | zero =>
    rintro ⟨x,y,z,w,h,_,⟨b,hb⟩,hy⟩
    rw [pow_zero] at h
    have h1 : y = 1 := by nlinarith
    have h0 : x = 0 := by nlinarith
    rw [h0,h1] at hb
    by_cases hl : b ≤ 4 <;> nlinarith
  | succ k ih =>
    rintro ⟨x,y,z,w,h,hx,hy,hpos⟩
    rw [pow_succ'] at h
    obtain ⟨a,b,c,d,_,hb,_,_,h',ha,hb'⟩ := shrink h hx hy
    exact ih ⟨a,b,c,d,h',ha,hb',by omega⟩

lemma unique {N a0 : ℕ} (hn : N ≤ 1752) (hc : checkRoot N a0) (hv : valid N) :
    uniqueRoot N a0 := by
  refine ⟨hv,?_⟩
  rintro x y z w h hzw ⟨a,ha⟩ ⟨b,hb⟩
  have hx : x ≤ 41 := by nlinarith
  have hy : y ≤ 41 := by nlinarith
  have hz : z < 30 := by nlinarith
  have ha' : a < 7 := by nlinarith
  have hb' : b < 33 := by nlinarith
  rw [← sq] at ha hb
  by_cases hh : a = a0
  · exact ha.trans (by rw [hh])
  have hcheck := hc ⟨a,ha'⟩ hh ⟨b,hb'⟩
  dsimp only at hcheck
  rw [← ha, show (b^2-x)/24=y by omega] at hcheck
  have he := hcheck hb ⟨z,hz⟩
  dsimp only at he
  rw [show N-(x^2+y^2+z^2)=w^2 by omega,Nat.sqrt_eq'] at he
  exact (he h).elim

lemma examples : uniqueRoot 8 0 ∧ uniqueRoot 12 1 ∧ uniqueRoot 24 2 ∧
      uniqueRoot 191 3 ∧ uniqueRoot 1752 4 ∧ uniqueRoot 1724 5 := by
  obtain ⟨a,b,c,d,e,f⟩ := rootChecks
  exact ⟨unique (by decide) a ⟨0,0,2,2,rfl,by decide,⟨0,rfl⟩,⟨0,rfl⟩⟩,
    unique (by decide) b ⟨1,1,1,3,rfl,by decide,⟨1,rfl⟩,⟨5,rfl⟩⟩,
    unique (by decide) c ⟨4,0,2,2,rfl,by decide,⟨2,rfl⟩,⟨2,rfl⟩⟩,
    unique (by decide) d ⟨9,3,1,10,rfl,by decide,⟨3,rfl⟩,⟨9,rfl⟩⟩,
    unique (by decide) e ⟨16,2,14,36,rfl,by decide,⟨4,rfl⟩,⟨8,rfl⟩⟩,
    unique (by decide) f ⟨25,1,3,33,rfl,by decide,⟨5,rfl⟩,⟨7,rfl⟩⟩⟩
end SunCore

theorem sunCore : (by
  classical
  exact
    let A : ℕ → Prop := fun n =>
      ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ z ≤ w ∧ IsSquare x ∧ IsSquare (x + 24 * y)
    let OnlyRoot : ℕ → ℕ → Prop := fun N a0 =>
      A N ∧ ∀ x y z w : ℕ, N = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 → z ≤ w →
        IsSquare x → IsSquare (x + 24 * y) → x = a0 ^ 2
    (∀ n : ℕ, A (16 * n) ↔ A n) ∧
    (∀ k n : ℕ, A n → A (k ^ 4 * n)) ∧
    ((∀ n : ℕ, 1 ≤ n → ¬ (16 ∣ n) → A n) → ∀ n : ℕ, A n) ∧
    ((∃ N0 : ℕ, (∀ n : ℕ, N0 ≤ n → ¬ (16 ∣ n) → A n) ∧
        (∀ n : ℕ, 1 ≤ n → n < N0 → ¬ (16 ∣ n) → A n)) → ∀ n : ℕ, A n) ∧
    (∀ k : ℕ, 1 ≤ k → ¬ ∃ x y z w : ℕ,
      16 ^ k = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare x ∧ IsSquare (x + 24 * y) ∧ 0 < y) ∧
    (OnlyRoot 8 0 ∧ OnlyRoot 12 1 ∧ OnlyRoot 24 2 ∧
      OnlyRoot 191 3 ∧ OnlyRoot 1752 4 ∧ OnlyRoot 1724 5)) := by
  classical
  refine ⟨SunCore.reduce,SunCore.scaling,SunCore.assemble,?_,
    fun k _ => SunCore.obstruction k,SunCore.examples⟩
  rintro ⟨N,hbig,hsmall⟩
  apply SunCore.assemble
  intro n hn hd
  rcases le_or_gt N n with h|h
  · exact hbig n h hd
  · exact hsmall n hn h hd


theorem Conjectures.Oeis.Sun24CoreReductionAndMinRoots : (
by
  classical
  exact
    let A : ℕ → Prop := fun n =>
      ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ z ≤ w ∧ IsSquare x ∧ IsSquare (x + 24 * y)
    let OnlyRoot : ℕ → ℕ → Prop := fun N a0 =>
      A N ∧ ∀ x y z w : ℕ, N = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 → z ≤ w →
        IsSquare x → IsSquare (x + 24 * y) → x = a0 ^ 2
    (∀ n : ℕ, A (16 * n) ↔ A n) ∧
    (∀ k n : ℕ, A n → A (k ^ 4 * n)) ∧
    ((∀ n : ℕ, 1 ≤ n → ¬ (16 ∣ n) → A n) → ∀ n : ℕ, A n) ∧
    ((∃ N0 : ℕ, (∀ n : ℕ, N0 ≤ n → ¬ (16 ∣ n) → A n) ∧
        (∀ n : ℕ, 1 ≤ n → n < N0 → ¬ (16 ∣ n) → A n)) → ∀ n : ℕ, A n) ∧
    (∀ k : ℕ, 1 ≤ k → ¬ ∃ x y z w : ℕ,
      16 ^ k = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare x ∧ IsSquare (x + 24 * y) ∧ 0 < y) ∧
    (OnlyRoot 8 0 ∧ OnlyRoot 12 1 ∧ OnlyRoot 24 2 ∧
      OnlyRoot 191 3 ∧ OnlyRoot 1752 4 ∧ OnlyRoot 1724 5)
) :=
  sunCore
