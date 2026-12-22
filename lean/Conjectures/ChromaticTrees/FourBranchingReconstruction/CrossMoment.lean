import Conjectures.ChromaticTrees.FourBranchingReconstruction.CrossParts

noncomputable section
namespace Cross
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs FourBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D U : Finset (Fin n)} {x y z w : Fin n} {k l : ℕ}
variable {L M N P : Multiset ℕ}
variable {R : Type} [CommRing R]

/- At a closed component evaluate the number of marked vertices by the
specified moment sequence. Subtracting this mean implements a cut. -/
def mom (μ : ℕ → R) : R[X] →ₗ[R] R :=
  lsum fun i => (μ i) • (LinearMap.id : R →ₗ[R] R)

theorem mom_pow (μ : ℕ → R) (i : ℕ) : mom μ (X^i) = μ i := by
  rw [X_pow_eq_monomial]
  simp [mom]

theorem mom_one (μ : ℕ → R) : mom μ 1 = μ 0 := by
  simpa using mom_pow μ 0

theorem mom_X (μ : ℕ → R) : mom μ X = μ 1 := by
  simpa using mom_pow μ 1

theorem mom_mul (μ : ℕ → R) (a : R) (p : R[X]) :
    mom μ (C a * p) = a * mom μ p := by
  rw [← smul_eq_C_mul,map_smul,smul_eq_mul]

theorem mom_const (μ : ℕ → R) (a : R) : mom μ (C a) = a * μ 0 := by
  simpa [mom_one] using mom_mul μ a 1

def center (μ : ℕ → R) (p : R[X]) := p - C (mom μ p)

theorem center_mul (μ : ℕ → R) (a : R) (p : R[X]) :
    center μ (C a * p) = C a * center μ p := by
  rw [center,center,mom_mul,map_mul,mul_sub]

theorem center_idem {μ : ℕ → R} (h : μ 0 = 1) (p : R[X]) :
    center μ (center μ p) = center μ p := by
  simp [center,map_sub,mom_const,h]

theorem center_add (μ : ℕ → R) (p q : R[X]) :
    center μ (p+q) = center μ p + center μ q := by
  simp only [center,map_add]
  ring

theorem center_nat (μ : ℕ → R) (i : ℕ) (p : R[X]) :
    center μ (i*p) = i * center μ p := by
  simpa using center_mul μ (i:R) p

def costs (μ : ℕ → R) (v : R[X]) (i : ℕ) := C (-mom μ (v^i))

theorem evaluated (μ : ℕ → R) (v : R[X]) (ht : G.IsTree) (hx : x ∈ A) :
    total (costs μ v) G A = -C (mom μ (root v (costs μ v) G A x)) := by
  rw [total,root,map_sum,map_sum,← sum_neg_distrib]
  refine sum_congr rfl fun S hs => ?_
  obtain ⟨D,hd,hy⟩ := covers ht (mem_powerset.mp hs) hx
  rw [expose v _ ht (mem_powerset.mp hs) hd hy,blockWt,← mul_prod_erase _ _ hd]
  let b := ∏ E ∈ (chunks G A S).erase D, -mom μ (v^E.card)
  have e : (∏ E ∈ (chunks G A S).erase D, costs μ v E.card) = C b := by
    unfold b costs
    rw [map_prod]
  rw [e,mul_comm (_ ^ _),mom_mul,costs,map_neg,map_mul]
  ring

theorem join_law (μ : ℕ → R) (v : R[X]) (ht : G.IsTree) (h : Join G A B x y) :
    root v (costs μ v) G (A ∪ B) x =
    root v (costs μ v) G A x * center μ (root v (costs μ v) G B y) := by
  rw [root_join v _ ht h,evaluated μ v ht h.snd,center,sub_eq_add_neg]

theorem recover (μ : ℕ → R) (v : R[X]) (ht : G.IsTree) (hu : H.IsTree)
    (hs : ∀ ν, countS G ν = countS H ν) (x y : Fin n) :
    mom μ (root v (costs μ v) G univ x) = mom μ (root v (costs μ v) H univ y) := by
  have h := from_csf (costs μ v) ht hu hs
  rw [evaluated μ v ht (mem_univ x),evaluated μ v hu (mem_univ y)] at h
  exact C_injective (neg_injective h)

/- The inner variable of R[X][X] counts marked vertices everywhere.
The outer variable counts those in the component containing the root. -/
def seq (μ : ℕ → R) (i : ℕ) : R[X] := C (μ i)
def lifted : R[X] →+* R[X][X] := mapRingHom C
def seed : R[X][X] := 1 + C X * X

theorem mom_lift (μ : ℕ → R) (p : R[X]) : mom (seq μ) (lifted p) = C (mom μ p) := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow]
    simp only [lifted,coe_mapRingHom,map_C,map_X,mom_mul,mom_pow,seq,map_mul]

theorem center_lift (μ : ℕ → R) (p : R[X]) :
    center (seq μ) (lifted p) = lifted (center μ p) := by
  rw [center,center,mom_lift,map_sub]
  simp [lifted]

/-- The first two coefficients after factoring out an explicit power.
No cancellation in the coefficient ring is required. -/
def Jet (p : R[X][X]) (i : ℕ) (a b : R[X]) : Prop :=
  ∃ q, p = C X ^ i * (lifted a + C X * (lifted b + C X * q))

variable {p q : R[X][X]} {a b c d : R[X]} {i j : ℕ} {μ : ℕ → R}

theorem Jet.mul (f : Jet p i a b) (g : Jet q j c d) :
    Jet (p*q) (i+j) (a*c) (b*c+a*d) := by
  obtain ⟨r,rfl⟩ := f
  obtain ⟨s,rfl⟩ := g
  refine ⟨lifted a*s + lifted b*lifted d + r*lifted c +
    C X*(lifted b*s + r*lifted d + C X*r*s),?_⟩
  rw [map_add,map_mul,map_mul,map_mul,pow_add]
  ring

theorem Jet.close (f : Jet p i a b) (μ : ℕ → R) :
    Jet (center (seq μ) p) i (center μ a) (center μ b) := by
  obtain ⟨r,rfl⟩ := f
  refine ⟨center (seq μ) r,?_⟩
  rw [← map_pow,center_mul,center_add,center_mul,center_add,center_mul,
    center_lift,center_lift,map_pow]

theorem Jet.read (f : Jet p i a b) (μ : ℕ → R) :
    (mom (seq μ) p).coeff i = mom μ a ∧ (mom (seq μ) p).coeff (1+i) = mom μ b := by
  obtain ⟨r,rfl⟩ := f
  rw [← map_pow,mom_mul,map_add,mom_mul,map_add,mom_mul,mom_lift,mom_lift]
  have h (s : R[X]) : (X^i*s).coeff i = s.coeff 0 := by
    simpa only [zero_add] using coeff_X_pow_mul s i 0
  rw [h,coeff_X_pow_mul]
  simp [coeff_C,coeff_X_mul]

theorem Jet.det (f : Jet p i a b) (g : Jet q i c d)
    (eq : mom (seq μ) p = mom (seq μ) q) : mom μ a = mom μ c ∧ mom μ b = mom μ d := by
  obtain ⟨fa,fb⟩ := f.read μ
  obtain ⟨gc,gd⟩ := g.read μ
  rw [eq] at fa fb
  exact ⟨fa.symm.trans gc,fb.symm.trans gd⟩

theorem seed_jet : Jet (seed : R[X][X]) 0 1 X := by
  refine ⟨0,?_⟩
  simp [seed,lifted]

theorem center_seed (h₀ : μ 0 = 1) (h₁ : μ 1 = 0) :
    Jet (center (seq μ) seed) 1 X 0 := by
  refine ⟨0,?_⟩
  simp only [center,seed,map_add,mom_mul,mom_one,mom_X,seq,h₀,h₁,map_one,map_zero,
    mul_zero,add_zero,pow_one]
  simp [lifted]

def raw (μ : ℕ → R) (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (x : Fin n) :=
  root seed (costs (seq μ) seed) G A x

theorem raw_tip (μ : ℕ → R) (G : SimpleGraph (Fin n)) (x : Fin n) :
    raw μ G {x} x = seed := root_tip _ _ _ _

theorem raw_join (μ : ℕ → R) (ht : G.IsTree) (h : Join G A B x y) :
    raw μ G (A ∪ B) x = raw μ G A x * center (seq μ) (raw μ G B y) :=
  join_law _ _ ht h

theorem raw_jet (ht : G.IsTree) (hu : H.IsTree) (hs : ∀ ν, countS G ν = countS H ν)
    (f : Jet (raw μ G univ x) i a b) (g : Jet (raw μ H univ y) i c d) :
    mom μ a = mom μ c ∧ mom μ b = mom μ d :=
  f.det g (recover _ _ ht hu hs _ _)

end Cross
end
