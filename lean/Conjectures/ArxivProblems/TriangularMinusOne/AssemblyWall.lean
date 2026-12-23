import Conjectures.ArxivProblems.TriangularMinusOne.AssemblyCentral

/-! ### AssemblyBorder -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical
noncomputable section

namespace Vacancy

variable {D V : Type*} {n : ℕ} [NeZero n] {G : PlaneTri D V}


structure Shape (n : ℕ) [NeZero n] where
  base : Fin n → DevFrame
  width : Fin n → ℕ
  small : ∀ i, 3 ≤ width i ∧ width i ≤ 4
  step : ∀ i, stepNextF (base (i+1)) = stepRotV^[width i - 1] (base i)

structure Border (G : PlaneTri D V) (s : Shape n) where
  S : Finset V
  J : D → Prop
  b : Fin n → D
  closed : ∀ d, J d → J (G.T.nextF d)
  contained : ∀ d, ¬ J d → G.T.vert d ∈ S
  cover : ∀ v, G.deg v ≠ 6 → v ∈ S
  cut : ∃ c : Finset D, Slit.Tree G.T c S ∧ ∀ d ∈ c, ¬ J d ∨ ¬ J (G.T.twin d)
  rim : ∀ i, G.T.vert (b i) ∈ S
  first : ∀ i, ¬ J (G.T.twin (b i))
  run : ∀ i j, j < s.width i → J (G.T.rotV^[j] (b i))
  last : ∀ i, G.T.rotV^[s.width i] (b i) = G.T.twin (b (i+1))
  sector : ∀ d, J d → G.T.vert d ∈ S →
    ∃ i j, j < s.width i ∧ d = G.T.rotV^[j] (b i)

variable {s : Shape n}

lemma turnSrc (T : DartTri D V) (d : D) (j : ℕ) : T.vert (T.rotV^[j] d) = T.vert d := by
  induction j with
  | zero => rfl
  | succ j h => rw [Function.iterate_succ_apply',T.vert_rotV,h]

lemma flipHead (T : DartTri D V) (d : D) : T.head (T.twin d) = T.vert d := by
  unfold DartTri.head; rw [T.twin_invol]

lemma nextSrc (T : DartTri D V) (d : D) : T.vert (T.nextF d) = T.head d := T.vert_nextF d

lemma turnHead (T : DartTri D V) (d : D) : T.head (T.rotV d) = T.vert (T.prevF d) :=
  flipHead _ _

def near (G : PlaneTri D V) (S : Finset V) (v : V) :=
  v ∈ S ∨ ∃ d, G.T.vert d ∈ S ∧ G.T.head d = v

namespace Border
variable (B : Border G s)

lemma prev {d : D} (h : B.J d) : B.J (G.T.prevF d) := B.closed _ (B.closed _ h)

lemma far {d : D} (h : G.T.vert d ∉ B.S) : B.J d := by
  by_contra hn; exact h (B.contained _ hn)

lemma other {d : D} (h : G.T.vert d ∉ B.S) : B.J (G.T.twin d) := by
  have h' : B.J (G.T.nextF (G.T.twin d)) := B.far (by rw [nextSrc,flipHead]; exact h)
  have h'' := B.prev h'
  rwa [G.T.prevF_nextF] at h''
     
lemma back (i : Fin n) : B.J (B.b i) := B.run i 0 (by have := s.small i; omega)

lemma join (i : Fin n) :
    G.T.nextF (B.b (i+1)) = G.T.rotV^[s.width i - 1] (B.b i) := by
  have h := B.last i
  have w : s.width i - 1 + 1 = s.width i := by have := s.small i; omega
  rw [← w,Function.iterate_succ_apply'] at h
  have e := congrArg G.T.rotVInv h
  rw [G.T.rotVInv_rotV] at e
  unfold DartTri.rotVInv at e
  rw [G.T.twin_invol] at e
  exact e.symm

end Border

end Vacancy
end

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### AssemblyChart -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical
noncomputable section

namespace Vacancy

variable {D V : Type*} {n : ℕ} [NeZero n] {G : PlaneTri D V}

variable {s : Shape n} {B : Border G s}


structure Chart (B : Border G s) where
  F : D → DevFrame
  zero : F (B.b 0) = s.base 0
  step : ∀ d, near G B.S (G.T.vert d) → B.J d → F (G.T.nextF d) = stepNextF (F d)
  turn : ∀ d, near G B.S (G.T.vert d) → B.J d → B.J (G.T.rotV d) →
    F (G.T.rotV d) = stepRotV (F d)

lemma normalize (a b : DevFrame) : ∃ g : EisIso, g.applyFrame a = b := by
  let r := b.2 - a.2
  refine ⟨⟨r,eSub b.1 (rotEis r a.1)⟩,Prod.ext ?_ ?_⟩
  · change eAdd (rotEis r a.1) (eSub b.1 (rotEis r a.1)) = _
    rw [eAdd_comm,eAdd_sub_cancel]
  · exact sub_add_cancel _ _

lemma chart_exists (A : HomotopyDiskPlane D V) (B : Border A.toPlaneTri s) : Nonempty (Chart B) := by
  let T := A.T
  obtain ⟨c,H,hc⟩ := B.cut
  let star (v : V) := (Finset.range (A.deg v)).image (fun i => T.rotV^[i] (A.exists_dart v).choose)
  have mem (d : D) : d ∈ star (T.vert d) := by
    have hv := (A.exists_dart (T.vert d)).choose_spec
    obtain ⟨k,hk,hkd⟩ := A.rotV_trans _ d hv
    rw [hv] at hk
    exact Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr hk,hkd⟩
  let U := B.S ∪ (B.S.biUnion star).image T.head
  let M := c ∪ U.biUnion star
  have all (d : D) (hd : near A.toPlaneTri B.S (T.vert d)) : d ∈ M := by
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_,?_,mem d⟩)
    rcases hd with h|⟨e,he,h⟩
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e,
        Finset.mem_biUnion.mpr ⟨_,he,mem e⟩,h⟩)
  have hne : ∀ v ∈ B.S, ∃ d ∈ M, T.vert d = v := by
    intro v hv; obtain ⟨d,hd⟩ := A.exists_dart v
    exact ⟨d,all d (Or.inl (hd.symm ▸ hv)),hd⟩
  obtain ⟨_,K,_,F,_,hM,hK,_,hn,ht,_⟩ := single_tree_contour_area A M c B.S H.tw H.src
    Finset.subset_union_left H.conn B.cover hne H.forest
  obtain ⟨g,hg⟩ := normalize (F (B.b 0)) (s.base 0)
  refine ⟨fun d => g.applyFrame (F d),hg,?_,?_⟩
  · intro d hd _
    rw [hn d (hM (all d hd)),EisIso.applyFrame_stepNextF]
  · intro d hd hj hk
    have m := hM (all d hd)
    have p := hK _ m
    have q := hK _ p
    have t := hM (all (T.rotV d) (by rw [T.vert_rotV]; exact hd))
    have hnc : T.prevF d ∉ c := fun he => (hc _ he).elim (fun h => h (B.prev hj)) (fun h => h hk)
    have E : F (T.rotV d) = stepRotV (F d) := by
      change F (A.T.twin (A.T.nextF (A.T.nextF d))) = _
      rw [ht _ q t hnc,hn _ p,hn _ m]; rfl
    change g.applyFrame (F (T.rotV d)) = _
    rw [E,EisIso.applyFrame_stepRotV]

end Vacancy
end

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### AssemblyRows -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical
noncomputable section

namespace Vacancy

variable {D V : Type*} {n : ℕ} [NeZero n] {G : PlaneTri D V}

variable {s : Shape n} {B : Border G s}

namespace Chart
variable (X : Chart B)

lemma walk (d : D) (h : near G B.S (G.T.vert d)) (j : ℕ)
    (out : ∀ i ≤ j, B.J (G.T.rotV^[i] d)) :
    X.F (G.T.rotV^[j] d) = stepRotV^[j] (X.F d) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
      X.turn _ (by rw [turnSrc]; exact h) (out _ (by omega))
        (by simpa only [Function.iterate_succ_apply'] using out (j+1) le_rfl),
      ih (fun i hi => out _ (by omega))]

lemma row (i : Fin n) {j : ℕ} (hj : j < s.width i) :
    X.F (G.T.rotV^[j] (B.b i)) = stepRotV^[j] (X.F (B.b i)) :=
  X.walk _ (.inl (B.rim i)) _ (fun _ h => B.run _ _ (lt_of_le_of_lt h hj))

lemma onRim (i : Fin n) : X.F (B.b i) = s.base i := by
  suffices all : ∀ j : ℕ, ∀ hj : j < n, X.F (B.b ⟨j,hj⟩) = s.base ⟨j,hj⟩ from all i.val i.isLt
  intro j
  induction j with
  | zero => intro; exact X.zero
  | succ j ih =>
    intro hj
    let k : Fin n := ⟨j,by omega⟩
    have h := X.step _ (.inl (B.rim (k + 1))) (B.back _)
    have e : k + 1 = (⟨j+1,hj⟩ : Fin n) := by
      apply Fin.ext; rw [Fin.val_add,Fin.val_one']; simp only [k,Nat.mod_eq_of_lt (show 1 < n by omega),Nat.mod_eq_of_lt hj]
    have t : X.F (B.b k) = s.base k := ih _
    rw [B.join,X.row k (by have := s.small k; omega),t,← s.step,e] at h
    have eq := congrArg (fun f => stepNextF (stepNextF f)) h
    simpa only [stepNextF_cube] using eq.symm

lemma fixed (i : Fin n) {j : ℕ} (hj : j < s.width i) :
    X.F (G.T.rotV^[j] (B.b i)) = stepRotV^[j] (s.base i) := by
  rw [X.row i hj,X.onRim]

lemma same {d e : D} (hd : B.J d) (he : B.J e) (h : near G B.S (G.T.vert d))
    (eq : G.T.vert d = G.T.vert e)
    (inj : Function.Injective (fun i => G.T.vert (B.b i))) : (X.F d).1 = (X.F e).1 := by
  by_cases H : G.T.vert d ∈ B.S
  · obtain ⟨i,j,hj,rfl⟩ := B.sector d hd H
    obtain ⟨k,l,hl,rfl⟩ := B.sector e he (eq ▸ H)
    rw [turnSrc,turnSrc] at eq
    have t : i = k := inj eq
    subst k
    rw [X.fixed i hj,X.fixed i hl,stepRotV_iter,stepRotV_iter]
  obtain ⟨k,_,rfl⟩ := G.rotV_trans _ _ eq
  rw [X.walk d h k (fun _ _ => B.far (by rw [turnSrc]; exact H)),stepRotV_iter]

end Chart

end Vacancy
end

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### AssemblyGrid -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical
noncomputable section

namespace Vacancy

variable {D V : Type*} {n : ℕ} [NeZero n] {G : PlaneTri D V}

variable {s : Shape n} {B : Border G s}


def dest (f : DevFrame) := (stepNextF f).1

def remote (h j k : ℕ) : Prop := 2 < k ∧ (j = 1 → k ≠ 3) ∧ (j + 1 = h → k ≠ 5)

instance (h j k : ℕ) : Decidable (remote h j k) := by unfold remote; infer_instance

structure Grid (s : Shape n) where
  W : Eis → ℤ
  ok : Eis → Prop
  bound : ∀ p, 0 ≤ W p ∧ W p ≤ 10
  start : ∀ i, ok (s.base i).1
  ray : ∀ i (j : Fin 4), j.val < s.width i →
    ok (dest (stepRotV^[j.val] (s.base i)))
  ring : ∀ i (j : Fin 4), 0 < j.val → j.val < s.width i → ∀ k : Fin 6,
    let y := dest (stepRotV^[k.val] (stepNextF (stepRotV^[j.val] (s.base i))))
    ok y ∧ (remote (s.width i) j.val k.val → W y = 3)
  rules : ∀ p, ok p → ∀ d : Fin 6,
    (ok (latNbr p d) → ok (latNbr p (d+1)) →
      W p + W (latNbr p d) + W (latNbr p (d+1)) -
        3 * min (min (W p) (W (latNbr p d))) (W (latNbr p (d+1))) ≤ 12) ∧
    (ok (latNbr p d) → ok (latNbr p (d+5)) → ok (latNbr p (d+1)) →
      W p + W (latNbr p d) - W (latNbr p (d+5)) - W (latNbr p (d+1)) ≤ 6) ∧
    (ok (latNbr p d) → ok (latNbr p (d+1)) → ok (latNbr p (d+2)) → ok (latNbr p (d+3)) →
      posDrop (W p) (W (latNbr p d)) + posDrop (W p) (W (latNbr p (d+3))) ≤ 14)

def hex : Shape 6 where
  base i := (dirVec i,i+4)
  width _ := 4
  small := by decide +kernel
  step := by decide +kernel

def fan : Shape 8 where
  base i := (fanRimVert i,match i.val with
    | 0 | 1 => 3 | 2 => 4 | 3 => 5 | 4 | 5 => 0 | 6 => 1 | _ => 2)
  width i := if i.val = 0 ∨ i.val = 4 then 3 else 4
  small := by decide +kernel
  step := by decide +kernel

lemma dest_eq (p : Eis) (d : Fin 6) : dest (p,d) = latNbr p d := by
  fin_cases d <;> rfl

end Vacancy
end

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### AssemblyGrids -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical
noncomputable section

namespace Vacancy

lemma box {p : Eis} (h : latBox p < 4) :
    ∃ x y : Fin 7, p = ((x.val:ℤ)-3,(y.val:ℤ)-3) := by
  obtain ⟨a,b⟩ := p
  unfold latBox at h
  refine ⟨⟨(a+3).toNat,by omega⟩,⟨(b+3).toNat,by omega⟩,?_⟩
  simp only [Prod.mk.injEq]; constructor <;> omega

def bits (a b c d : Bool) (i : Fin 4) : Bool :=
  match i.val with | 0 => a | 1 => b | 2 => c | _ => d

lemma bits_eq (v : Fin 4 → Bool) : v = bits (v 0) (v 1) (v 2) (v 3) := by
  funext i; fin_cases i <;> rfl

def hexGrid (u : Fin 5) : Grid hex where
  W := hexExtWeight (hexProfileRim u) (hexProfileCentral u)
  ok p := p ≠ (0,0)
  bound := by
    intro p; by_cases h : 3 ≤ latBox p
    · rw [hexExtWeight_bg _ _ h]; norm_num
    obtain ⟨x,y,rfl⟩ := box (p := p) (by omega)
    revert u x y; decide +kernel
  start := by decide +kernel
  ray := by decide +kernel
  ring := by revert u; decide +kernel
  rules := hexExtWeight_valid u

def fanGrid (v : Fin 4 → Bool) : Grid fan where
  W := fanExtWeight v
  ok p := isFanOmit p = false
  bound := by
    intro p; by_cases h : 4 ≤ latBox p
    · rw [fanExtWeight_bg _ h]; norm_num
    obtain ⟨x,y,rfl⟩ := box (p := p) (by omega)
    rw [bits_eq v]; generalize v 0 = a, v 1 = b, v 2 = c, v 3 = d
    revert a b c d x y; decide +kernel
  start := by decide +kernel
  ray := by decide +kernel
  ring := by
    rw [bits_eq v]; generalize v 0 = a, v 1 = b, v 2 = c, v 3 = d
    revert a b c d; decide +kernel
  rules := fanExtWeight_valid v

end Vacancy
end

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### AssemblyAway -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical
noncomputable section

namespace Vacancy

variable {D V : Type*} {n : ℕ} [NeZero n] {G : PlaneTri D V}

variable {s : Shape n} {B : Border G s}


lemma flipNext (T : DartTri D V) (d : D) : T.rotV (T.nextF d) = T.twin d := by
  unfold DartTri.rotV; rw [T.prevF_nextF]

lemma leftHead (T : DartTri D V) (d : D) : T.head (T.nextF d) = T.head (T.rotV d) := by
  rw [turnHead,← nextSrc]; rfl

lemma twoHead (T : DartTri D V) (d : D) :
    T.head (T.rotV^[2] (T.nextF d)) = T.head (T.rotVInv d) := by
  change T.head (T.rotV (T.rotV (T.nextF d))) = _
  rw [flipNext,← leftHead]; rfl

lemma avoid {d : D} (h : ¬ near G B.S (G.T.head d)) :
    G.T.head d ∉ B.S ∧ G.T.head (G.T.rotV d) ∉ B.S ∧ G.T.head (G.T.rotVInv d) ∉ B.S := by
  refine ⟨fun t => h (.inl t),?_,?_⟩
  · intro t; rw [← leftHead] at t
    exact h (.inr ⟨G.T.twin (G.T.nextF d),t,by rw [flipHead,nextSrc]⟩)
  · intro t
    rw [← nextSrc] at t
    exact h (.inr ⟨G.T.prevF (G.T.twin d),t,by rw [← nextSrc,G.T.nextF_prevF]; rfl⟩)

lemma away {i : Fin n} {j k : ℕ} {d : D} (eq : d = G.T.rotV^[j] (B.b i))
    (out : G.T.head d ∉ B.S) (h : ¬ near G B.S (G.T.head (G.T.rotV^[k] (G.T.nextF d)))) :
    remote (s.width i) j k := by
  obtain ⟨a,b,c⟩ := avoid h
  have m : G.T.head (G.T.rotV (G.T.nextF d)) ∈ B.S := by
    rw [flipNext,flipHead,eq,turnSrc]; exact B.rim _
  have hd : G.deg (G.T.vert (G.T.nextF d)) = 6 := by
    rw [nextSrc]; by_contra e; exact out (B.cover _ e)
  refine ⟨?_,?_,?_⟩
  · by_contra hn
    interval_cases k
    · exact b m
    · exact a m
    · rw [Function.iterate_succ_apply',G.T.rotVInv_rotV] at c; exact c m
  · rintro rfl rfl
    rw [Function.iterate_succ_apply',G.T.rotVInv_rotV,twoHead,eq,
      Function.iterate_one,G.T.rotVInv_rotV] at c
    apply c
    rw [← nextSrc,show i = (i-1)+1 by simp,B.join,turnSrc]; exact B.rim _
  · intro hj hk
    subst k
    have pow := G.rotV_pow_deg (G.T.nextF d)
    rw [hd] at pow
    change G.T.head (G.T.rotV^[6] (G.T.nextF d)) ∉ B.S at b
    rw [pow,leftHead,eq,← Function.iterate_succ_apply' G.T.rotV j,Nat.succ_eq_add_one,hj,B.last,flipHead] at b
    exact b (B.rim _)

namespace Chart
variable (X : Chart B)

lemma star (R : Grid s) (d : D) (hn : near G B.S (G.T.vert d)) (hd : B.J d) :
    R.ok (X.F d).1 ∧ R.ok (dest (X.F d)) ∧
    (¬ near G B.S (G.T.head d) → R.W (dest (X.F d)) = 3) := by
  by_cases hs : G.T.vert d ∈ B.S
  · obtain ⟨i,j,hj,rfl⟩ := B.sector d hd hs
    rw [X.fixed i hj]
    have t : j < 4 := lt_of_lt_of_le hj (s.small i).2
    refine ⟨?_,R.ray i ⟨j,t⟩ hj,fun h => (h (.inr ⟨_,hs,rfl⟩)).elim⟩
    rw [stepRotV_iter]; exact R.start i
  obtain hl|⟨e,he,ee⟩ := id hn
  · contradiction
  have je : B.J e := by
    have j : B.J (G.T.nextF e) := B.far (by rw [nextSrc,ee]; exact hs)
    have f := B.prev j; rwa [G.T.prevF_nextF] at f
  obtain ⟨i,j,hj,ej⟩ := B.sector e je he
  have w := s.small i
  have ep : G.T.head e ∉ B.S := ee.symm ▸ hs
  have jp : 0 < j := by
    by_contra! hj
    have H := B.far (d := G.T.twin e) ep
    rw [ej,show j = 0 by omega,Function.iterate_zero_apply] at H
    exact B.first i H
  have en : G.T.vert (G.T.nextF e) = G.T.vert d := (nextSrc _ _).trans ee
  obtain ⟨k,hk,ek⟩ := G.rotV_trans _ _ en
  have dg : G.deg (G.T.vert d) = 6 := by by_contra h; exact hs (B.cover _ h)
  rw [en,dg] at hk
  have t : j < 4 := by omega
  have f : X.F e = stepRotV^[j] (s.base i) := by rw [ej,X.fixed i hj]
  rw [← ek,X.walk _ (by rw [en]; exact hn) _
    (fun _ _ => B.far (by rw [turnSrc,en]; exact hs)),X.step _ (.inl he) je,f]
  have g := R.ring i ⟨j,t⟩ jp hj ⟨k,hk⟩
  refine ⟨?_,g.1,fun hh => g.2 (away ej ep hh)⟩
  rw [stepRotV_iter]
  exact R.ray i ⟨j,t⟩ hj

end Chart

end Vacancy
end

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### AssemblyColor -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical
noncomputable section

namespace Vacancy

variable {D V : Type*} {n : ℕ} [NeZero n] {G : PlaneTri D V}

variable {s : Shape n} {B : Border G s}


def shade (R : Grid s) (p : Eis) : ℝ := (R.W p : ℝ) / 6

structure Color (X : Chart B) (R : Grid s) (a : V → ℝ) : Prop where
  bound : ∀ v, 0 ≤ a v ∧ a v ≤ 5/3
  bg : ∀ v, ¬ near G B.S v → a v = 1/2
  reads : ∀ d, near G B.S (G.T.vert d) → B.J d → a (G.T.vert d) = shade R (X.F d).1
  inner : ∀ v ∈ B.S, (∀ d, G.T.vert d = v → ¬ B.J d) → a v = 5/3

lemma color_exists (X : Chart B) (R : Grid s)
    (inj : Function.Injective (fun i => G.T.vert (B.b i))) : ∃ a, Color X R a := by
  let A (v : V) (d : D) := G.T.vert d = v ∧ B.J d
  let a (v : V) : ℝ := if near G B.S v then
      if h : ∃ d, A v d then shade R (X.F h.choose).1 else 5/3
    else 1/2
  refine ⟨a,?_,?_,?_,?_⟩
  · intro v
    have m : ∀ p, 0 ≤ shade R p ∧ shade R p ≤ 5/3 := by
      intro p; obtain ⟨l,h⟩ := R.bound p
      have lo : (0:ℝ) ≤ R.W p := by exact_mod_cast l
      have hi : (R.W p:ℝ) ≤ 10 := by exact_mod_cast h
      unfold shade; constructor <;> linarith
    unfold a; split_ifs
    · exact m _
    · norm_num
    · norm_num
  · intro v h; unfold a; rw [if_neg h]
  · intro d hn hd
    have e : ∃ e, A (G.T.vert d) e := ⟨d,rfl,hd⟩
    rw [show a (G.T.vert d) = shade R (X.F e.choose).1 by unfold a; rw [if_pos hn,dif_pos e],
      X.same hd e.choose_spec.2 hn e.choose_spec.1.symm inj]
  · intro v h H
    have e : ¬ ∃ d, A v d := by rintro ⟨d,x,y⟩; exact H d x y
    unfold a; rw [if_pos (show near G B.S v from .inl h),dif_neg e]

namespace Color
variable {X : Chart B} {R : Grid s} {a : V → ℝ} (A : Color X R a)
include A

lemma rim (i : Fin n) : a (G.T.vert (B.b i)) = shade R (s.base i).1 := by
  rw [A.reads _ (.inl (B.rim i)) (B.back i),X.onRim]

lemma head {d : D} (hn : near G B.S (G.T.vert d)) (hd : B.J d) :
    a (G.T.head d) = shade R (dest (X.F d)) := by
  by_cases h : near G B.S (G.T.head d)
  · rw [← nextSrc,A.reads _ (by rw [nextSrc]; exact h) (B.closed _ hd),X.step _ hn hd]; rfl
  rw [A.bg _ h,shade,(X.star R d hn hd).2.2 h]; norm_num

end Color

end Vacancy
end

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### AssemblyAround -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical
noncomputable section

namespace Vacancy

variable {D V : Type*} {n : ℕ} [NeZero n] {G : PlaneTri D V}

variable {s : Shape n} {B : Border G s}

namespace Color
variable {X : Chart B} {R : Grid s} {a : V → ℝ} (A : Color X R a)
include A

lemma neighbors {d : D} (hn : near G B.S (G.T.vert d)) (hd : B.J d) :
    let p := (X.F d).1
    let k := (X.F d).2
    R.ok p ∧ a (G.T.vert d) = shade R p ∧
    R.ok (latNbr p k) ∧ a (G.T.head d) = shade R (latNbr p k) ∧
    R.ok (latNbr p (k+1)) ∧ a (G.T.head (G.T.rotV d)) = shade R (latNbr p (k+1)) := by
  dsimp only
  have m := X.star R d hn hd
  have z : dest (X.F d) = latNbr (X.F d).1 (X.F d).2 := dest_eq _ _
  refine ⟨m.1,A.reads d hn hd,z ▸ m.2.1,by rw [A.head hn hd,z],?_⟩
  have y : dest (stepRotV (X.F d)) = latNbr (X.F d).1 ((X.F d).2 + 1) := by
    rw [stepRotV_eq,dest_eq]
  rw [← y]
  by_cases e : B.J (G.T.rotV d)
  · have t : near G B.S (G.T.vert (G.T.rotV d)) := by rw [G.T.vert_rotV]; exact hn
    rw [← X.turn _ hn hd e]
    exact ⟨(X.star R _ t e).2.1,A.head t e⟩
  have g := B.contained _ e
  rw [G.T.vert_rotV] at g
  have t : near G B.S (G.T.vert (G.T.nextF d)) := .inr ⟨d,g,(nextSrc _ _).symm⟩
  have f := B.closed _ hd
  have q : dest (stepRotV (X.F d)) = dest (X.F (G.T.nextF d)) := by
    rw [X.step _ hn hd]
    change (stepTwin (stepTwin (stepNextF (stepNextF (X.F d))))).1 = _
    rw [stepTwin_invol]; rfl
  rw [q,← leftHead]
  exact ⟨(X.star R _ t f).2.1,A.head t f⟩

lemma clockwise {d : D} (hn : near G B.S (G.T.vert d)) (hd : B.J d) (ht : B.J (G.T.twin d)) :
    R.ok (latNbr (X.F d).1 ((X.F d).2 + 5)) ∧
    a (G.oppRight d) = shade R (latNbr (X.F d).1 ((X.F d).2 + 5)) := by
  have j := B.closed _ ht
  have t : near G B.S (G.T.vert (G.T.rotVInv d)) := by
    unfold DartTri.rotVInv; rw [nextSrc,flipHead]; exact hn
  have E := X.turn _ t j (by rw [G.T.rotV_rotVInv]; exact hd)
  rw [G.T.rotV_rotVInv,stepRotV_eq] at E
  have N := (A.neighbors t j).2.2
  rw [E,show (X.F (G.T.rotVInv d)).2 + 1 + 5 = (X.F (G.T.rotVInv d)).2 by
    rw [add_assoc,show (1:Fin 6) + 5 = 0 by decide,add_zero]]
  have q : G.oppRight d = G.T.head (G.T.rotVInv d) := nextSrc G.T (G.T.rotVInv d)
  rw [q]; exact ⟨N.1,N.2.1⟩


lemma triangle {d : D} (hn : near G B.S (G.T.vert d)) (hd : B.J d) :
    G.faceExpr a d ≤ 2 ∧ G.faceExpr a (G.T.prevF d) ≤ 2 := by
  obtain ⟨p,u,q,v,r,w⟩ := A.neighbors hn hd
  have h := (R.rules _ p (X.F d).2).1 q r
  have eq : G.oppLeft (G.T.prevF d) = G.T.head d := by
    unfold PlaneTri.oppLeft DartTri.prevF
    rw [G.T.nextF_cube,nextSrc]
  have e : G.T.head (G.T.prevF d) = G.T.vert d := by rw [← nextSrc,G.T.nextF_prevF]
  rw [turnHead] at w
  rw [PlaneTri.faceExpr,PlaneTri.faceExpr,eq,e,PlaneTri.oppLeft,u,v,w]
  unfold shade
  constructor
  · have H : R.W (X.F d).1 + R.W (latNbr (X.F d).1 (X.F d).2) -
        2 * R.W (latNbr (X.F d).1 ((X.F d).2+1)) ≤ 12 := by omega
    have t : (R.W (X.F d).1:ℝ) + R.W (latNbr (X.F d).1 (X.F d).2) -
        2 * R.W (latNbr (X.F d).1 ((X.F d).2+1)) ≤ 12 := by exact_mod_cast H
    linarith
  · have H : R.W (latNbr (X.F d).1 ((X.F d).2+1)) + R.W (X.F d).1 -
        2 * R.W (latNbr (X.F d).1 (X.F d).2) ≤ 12 := by omega
    have t : (R.W (latNbr (X.F d).1 ((X.F d).2+1)):ℝ) + R.W (X.F d).1 -
        2 * R.W (latNbr (X.F d).1 (X.F d).2) ≤ 12 := by exact_mod_cast H
    linarith

lemma face (d : D) (h : B.J d) : G.faceExpr a d ≤ 2 := by
  by_cases p : near G B.S (G.T.vert d)
  · exact (A.triangle p h).1
  by_cases q : near G B.S (G.T.head d)
  · have t := (A.triangle (d := G.T.nextF d) (by rw [nextSrc]; exact q) (B.closed _ h)).2
    rwa [G.T.prevF_nextF] at t
  rw [PlaneTri.faceExpr,A.bg _ p,A.bg _ q]
  linarith [(A.bound (G.oppLeft d)).1]

lemma pairLocal {d : D} (hn : near G B.S (G.T.vert d)) (hd : B.J d) (ht : B.J (G.T.twin d)) :
    G.edgeExpr a d ≤ 1 := by
  obtain ⟨p,u,q,v,r,w⟩ := A.neighbors hn hd
  obtain ⟨t,z⟩ := A.clockwise hn hd ht
  have h := (R.rules _ p (X.F d).2).2.1 q t r
  rw [turnHead] at w
  rw [PlaneTri.edgeExpr,PlaneTri.oppLeft,u,v,w,z]
  unfold shade
  have H : (R.W (X.F d).1:ℝ) + R.W (latNbr (X.F d).1 (X.F d).2) -
      R.W (latNbr (X.F d).1 ((X.F d).2+5)) - R.W (latNbr (X.F d).1 ((X.F d).2+1)) ≤ 6 := by
    exact_mod_cast h
  linarith

lemma edge (d : D) (h : B.J d) (t : B.J (G.T.twin d)) : G.edgeExpr a d ≤ 1 := by
  by_cases p : near G B.S (G.T.vert d)
  · exact A.pairLocal p h t
  by_cases q : near G B.S (G.T.head d)
  · have H := A.pairLocal (d := G.T.twin d) q t (by rw [G.T.twin_invol]; exact h)
    unfold PlaneTri.edgeExpr PlaneTri.oppRight PlaneTri.oppLeft DartTri.head at H ⊢
    rw [G.T.twin_invol] at H; linarith only [H]
  rw [PlaneTri.edgeExpr,A.bg _ p,A.bg _ q]
  linarith [(A.bound (G.oppLeft d)).1,(A.bound (G.oppRight d)).1]

end Color

end Vacancy
end

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### AssemblyWall -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical
noncomputable section

namespace Vacancy

variable {D V : Type*} {n : ℕ} [NeZero n] {G : PlaneTri D V}

variable {s : Shape n} {B : Border G s}


lemma drop_scale {x y z : ℤ} (h : posDrop x y + posDrop x z ≤ 14) :
    max 0 ((x:ℝ)/6 - (y:ℝ)/6) + max 0 ((x:ℝ)/6 - (z:ℝ)/6) ≤ 7/3 := by
  unfold posDrop at h
  have r : max 0 ((x:ℝ)-y) + max 0 ((x:ℝ)-z) ≤ 14 := by exact_mod_cast h
  have e (u v : ℝ) : max 0 (u/6-v/6) = (max 0 (u-v))/6 := by
    by_cases t : u ≤ v
    · rw [max_eq_left (by linarith : u/6-v/6 ≤ 0),max_eq_left (by linarith : u-v ≤ 0)]; norm_num
    rw [max_eq_right (by linarith : 0 ≤ u/6-v/6),max_eq_right (by linarith : 0 ≤ u-v)]; ring
  rw [e,e]
  linarith
namespace Color
variable {X : Chart B} {R : Grid s} {a : V → ℝ} (A : Color X R a)
include A

lemma triple {d : D} (hn : near G B.S (G.T.vert d)) (hd : B.J d) (ht : B.J (G.T.rotV d))
    (hu : B.J (G.T.rotV (G.T.rotV d))) :
    max 0 (a (G.T.vert d) - a (G.T.head d)) +
      max 0 (a (G.T.vert d) - a (G.T.head (G.T.rotV^[3] d))) ≤ 7/3 := by
  obtain ⟨p,u,q,v,r,_⟩ := A.neighbors hn hd
  have h' : near G B.S (G.T.vert (G.T.rotV d)) := by rw [G.T.vert_rotV]; exact hn
  have m := (A.neighbors (d := G.T.rotV (G.T.rotV d)) (by rw [G.T.vert_rotV]; exact h') hu).2.2
  rw [X.turn _ h' ht hu,X.turn _ hn hd ht,stepRotV_eq,stepRotV_eq] at m
  dsimp only at m
  rw [add_assoc _ (1:Fin 6) 1,show (1:Fin 6) + 1 = 2 by decide,add_assoc,
    show (2:Fin 6) + 1 = 3 by decide] at m
  have e : G.T.rotV^[3] d = G.T.rotV (G.T.rotV (G.T.rotV d)) := rfl
  rw [u,v,e,m.2.2.2]
  exact drop_scale ((R.rules _ p (X.F d).2).2.2 q r m.1 m.2.2.1)

end Color
section Physical
variable {C : ContainerData} {P : PhysicalComplex C}


variable {B : Border (gluedPlaneTri P) s}
  {X : Chart B} {R : Grid s} {a : GluedVert C → ℝ}

def Shield (C : ContainerData) (a : GluedVert C → ℝ) (y z : GluedVert C) :=
  (y ∉ gluedPhysV C → z ∈ gluedPhysV C ∧ a z = 5/3) ∧
  (z ∉ gluedPhysV C → y ∈ gluedPhysV C ∧ a y = 5/3)

lemma shield_phys {y z : GluedVert C} (hy : y ∈ gluedPhysV C) (hz : z ∈ gluedPhysV C) :
    Shield C a y z := ⟨fun h => (h hy).elim,fun h => (h hz).elim⟩

lemma shield_l {y z : GluedVert C} (hy : y ∈ gluedPhysV C) (hw : a y = 5/3) :
    Shield C a y z := ⟨fun h => (h hy).elim,fun _ => ⟨hy,hw⟩⟩

lemma shield_r {y z : GluedVert C} (hz : z ∈ gluedPhysV C) (hw : a z = 5/3) :
    Shield C a y z := ⟨fun _ => ⟨hz,hw⟩,fun h => (h hz).elim⟩

def safe (P : PhysicalComplex C) (a : GluedVert C → ℝ) (d : GD P) :=
  let T := gluedDartTri P
  max 0 (a (T.vert d) - a (T.head d)) + max 0 (a (T.vert d) - a (T.head (T.rotV^[3] d))) ≤ 7/3

lemma limited {x y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : x ≤ 1/2 ∨ x ≤ 5/3 ∧ (y = 5/3 ∨ z = 5/3)) :
    max 0 (x-y) + max 0 (x-z) ≤ 7/3 := by
  rcases h with h|⟨h,e|e⟩ <;> rcases max_choice 0 (x-y) with h₁|h₁ <;>
    rcases max_choice 0 (x-z) with h₂|h₂ <;> rw [h₁,h₂] <;> linarith

lemma wall (A : Color X R a)
    (extra : GluedVert C → Prop)
    (special : ∀ d, extra ((gluedDartTri P).vert d) → safe P a d)
    (guard : ∀ d, ¬ B.J d → ¬ extra ((gluedDartTri P).vert d) →
      Shield C a ((gluedDartTri P).head d) ((gluedPlaneTri P).oppLeft d)) : Wall a := by
  intro v hv
  let T := gluedDartTri P
  obtain ⟨d,hd,hp,hq,h₁,h₂⟩ := (gluedPhysPlane P).wall_three_sectors v hv
  change T.vert d = v at hd
  change T.head d = gluedWPrev C v at hp
  change T.head (T.rotV^[3] d) = gluedWNext C v at hq
  rw [← hp,← hq,← hd,add_comm]
  by_cases E : extra (T.vert d)
  · exact special d E
  have lim := limited (x := a (T.vert d)) (A.bound (T.head d)).1 (A.bound (T.head (T.rotV^[3] d))).1
  by_cases hn : near (gluedPlaneTri P) B.S (T.vert d)
  · have s (f : GD P) (hf : ¬ B.J f) (he : T.vert f = T.vert d) :
        Shield C a (T.head f) (T.head (T.rotV f)) := by
      rw [turnHead]; exact guard f hf (he.symm ▸ E)
    by_cases u : B.J d
    · by_cases t : B.J (T.rotV d)
      · by_cases w : B.J (T.rotV (T.rotV d))
        · exact A.triple hn u t w
        exact lim (.inr ⟨(A.bound _).2,.inr (((s _ w (by rw [T.vert_rotV,T.vert_rotV])).1 h₂).2)⟩)
      exact (h₂ (((s _ t (T.vert_rotV d)).1 h₁).1)).elim
    exact lim (.inr ⟨(A.bound _).2,.inl (((s _ u rfl).2 h₁).2)⟩)
  exact lim (.inl (A.bg _ hn).le)

end Physical

end Vacancy
end

end Conjectures.ArxivProblems.TriangularMinusOneAux
