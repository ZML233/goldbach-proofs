import Mathlib

/- Common-root join. A small separating perturbation makes the final label essential.
Homogeneous projections then split every coloring, retaining its common root. -/

open Function Filter Finset
open scoped Topology
noncomputable section
namespace RootPair
abbrev E (d : ℕ) := Fin d → ℝ
abbrev n (d r : ℕ) := (r-1)*(d+1)
abbrev I (d r : ℕ) := Fin (n d r + 1)
abbrev Pos (d r : ℕ) := I d r → E d
abbrev Lab (d r : ℕ) := I d r → Fin r
abbrev rt (d r : ℕ) : I d r := Fin.last _
abbrev Co (d r : ℕ) := (Fin r → Fin d → ℝ) × (Fin r → ℝ)

def hit {d r : ℕ} (P : Pos d r) (l : Lab d r) :=
  ∃ y, ∀ c : Fin r, y ∈ convexHull ℝ (P '' {i | l i = c})
def needed {d r : ℕ} (P : Pos d r) := ∀ l : Lab d r,
  ¬ ∃ y, ∀ c : Fin r, y ∈ convexHull ℝ (P '' {i | l i = c ∧ i ≠ rt d r})

variable {d r : ℕ}

def constraints (P : Pos d r) (l : Lab d r) :
    Co d r →ₗ[ℝ] (Fin (n d r) → ℝ) × (Fin d → ℝ) where
  toFun u := (fun i => u.1 (l i.castSucc) ⬝ᵥ P i.castSucc + u.2 (l i.castSucc), ∑ c, u.1 c)
  map_add' x y := by
    ext i
    · simp [add_dotProduct]; ring
    · simp [sum_add_distrib]
  map_smul' k x := by
    ext i
    · simp [smul_dotProduct, mul_add]
    · simp [Finset.smul_sum]

lemma normal (hr : 2 ≤ r) (P : Pos d r) (l : Lab d r) :
    ∃ u : Co d r, u ≠ 0 ∧ (∑ c, u.1 c) = 0 ∧ ∀ i : I d r, i ≠ rt d r →
      u.1 (l i) ⬝ᵥ P i + u.2 (l i) = 0 := by
  have hn : (constraints P l).ker ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp [Co, Module.finrank_prod, Module.finrank_pi_fintype, n]
    rw [Nat.sub_mul, one_mul]
    have hh : d + 1 ≤ r * (d + 1) := by nlinarith
    rw [mul_add, mul_one] at hh ⊢
    omega
  obtain ⟨u,hu,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have he := LinearMap.mem_ker.mp hu
  refine ⟨u,ne,congrArg Prod.snd he,?_⟩
  intro i hi
  obtain ⟨j,rfl⟩ := Fin.exists_castSucc_eq.mpr hi
  exact congrFun (congrArg Prod.fst he) j

def clearAt (P : Pos d r) (l : Lab d r) :=
  ¬ ∃ y, ∀ c : Fin r, y ∈ convexHull ℝ (P '' {i | l i = c ∧ i ≠ rt d r})

lemma sep {P : Pos d r} {l : Lab d r} (u : Co d r)
    (hu : (∑ c, u.1 c) = 0) (h : (∑ c, u.2 c) ≤ 0)
    (hp : ∀ i : I d r, i ≠ rt d r → 0 < u.1 (l i) ⬝ᵥ P i + u.2 (l i))
    (hr : 2 ≤ r) : clearAt P l := by
  rintro ⟨y,hy⟩
  have g (c : Fin r) : 0 < u.1 c ⬝ᵥ y + u.2 c := by
    refine mem_convexHull_iff.mp (hy c) {x | 0 < u.1 c ⬝ᵥ x + u.2 c} ?_ ?_
    · rintro _ ⟨i,⟨rfl,hi⟩,rfl⟩
      exact hp i hi
    · intro x hx z hz a b ha hb hab
      change 0 < u.1 c ⬝ᵥ x + u.2 c at hx
      change 0 < u.1 c ⬝ᵥ z + u.2 c at hz
      change 0 < u.1 c ⬝ᵥ (a • x + b • z) + u.2 c
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      rcases ha.eq_or_lt with ha|ha
      · have : b = 1 := by linarith
        rw [← ha, this]; simpa using hz
      · nlinarith [mul_pos ha hx, mul_nonneg hb hz.le, congrArg (· * u.2 c) hab]
  have H := sum_pos (s:=univ) (fun c _ => g c) ⟨⟨0, by omega⟩,mem_univ _⟩
  rw [sum_add_distrib, ← sum_dotProduct, hu, zero_dotProduct, zero_add] at H
  exact (not_lt.mpr h) H

lemma chooseNormal (hr : 2 ≤ r) (P : Pos d r) (l : Lab d r) :
    ∃ u : Co d r, u ≠ 0 ∧ (∑ c, u.1 c) = 0 ∧ (∑ c, u.2 c) ≤ 0 ∧
    ∀ i : I d r, i ≠ rt d r → u.1 (l i) ⬝ᵥ P i + u.2 (l i) = 0 := by
  obtain ⟨u,ne,e,b⟩ := normal hr P l
  rcases le_total (∑ c, u.2 c) 0 with h|h
  · exact ⟨u,ne,e,h,b⟩
  refine ⟨-u, neg_ne_zero.mpr ne, ?_, ?_, ?_⟩
  · simp [sum_neg_distrib,e]
  · simp [sum_neg_distrib,h]
  · intro i hi; simp [neg_dotProduct]; linarith [b i hi]

lemma avoid (hr : 2 ≤ r) (P : Pos d r) (l : Lab d r) :
    ∃ᶠ Q in 𝓝 P, ∀ᶠ R in 𝓝 Q, clearAt R l := by
  by_cases hl : ∀ c, ∃ i : I d r, l i = c ∧ i ≠ rt d r
  case neg =>
    push Not at hl
    obtain ⟨c,hc⟩ := hl
    apply Filter.Eventually.frequently
    apply Eventually.of_forall
    intro Q; apply Eventually.of_forall
    rintro R ⟨y,hy⟩
    have e : {i | l i = c ∧ i ≠ rt d r} = ∅ := by
      ext i; simp; exact hc i
    simpa [e] using hy c
  obtain ⟨u,ne,eq,sign,b⟩ := chooseNormal hr P l
  let a (c : Fin r) := u.1 c ⬝ᵥ u.1 c
  have hp : 0 < ∑ c, a c := by
    have nz : ∃ c i, u.1 c i ≠ 0 := by
      by_contra! h
      apply ne
      ext c
      · exact h c _
      · obtain ⟨i,rfl,hi⟩ := hl c
        simpa [dotProduct, h] using b i hi
    obtain ⟨c,i,hi⟩ := nz
    exact sum_pos' (fun j _ => sum_nonneg (fun k _ => mul_self_nonneg (u.1 j k)))
      ⟨c,mem_univ _,sum_pos' (fun k _ => mul_self_nonneg (u.1 c k))
        ⟨i,mem_univ _,mul_self_pos.mpr hi⟩⟩
  let m := (∑ c, a c) / (r : ℝ)
  have hr' : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hm : 0 < m := div_pos hp hr'
  let Q : ℝ → Pos d r := fun t i => P i + t • u.1 (l i)
  have tQ : Tendsto Q (𝓝[>] 0) (𝓝 P) := by
    have hq : Continuous Q := by unfold Q; fun_prop
    have H := hq.continuousAt (x:=0)
    have E : Q 0 = P := by ext i j; simp [Q]
    simpa [E] using (H.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ))))
  intro bad
  obtain ⟨t,ht,bt⟩ := ((eventually_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Set.Ioi 0).and
    (tQ.eventually bad)).exists
  change 0 < t at ht
  let w : Co d r := (u.1, fun c => u.2 c + t * (m - a c))
  have wb : (∑ c, w.2 c) ≤ 0 := by
    simp only [w, sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, m, mul_div_cancel₀ _ hr'.ne', sub_self, mul_zero, add_zero]
    exact sign
  apply bt
  have aux (v : Co d r) (hv : (∑ c, v.1 c) = 0) (hv' : (∑ c, v.2 c) ≤ 0)
      (hv'' : ∀ i, i ≠ rt d r → 0 < v.1 (l i) ⬝ᵥ Q t i + v.2 (l i)) :
      ∀ᶠ R in 𝓝 (Q t), clearAt R l := by
    have H : ∀ᶠ R in 𝓝 (Q t), ∀ i, i ≠ rt d r → 0 < v.1 (l i) ⬝ᵥ R i + v.2 (l i) := by
      rw [eventually_all]; intro i
      by_cases hi : i = rt d r
      · simp [hi]
      have cont : Continuous (fun R : Pos d r => v.1 (l i) ⬝ᵥ R i + v.2 (l i)) := by
        unfold dotProduct; fun_prop
      exact (cont.continuousAt.eventually (lt_mem_nhds (hv'' i hi))).mono
        (fun _ h _ => h)
    exact H.mono (fun _ h => sep v hv hv' h hr)
  apply aux w eq wb
  intro i hi
  simp only [w, Q, dotProduct_add, dotProduct_smul, smul_eq_mul, a]
  linarith [b i hi, mul_pos ht hm]


lemma pick (hr : 2 ≤ r) (U : Set (Pos d r)) (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ P ∈ U, needed P := by
  have step (s : Finset (Lab d r)) : ∃ P ∈ U, ∀ᶠ R in 𝓝 P, ∀ l ∈ s, clearAt R l := by
    induction s using Finset.induction_on with
    | empty => exact ⟨hn.choose,hn.choose_spec,by simp⟩
    | @insert l s _ ih =>
      obtain ⟨P,hP,H⟩ := ih
      obtain ⟨Q,hQ,m,t⟩ := ((avoid hr P l).and_eventually
        ((ho.eventually_mem hP).and H.eventually_nhds)).exists
      refine ⟨Q,m,?_⟩
      filter_upwards [hQ,t] with R hR hS i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact hR
      · exact hS _ hi
  obtain ⟨P,hP,H⟩ := step univ
  exact ⟨P,hP,fun l => H.self_of_nhds l (mem_univ _)⟩


def ray (s : Set (E d)) (a : ℝ) (x : E d) :=
  (a = 0 ∧ x = 0) ∨ (0 < a ∧ ∃ v ∈ s, x = a • v)

lemma rayScale {s : Set (E d)} {a b : ℝ} {x : E d} (h : ray s a x)
    (hb : 0 ≤ b) : ray s (b * a) (b • x) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨hp,v,hv,rfl⟩
  · exact Or.inl (by simp)
  rcases hb.eq_or_lt with hb|hb
  · subst b; exact Or.inl (by simp)
  exact Or.inr ⟨mul_pos hb hp,v,hv,smul_smul _ _ _⟩

lemma rayAdd {s : Set (E d)} {a b : ℝ} {x y : E d} (hs : Convex ℝ s)
    (h : ray s a x) (g : ray s b y) : ray s (a+b) (x+y) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨hp,v,hv,hx⟩
  · simpa using g
  rcases g with ⟨rfl,rfl⟩ | ⟨hq,w,hw,hy⟩
  · rw [add_zero,add_zero]; exact Or.inr ⟨hp,v,hv,hx⟩
  have ht := add_pos hp hq
  refine Or.inr ⟨ht,_,hs hv hw (div_nonneg hp.le ht.le) (div_nonneg hq.le ht.le)
    (by rw [← add_div, div_self ht.ne']),?_⟩
  rw [hx,hy,smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ ht.ne',mul_div_cancel₀ _ ht.ne']

variable {D : ℕ}

structure View (D d : ℕ) where
  w : E D → ℝ
  v : E D → E d
  wcomb : ∀ x y : E D, ∀ a b : ℝ, a+b=1 →
    w (a • x + b • y) = a*w x + b*w y
  vcomb : ∀ x y : E D, ∀ a b : ℝ,
    v (a • x + b • y) = a • v x + b • v y

lemma viewBound (A : View D d) {s : Set (E D)} {t : Set (E d)}
    (hs : ∀ x ∈ s, A.w x ≤ 1 ∧ (A.w x = 1 → A.v x ∈ t))
    {y : E D} (hy : y ∈ convexHull ℝ s) :
    A.w y ≤ 1 ∧ (A.w y = 1 → A.v y ∈ convexHull ℝ t) := by
  apply mem_convexHull_iff.mp hy {x | A.w x ≤ 1 ∧ (A.w x = 1 → A.v x ∈ convexHull ℝ t)}
  · intro x hx
    exact ⟨(hs x hx).1,fun h => subset_convexHull ℝ _ ((hs x hx).2 h)⟩
  · rintro x ⟨hx,mx⟩ z ⟨hz,mz⟩ a b ha hb hab
    change A.w _ ≤ _ ∧ (A.w _ = _ → A.v _ ∈ _)
    rw [A.wcomb _ _ _ _ hab,A.vcomb]
    have p := mul_le_of_le_one_right ha hx
    have q := mul_le_of_le_one_right hb hz
    refine ⟨by linarith,fun h => ?_⟩
    rcases ha.eq_or_lt with ha|ha
    · subst a; simp at hab; subst b; simp at h ⊢; exact mz h
    rcases hb.eq_or_lt with hb|hb
    · subst b; simp at hab; subst a; simp at h ⊢; exact mx h
    exact convex_convexHull ℝ _ (mx (by nlinarith)) (mz (by nlinarith)) ha.le hb.le hab

lemma viewRay (A : View D d) {s : Set (E D)} {t : Set (E d)}
    (hs : ∀ x ∈ s, ray (convexHull ℝ t) (A.w x) (A.v x))
    {y : E D} (hy : y ∈ convexHull ℝ s) :
    ray (convexHull ℝ t) (A.w y) (A.v y) := by
  apply mem_convexHull_iff.mp hy {x | ray (convexHull ℝ t) (A.w x) (A.v x)} hs
  intro x hx z hz a b ha hb hab
  change ray _ (A.w _) (A.v _)
  rw [A.wcomb _ _ _ _ hab,A.vcomb]
  exact rayAdd (convex_convexHull _ _) (rayScale hx ha) (rayScale hz hb)

lemma project (A : View D d) {P : Pos d r} {l : Lab d r} (nd : needed P)
    {s : Fin r → Set (E D)} {y : E D} (hy : ∀ c, y ∈ convexHull ℝ (s c))
    (hb : ∀ c, ∀ x ∈ s c, A.w x ≤ 1 ∧ (A.w x = 1 →
      A.v x ∈ P '' {i | l i = c ∧ i ≠ rt d r}))
    (hv : ∀ c, ∀ x ∈ s c, ray (convexHull ℝ (P '' {i | l i = c})) (A.w x) (A.v x)) :
    A.w y < 1 ∧ (0 < A.w y → hit P l) := by
  constructor
  · by_contra! H
    apply nd l
    exact ⟨A.v y, fun c => (viewBound A (hb c) (hy c)).2
      (le_antisymm (viewBound A (hb c) (hy c)).1 H)⟩
  · intro ht
    refine ⟨(A.w y)⁻¹ • A.v y,fun c => ?_⟩
    rcases viewRay A (hv c) (hy c) with h|⟨_,v,hv',e⟩
    · exact (ht.ne' h.1).elim
    rwa [e, inv_smul_smul₀ ht.ne']

variable {a b : ℕ}
abbrev J (a b r : ℕ) := Option (Fin (n a r) ⊕ Fin (n b r))
def joinEquiv (a b r : ℕ) : J a b r ≃ I (a+b+1) r :=
  Fintype.equivOfCardEq (by simp [J,I,n]; ring)

def left (a b : ℕ) : View (a+b+1) a where
  w y := y 0
  v y i := y (Fin.castAdd b i).succ
  wcomb _ _ _ _ _ := rfl
  vcomb _ _ _ _ := rfl

def right (a b : ℕ) : View (a+b+1) b where
  w y := 1 - y 0
  v y i := y (Fin.natAdd a i).succ
  wcomb x y s t e := by
    change 1 - (s * x 0 + t * y 0) = s * (1 - x 0) + t * (1 - y 0)
    linarith
  vcomb _ _ _ _ := rfl

def pair (w : ℝ) (x : E a) (y : E b) : E (a+b+1) := Fin.cons w (Fin.append x y)
def glue (P : Pos a r) (Q : Pos b r) : J a b r → E (a+b+1)
  | none => pair (1/2) ((1/2 : ℝ) • P (rt a r)) ((1/2 : ℝ) • Q (rt b r))
  | some (.inl i) => pair 1 (P i.castSucc) 0
  | some (.inr j) => pair 0 0 (Q j.castSucc)

lemma lp (x : E a) (y : E b) (w : ℝ) : (left a b).v (pair w x y) = x := by
  ext i; simp [left,pair]
lemma rp (x : E a) (y : E b) (w : ℝ) : (right a b).v (pair w x y) = y := by
  ext i; simp [right,pair]
lemma lw (x : E a) (y : E b) (w : ℝ) : (left a b).w (pair w x y) = w := rfl
lemma rwgt (x : E a) (y : E b) (w : ℝ) : (right a b).w (pair w x y) = 1-w := rfl

def la (f : J a b r → Fin r) : Lab a r :=
  Fin.snoc (fun i => f (some (.inl i))) (f none)
def lb (f : J a b r → Fin r) : Lab b r :=
  Fin.snoc (fun j => f (some (.inr j))) (f none)

variable {a b : ℕ}
def merged (P : Pos a r) (Q : Pos b r) : Pos (a+b+1) r :=
  glue P Q ∘ (joinEquiv a b r).symm
def splitLab (l : Lab (a+b+1) r) : J a b r → Fin r := l ∘ joinEquiv a b r

lemma splitHit {P : Pos a r} {Q : Pos b r} (np : needed P) (nq : needed Q)
    {l : Lab (a+b+1) r} (h : hit (merged P Q) l) :
    hit P (la (splitLab l)) ∧ hit Q (lb (splitLab l)) := by
  obtain ⟨y,hy⟩ := h
  let f := splitLab l
  have hh (c : Fin r) : y ∈ convexHull ℝ (glue P Q '' {i | f i = c}) := by
    refine (convexHull_mono ?_) (hy c)
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨(joinEquiv a b r).symm x, by simpa [f,splitLab] using hx,rfl⟩
  have L : (left a b).w y < 1 ∧ (0 < (left a b).w y → hit P (la f)) := by
    apply project (left a b) np hh
    · rintro c _ ⟨i,hi,rfl⟩
      change f i = c at hi
      subst c
      rcases i with _|(i|i)
      · norm_num [glue,lw]
      · rw [glue,lw,lp]
        exact ⟨le_rfl, fun _ => ⟨i.castSucc,⟨by simp [la],Fin.castSucc_ne_last i⟩,rfl⟩⟩
      · norm_num [glue,lw]
    · rintro c _ ⟨i,hi,rfl⟩
      change f i = c at hi
      subst c
      rcases i with _|(i|i)
      · rw [glue,lw,lp]
        exact Or.inr ⟨by norm_num,_,subset_convexHull ℝ _ ⟨rt a r,by simp [la,rt],rfl⟩,rfl⟩
      · rw [glue,lw,lp]
        exact Or.inr ⟨by norm_num,_,subset_convexHull ℝ _ ⟨i.castSucc,by simp [la],rfl⟩,
          (one_smul _ _).symm⟩
      · rw [glue,lw,lp]; exact Or.inl ⟨rfl,rfl⟩
  have R : (right a b).w y < 1 ∧ (0 < (right a b).w y → hit Q (lb f)) := by
    apply project (right a b) nq hh
    · rintro c _ ⟨i,hi,rfl⟩
      change f i = c at hi
      subst c
      rcases i with _|(i|i)
      · norm_num [glue,rwgt]
      · norm_num [glue,rwgt]
      · rw [glue,rwgt,rp,sub_zero]
        exact ⟨le_rfl, fun _ => ⟨i.castSucc,⟨by simp [lb],Fin.castSucc_ne_last i⟩,rfl⟩⟩
    · rintro c _ ⟨i,hi,rfl⟩
      change f i = c at hi
      subst c
      rcases i with _|(i|i)
      · rw [glue,rwgt,rp, show (1:ℝ)-1/2=1/2 from by norm_num]
        exact Or.inr ⟨by norm_num,_,subset_convexHull ℝ _ ⟨rt b r,by simp [lb,rt],rfl⟩,rfl⟩
      · rw [glue,rwgt,rp]; exact Or.inl ⟨sub_self _,rfl⟩
      · rw [glue,rwgt,rp,sub_zero]
        exact Or.inr ⟨by norm_num,_,subset_convexHull ℝ _ ⟨i.castSucc,by simp [lb],rfl⟩,
          (one_smul _ _).symm⟩
  have e : (left a b).w y + (right a b).w y = 1 := by simp [left,right]
  exact ⟨L.2 (by linarith [R.1]),R.2 (by linarith [L.1])⟩

abbrev Hits (P : Pos d r) := {l : Lab d r // hit P l}
lemma permHit {P : Pos d r} {l : Lab d r} (h : hit P l)
    (p : Equiv.Perm (Fin r)) : hit P (p ∘ l) := by
  obtain ⟨y,H⟩ := h
  refine ⟨y,fun c => ?_⟩
  obtain ⟨k,rfl⟩ := p.surjective c
  simpa only [Function.comp_apply, EmbeddingLike.apply_eq_iff_eq] using H k

def inj (P : Pos a r) (Q : Pos b r) (np : needed P) (nq : needed Q)
    (x : Hits (merged P Q) × Fin r) : Hits P × Hits Q :=
  let f := splitLab x.1.1
  let h := splitHit np nq x.1.2
  (⟨la f,h.1⟩, ⟨Equiv.swap (f none) x.2 ∘ lb f,permHit h.2 _⟩)

lemma countHits (P : Pos a r) (Q : Pos b r) (np : needed P) (nq : needed Q) :
    Nat.card (Hits (merged P Q)) * r ≤ Nat.card (Hits P) * Nat.card (Hits Q) := by
  have hi : Injective (inj P Q np nq) := by
    rintro ⟨⟨l,hl⟩,i⟩ ⟨⟨m,hm⟩,j⟩ e
    have L : la (splitLab l) = la (splitLab m) := congrArg (fun z => z.1.val) e
    have R : Equiv.swap (splitLab l none) i ∘ lb (splitLab l) =
        Equiv.swap (splitLab m none) j ∘ lb (splitLab m) := congrArg (fun z => z.2.val) e
    have C : splitLab l none = splitLab m none := by simpa [la,rt] using congrFun L (rt a r)
    have ij : i = j := by simpa [lb,rt] using congrFun R (rt b r)
    subst j; rw [C] at R
    have e' : splitLab l = splitLab m := by
      funext x
      rcases x with _|(k|k)
      · exact C
      · simpa [la] using congrFun L k.castSucc
      · apply (Equiv.swap (splitLab m none) i).injective
        simpa [lb] using congrFun R k.castSucc
    have lm : l = m := by
      funext x; obtain ⟨k,rfl⟩ := (joinEquiv a b r).surjective x
      exact congrFun e' k
    subst m; rfl
  simpa [Nat.card_prod] using Nat.card_le_card_of_injective _ hi

abbrev Eu (d : ℕ) := EuclideanSpace ℝ (Fin d)
def toEu (d : ℕ) : E d ≃ₗ[ℝ] Eu d := (WithLp.linearEquiv 2 ℝ (E d)).symm

def ord (P : Pos d r) : Set (Fin r → Finset (I d r)) :=
  {Q | (∀ i, (Q i).Nonempty) ∧ (∀ i j, i ≠ j → Disjoint (Q i) (Q j)) ∧
    (∀ k, ∃ i, k ∈ Q i) ∧ ∃ z : Eu d, ∀ i, z ∈ convexHull ℝ ((toEu d ∘ P) '' (Q i : Set (I d r)))}

lemma convEu (P : Pos d r) (s : Set (I d r)) (y : E d) :
    toEu d y ∈ convexHull ℝ ((toEu d ∘ P) '' s) ↔ y ∈ convexHull ℝ (P '' s) := by
  rw [Set.image_comp]
  change _ ∈ convexHull ℝ ((toEu d).toLinearMap '' _) ↔ _
  rw [← LinearMap.image_convexHull]
  exact (toEu d).injective.mem_set_image

def box (l : Lab d r) (c : Fin r) := univ.filter (fun i => l i = c)
lemma boxSet (l : Lab d r) (c : Fin r) :
    (box l c : Set (I d r)) = {i | l i = c} := by ext; simp [box]

lemma ordCount (P : Pos d r) : Nat.card (Hits P) = (ord P).ncard := by
  have ok (l : Lab d r) (h : hit P l) : box l ∈ ord P := by
    obtain ⟨y,hy⟩ := h
    refine ⟨fun i => ?_,?_,fun k => ⟨l k,by simp [box]⟩,toEu d y, fun i => ?_⟩
    · obtain ⟨_,⟨j,hj,rfl⟩⟩ := convexHull_nonempty_iff.mp ⟨y,hy i⟩
      exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
    · intro i j ne
      apply disjoint_left.mpr
      intro k h1 h2
      exact ne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    · rw [convEu,boxSet]; exact hy i
  let f : Hits P → ↥(ord P) := fun l => ⟨box l.1,ok _ l.2⟩
  have inj : Injective f := by
    intro l m e
    have H : box l.val = box m.val := congrArg Subtype.val e
    apply Subtype.ext; funext i
    have hi : i ∈ box l.val (m.val i) := by rw [H]; simp [box]
    exact (mem_filter.mp hi).2
  have sur : Surjective f := by
    rintro ⟨Q,hQ⟩
    obtain ⟨_,hdis,hcover,z,hz⟩ := hQ
    let l : Lab d r := fun k => (hcover k).choose
    have hl (k) := (hcover k).choose_spec
    change ∀ k, k ∈ Q (l k) at hl
    have H : box l = Q := by
      funext i; ext j
      simp only [box, mem_filter, mem_univ, true_and]
      constructor
      · rintro rfl; exact hl j
      · intro h
        by_contra ne
        exact disjoint_left.mp (hdis _ _ ne) (hl j) h
    have hh : hit P l := by
      obtain ⟨y,rfl⟩ := (toEu d).surjective z
      refine ⟨y,fun i => ?_⟩
      rw [← boxSet,H,← convEu]
      exact hz i
    exact ⟨⟨l,hh⟩,Subtype.ext H⟩
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)

def cnt (d r : ℕ) (P : Pos d r) : ℕ :=
  Nat.card {F : Finset (Finset (I d r)) //
    F.card = r ∧ (∀ B ∈ F, B.Nonempty) ∧ (∀ i, ∃! B, B ∈ F ∧ i ∈ B) ∧
    ∃ y, ∀ B ∈ F, y ∈ convexHull ℝ (P '' (B : Set (I d r)))}

def mn (d r : ℕ) := sInf {m : ℕ | ∃ P, cnt d r P = m}

def ClosedCounts := ∀ d r k : ℕ, IsClosed {P | k ≤ cnt d r P}
def OrderedCounts := ∀ (d r : ℕ) (P : Pos d r), 1 ≤ r →
    (ord P).ncard = r.factorial * cnt d r P

lemma minimizing (h : ClosedCounts) (d : ℕ) (hr : 2 ≤ r) :
    ∃ P : Pos d r, needed P ∧ cnt d r P = mn d r := by
  have E : ∃ P, cnt d r P = mn d r :=
    Nat.sInf_mem (s:={m | ∃ P, cnt d r P = m}) ⟨_,(0 : Pos d r),rfl⟩
  obtain ⟨P,hP⟩ := E
  obtain ⟨Q,hQ,nQ⟩ := pick hr _ (h d r (mn d r + 1)).isOpen_compl
    ⟨P,show ¬ mn d r + 1 ≤ cnt d r P by omega⟩
  change ¬ mn d r + 1 ≤ cnt d r Q at hQ
  exact ⟨Q,nQ,le_antisymm (by omega) (Nat.sInf_le (s:={m | ∃ P, cnt d r P = m}) ⟨Q,rfl⟩)⟩

lemma joinBound (h : ClosedCounts) (k : OrderedCounts) (r a b : ℕ) (hr : 2 ≤ r) :
    mn (a+b+1) r ≤ (r-1).factorial * mn a r * mn b r := by
  obtain ⟨P,np,hp⟩ := minimizing h a hr
  obtain ⟨Q,nq,hq⟩ := minimizing h b hr
  have H := countHits P Q np nq
  have eo (D : ℕ) (X : Pos D r) :
      Nat.card (Hits X) = r.factorial * cnt D r X := (ordCount X).trans (k D r X (by omega))
  rw [eo,eo,eo,hp,hq] at H
  have fact : r.factorial = r * (r-1).factorial := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ r by omega)] using Nat.factorial_succ (r-1)
  refine le_trans (show mn (a+b+1) r ≤ cnt _ _ (merged P Q) from
    Nat.sInf_le (s:={m | ∃ P, cnt (a+b+1) r P = m}) ⟨_,rfl⟩) ?_
  apply Nat.le_of_mul_le_mul_right _ (show 0 < r.factorial * r from
    Nat.mul_pos (Nat.factorial_pos _) (by omega))
  calc
    _ = r.factorial * cnt _ _ (merged P Q) * r := by ring
    _ ≤ _ := H
    _ = _ := by rw [fact]; ring


section Growth
variable (M : ℕ → ℕ) (F : ℕ)
variable (J : ∀ a b, M (a+b+1) ≤ F * M a * M b)
variable (Z : M 0 = 1)

include J Z in
lemma stepBound (d : ℕ) : M (d+1) ≤ F * M d := by simpa [Z] using J d 0

include J Z in
lemma repeated (a d k : ℕ) (hk : (a+1)*k ≤ d+1) :
    (F^a)^k * M d ≤ F^d * (M a)^k := by
  induction k generalizing d with
  | zero =>
    simp only [pow_zero, one_mul, mul_one]
    induction d with
    | zero => simp [Z]
    | succ d ih =>
      rw [pow_succ']
      exact (stepBound M F J Z d).trans (Nat.mul_le_mul_left _ (ih (by simp)))
  | succ k ih =>
    rw [Nat.mul_succ] at hk
    by_cases h : d = a
    · subst d
      have h0 : k = 0 := by nlinarith
      rw [h0]; simp
    have hd : d = a + (d-a-1) + 1 := by omega
    let b := d-a-1
    have B := ih b (by unfold b; omega)
    have e : d = a + b + 1 := hd
    rw [e]
    calc
      _ ≤ (F^a)^(k+1) * (F * M a * M b) := Nat.mul_le_mul_left _ (J _ _)
      _ = (F^a * F * M a) * ((F^a)^k * M b) := by ring
      _ ≤ (F^a * F * M a) * (F^b * (M a)^k) := Nat.mul_le_mul_left _ B
      _ = _ := by ring

include J Z in
lemma growth (pos : 0 < F) :
    (∀ d : ℕ, 1 ≤ d → F ^ d ≤ M d) ↔
      (∀ c : ℝ, 0 < c → c < 1 → ∀ D0 : ℕ, ∃ d : ℕ, D0 ≤ d ∧
        c ^ d * (F : ℝ)^d ≤ (M d : ℝ)) := by
  constructor
  · intro h c hc hl D
    refine ⟨D+1,by omega,?_⟩
    have a : c^(D+1) ≤ 1 := pow_le_one₀ hc.le hl.le
    have b : (F : ℝ)^(D+1) ≤ (M (D+1) : ℝ) := by exact_mod_cast h (D+1) (by omega)
    exact (mul_le_of_le_one_left (by positivity) a).trans b
  intro H a ha
  by_contra! bad
  have bad' : (M a : ℝ) < (F : ℝ)^a := by exact_mod_cast bad
  let k := 2*(a+1)
  have cont : Continuous (fun c : ℝ => (F : ℝ)^a * c^k) := by fun_prop
  have ht : ∀ᶠ c : ℝ in 𝓝[<] 1, (M a : ℝ) < (F : ℝ)^a * c^k :=
    (cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (lt_mem_nhds (by simpa using bad' : (M a : ℝ) < (F : ℝ)^a * 1^k))
  obtain ⟨c,hc,h0,h1⟩ := (ht.and ((eventually_gt_nhds (show (0:ℝ)<1 by norm_num)
    |>.filter_mono nhdsWithin_le_nhds).and eventually_mem_nhdsWithin)).exists
  change c < 1 at h1
  obtain ⟨d,hd,hM⟩ := H c h0 h1 a
  let j := (d+1)/(a+1)
  have hj : 0 < j := Nat.div_pos (by omega) (by omega)
  have U := repeated M F J Z a d j (Nat.mul_div_le _ _)
  have V : ((F : ℝ)^a)^j * M d ≤ (F : ℝ)^d * (M a : ℝ)^j := by exact_mod_cast U
  have B : d ≤ k * j := by
    have Hm : d+1 < (a+1)*(j+1) := by
      rw [Nat.mul_comm]
      exact (Nat.div_lt_iff_lt_mul (by omega : 0 < a+1)).mp (Nat.lt_succ_self _)
    unfold k; nlinarith
  have X := pow_lt_pow_left₀ hc (Nat.cast_nonneg _) hj.ne'
  have Y := pow_le_pow_of_le_one h0.le h1.le B
  have fp : 0 < (F : ℝ) := by exact_mod_cast pos
  apply (lt_irrefl ((F : ℝ)^d * (M a : ℝ)^j))
  calc
    _ < (F : ℝ)^d * ((F : ℝ)^a * c^k)^j := mul_lt_mul_of_pos_left X (by positivity)
    _ = ((F : ℝ)^a)^j * (c^(k*j) * (F : ℝ)^d) := by ring
    _ ≤ ((F : ℝ)^a)^j * (c^d * (F : ℝ)^d) := by gcongr
    _ ≤ ((F : ℝ)^a)^j * M d := by gcongr
    _ ≤ _ := V
end Growth


abbrev Parts (P : Pos d r) := {F : Finset (Finset (I d r)) //
    F.card = r ∧ (∀ B ∈ F, B.Nonempty) ∧ (∀ i, ∃! B, B ∈ F ∧ i ∈ B) ∧
    ∃ y, ∀ B ∈ F, y ∈ convexHull ℝ (P '' (B : Set (I d r)))}

abbrev LParts (P : Pos d r) := Σ F : Parts P, Fin r ≃ ↥F.1

def arrange (P : Pos d r) (F : LParts P) : Fin r → Finset (I d r) := fun c => (F.2 c).val

lemma setArrange (P : Pos d r) (F : LParts P) : univ.image (arrange P F) = F.1.1 := by
  ext B
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact (F.2 i).property
  · intro h
    obtain ⟨i,hi⟩ := F.2.surjective ⟨B,h⟩
    exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩

lemma arrangeGood (P : Pos d r) (F : LParts P) : arrange P F ∈ ord P := by
  obtain ⟨_,hn,hu,y,hy⟩ := F.1.property
  refine ⟨fun i => hn _ (F.2 i).property,?_,?_,toEu d y, fun i => ?_⟩
  · intro i j ne
    apply disjoint_left.mpr
    intro k h₁ h₂
    exact ne (F.2.injective (Subtype.ext ((hu k).unique
      ⟨(F.2 i).property,h₁⟩ ⟨(F.2 j).property,h₂⟩)))
  · intro k
    obtain ⟨B,⟨hB,hk⟩,_⟩ := hu k
    obtain ⟨i,hi⟩ := F.2.surjective ⟨B,hB⟩
    exact ⟨i,by unfold arrange; rw [hi]; exact hk⟩
  · rw [convEu]; exact hy _ (F.2 i).property

lemma ordered : OrderedCounts := by
  classical
  intro d r P _
  let f : LParts P → ↥(ord P) := fun F => ⟨arrange P F,arrangeGood P F⟩
  have hj : Injective f := by
    rintro ⟨F,i⟩ ⟨G,j⟩ h
    have E : arrange P ⟨F,i⟩ = arrange P ⟨G,j⟩ := congrArg Subtype.val h
    have e : F = G := by
      apply Subtype.ext
      exact (setArrange P ⟨F,i⟩).symm.trans ((congrArg (fun v => univ.image v) E).trans
        (setArrange P ⟨G,j⟩))
    subst G
    have eq : i = j := Equiv.ext (fun c => Subtype.ext (congrFun E c))
    subst j; rfl
  have hs : Surjective f := by
    rintro ⟨Q,hn,hd,hc,y,hy⟩
    have hq : Injective Q := by
      intro i j e
      obtain ⟨k,hk⟩ := hn i
      by_contra ne
      exact disjoint_left.mp (hd _ _ ne) hk (e ▸ hk)
    let F : Parts P := ⟨univ.image Q,by
      refine ⟨by rw [card_image_of_injective _ hq]; simp,?_,?_,(toEu d).symm y,?_⟩
      · intro B hB; obtain ⟨i,_,rfl⟩ := mem_image.mp hB; exact hn i
      · intro k
        obtain ⟨i,hi⟩ := hc k
        refine ⟨Q i,⟨mem_image_of_mem Q (mem_univ i),hi⟩,?_⟩
        rintro B ⟨hB,hk⟩
        obtain ⟨j,_,rfl⟩ := mem_image.mp hB
        exact congrArg Q (by by_contra ne; exact disjoint_left.mp (hd _ _ ne) hk hi)
      · intro B hB; obtain ⟨i,_,rfl⟩ := mem_image.mp hB
        rw [← convEu, LinearEquiv.apply_symm_apply]
        exact hy i⟩
    let e : Fin r ≃ ↥F.1 := Equiv.ofBijective
      (fun i => ⟨Q i,mem_image_of_mem Q (mem_univ i)⟩) (by
        constructor
        · exact fun _ _ h => hq (congrArg Subtype.val h)
        · rintro ⟨B,hB⟩
          obtain ⟨i,_,rfl⟩ := mem_image.mp hB
          exact ⟨i,rfl⟩)
    exact ⟨⟨F,e⟩,rfl⟩
  have num (F : Parts P) : Nat.card (Fin r ≃ ↥F.val) = r.factorial := by
    let e : Fin r ≃ ↥F.val := Fintype.equivOfCardEq (by simp [F.property.1])
    rw [Nat.card_eq_fintype_card,Fintype.card_equiv e,Fintype.card_fin]
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective f ⟨hj,hs⟩)]
  change Nat.card (Σ F : Parts P, Fin r ≃ ↥F.val) = r.factorial * Nat.card (Parts P)
  rw [Nat.card_sigma]
  simp only [num,sum_const,card_univ,smul_eq_mul,Nat.card_eq_fintype_card,mul_comm]


lemma inHull {α : Type} [Fintype α] (v : α → E d) (x : E d) :
    x ∈ convexHull ℝ (Set.range v) ↔
      ∃ w : ↥(stdSimplex ℝ α), ∑ i, w.1 i • v i = x := by
  classical
  rw [convexHull_range_eq_exists_affineCombination]
  constructor
  · rintro ⟨s,w,hw,hs,hx⟩
    rw [affineCombination_eq_linear_combination _ _ _ hs] at hx
    let u := fun i => if i ∈ s then w i else 0
    have h : u ∈ stdSimplex ℝ α := by
      constructor
      · intro i; unfold u; split; exact hw _ ‹_›; exact le_rfl
      · simpa [u,← sum_filter] using hs
    refine ⟨⟨u,h⟩,?_⟩
    simpa [u,ite_smul,← sum_filter] using hx
  · rintro ⟨w,rfl⟩
    refine ⟨univ,w.val,fun i _ => w.property.1 i,w.property.2,?_⟩
    exact affineCombination_eq_linear_combination _ _ _ w.property.2

abbrev fiber (l : Lab d r) (c : Fin r) := {i // l i = c}
abbrev weights (l : Lab d r) := ∀ c : Fin r, ↥(stdSimplex ℝ (fiber l c))
def bary (l : Lab d r) (P : Pos d r) (w : weights l) (c : Fin r) :=
  ∑ i : fiber l c, (w c).val i • P i.1

lemma closedHit (hr : 1 ≤ r) (l : Lab d r) : IsClosed {P | hit P l} := by
  let z : Fin r := ⟨0,hr⟩
  let S : Set (Pos d r × weights l) :=
    {x | ∀ c, bary l x.1 x.2 c = bary l x.1 x.2 z}
  have eq : {P | hit P l} = Prod.fst '' S := by
    ext P; constructor
    · rintro ⟨y,h⟩
      have e (c : Fin r) : ∃ w : ↥(stdSimplex ℝ (fiber l c)),
          ∑ i, w.1 i • P i.1 = y := by
        rw [← inHull (fun i : fiber l c => P i.1)]
        have hh := h c
        rw [Set.image_eq_range] at hh
        exact hh
      choose w hw using e
      exact ⟨(P,w),fun c => (hw c).trans (hw z).symm,rfl⟩
    · rintro ⟨⟨P,w⟩,h,rfl⟩
      refine ⟨bary l P w z, fun c => ?_⟩
      rw [Set.image_eq_range,inHull]
      exact ⟨w c,h c⟩
  rw [eq]
  let (c : Fin r) : CompactSpace ↥(stdSimplex ℝ (fiber l c)) :=
    isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ (fiber l c))
  apply isClosedMap_fst_of_compactSpace
  unfold S; rw [Set.ofPred_forall]; apply isClosed_iInter; intro c
  have C (i : Fin r) : Continuous (fun y : Pos d r × weights l => bary l y.1 y.2 i) := by
    apply continuous_finsetSum
    intro j _
    have U : Continuous (fun y : Pos d r × weights l => y.2 i) :=
      (continuous_apply i).comp (continuous_snd (X := Pos d r) (Y := weights l))
    have V : Continuous (fun y : Pos d r × weights l => y.1 j.val) :=
      (continuous_apply j.val).comp (continuous_fst (X := Pos d r) (Y := weights l))
    exact ((continuous_apply j).comp U.subtype_val).smul V
  exact isClosed_eq (C c) (C z)

lemma closed : ClosedCounts := by
  classical
  intro d r k
  by_cases hr : 1 ≤ r
  · apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro P hp
    change ¬ k ≤ cnt d r P at hp
    have ev : ∀ᶠ Q in 𝓝 P, ∀ l, hit Q l → hit P l := by
      rw [eventually_all]; intro l
      by_cases h : hit P l
      · exact Eventually.of_forall (fun _ _ => h)
      · exact ((closedHit hr l).isOpen_compl.eventually_mem h).mono
          (fun _ hn he => (hn he).elim)
    apply mem_of_superset ev
    intro Q hQ
    have hu : Nat.card (Hits Q) ≤ Nat.card (Hits P) := Nat.card_le_card_of_injective
      (fun x => ⟨x.1,hQ _ x.2⟩) (fun x y e => Subtype.ext (congrArg (fun z : Hits P => z.val) e))
    rw [ordCount,ordCount,ordered d r Q hr,ordered d r P hr] at hu
    exact fun h => hp (le_trans h (Nat.le_of_mul_le_mul_left hu (Nat.factorial_pos _)))
  · have h0 : r = 0 := by omega
    subst r
    have E (P : Pos d 0) : cnt d 0 P = 0 := by
      let : IsEmpty (Parts P) := ⟨fun F => by
        obtain ⟨A,⟨ha,_⟩,_⟩ := F.2.2.2.1 (rt d 0)
        simp [card_eq_zero.mp F.2.1] at ha⟩
      change Nat.card (Parts P) = 0
      simp
    simp only [E]
    exact isClosed_const

lemma zeroCount (hr : 2 ≤ r) : mn 0 r = 1 := by
  classical
  obtain ⟨P,_,hp⟩ := minimizing closed 0 hr
  have H : Fintype.card (I 0 r) = Fintype.card (Fin r) := by
    simp [I,n]; omega
  let e : I 0 r ≃ Fin r := Fintype.equivOfCardEq H
  have sur (l : Hits P) : Surjective l.1 := by
    obtain ⟨y,h⟩ := l.2
    intro c
    obtain ⟨_,⟨i,hi,rfl⟩⟩ := convexHull_nonempty_iff.mp ⟨y,h c⟩
    exact ⟨i,hi⟩
  let f : (I 0 r ≃ Fin r) → Hits P := fun l => ⟨l,0,by
    intro c
    apply subset_convexHull
    exact ⟨l.symm c,l.apply_symm_apply _,Subsingleton.elim _ _⟩⟩
  have hf : Bijective f := by
    constructor
    · intro x y h; exact Equiv.ext (fun i => congrFun (congrArg (fun z : Hits P => z.val) h) i)
    · intro l; exact ⟨Equiv.ofBijective l.1
        ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨sur l,H⟩),rfl⟩
  have eq := Nat.card_congr (Equiv.ofBijective f hf)
  rw [ordCount,ordered 0 r P (by omega),hp,Nat.card_eq_fintype_card,Fintype.card_equiv e,H,
    Fintype.card_fin] at eq
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos r) (by rwa [mul_one,eq_comm])

end RootPair
end

open RootPair

theorem Conjectures.SierksmaTverberg.CommonRootJoinAndGrowthRate : (by
  let TverbergValid :
      (∀ (d r : ℕ), (Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ)) →
        Finset (Finset (Fin ((r - 1) * (d + 1) + 1))) → Prop) :=
    fun d r P F =>
      F.card = r ∧ (∀ B ∈ F, B.Nonempty) ∧
      (∀ i : Fin ((r - 1) * (d + 1) + 1), ∃! B, B ∈ F ∧ i ∈ B) ∧
      ∃ y : Fin d → ℝ, ∀ B ∈ F, y ∈ convexHull ℝ (P '' (B : Set (Fin ((r - 1) * (d + 1) + 1))))
  let TverbergCount :
      (∀ (d r : ℕ), (Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ)) → ℕ) :=
    fun d r P =>
      Nat.card {F : Finset (Finset (Fin ((r - 1) * (d + 1) + 1))) // TverbergValid d r P F}
  let TverbergMin : (ℕ → ℕ → ℕ) :=
    fun d r =>
      sInf {m : ℕ | ∃ P : Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ), TverbergCount d r P = m}
  exact
    (∀ (r a b : ℕ), 2 ≤ r →
      TverbergMin (a + b + 1) r ≤ (r - 1).factorial * TverbergMin a r * TverbergMin b r) ∧
    (∀ (r d : ℕ), 2 ≤ r →
      TverbergMin (d + 1) r ≤ (r - 1).factorial * TverbergMin d r) ∧
    (∀ (r a d : ℕ), 2 ≤ r → 1 ≤ a → 1 ≤ d →
      (((r - 1).factorial ^ a) ^ ((d + 1) / (a + 1))) * TverbergMin d r ≤
        (r - 1).factorial ^ d * (TverbergMin a r) ^ ((d + 1) / (a + 1))) ∧
    (∀ (r : ℕ), 2 ≤ r →
      ((∀ d : ℕ, 1 ≤ d → (r - 1).factorial ^ d ≤ TverbergMin d r) ↔
        (∀ c : ℝ, 0 < c → c < 1 → ∀ D0 : ℕ, ∃ d : ℕ, D0 ≤ d ∧
          c ^ d * ((r - 1).factorial : ℝ) ^ d ≤ (TverbergMin d r : ℝ))))) := by
  intro TverbergValid TverbergCount TverbergMin
  have J (r a b : ℕ) (hr : 2 ≤ r) := joinBound closed ordered r a b hr
  refine ⟨J, ?_, ?_, ?_⟩
  · intro r d hr
    exact stepBound (fun t => mn t r) (r-1).factorial (fun i j => J r i j hr) (zeroCount hr) d
  · intro r a d hr _ _
    exact repeated (fun t => mn t r) (r-1).factorial (fun i j => J r i j hr)
      (zeroCount hr) a d _ (Nat.mul_div_le _ _)
  · intro r hr
    exact growth (fun t => mn t r) (r-1).factorial (fun i j => J r i j hr)
      (zeroCount hr) (Nat.factorial_pos _)
