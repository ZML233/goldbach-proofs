import Mathlib

namespace SC21
open Finset
open scoped Classical
noncomputable section
variable {n : ℕ}
abbrev Pt (n : ℕ) := Finset (Fin n)
abbrev Fam (n : ℕ) := Finset (Pt n)
abbrev Ev (n : ℕ) := Pt n → Prop

def lower (P : Ev n) := ∀ ⦃X Y⦄, X ⊆ Y → P Y → P X
def upper (P : Ev n) := ∀ ⦃X Y⦄, X ⊆ Y → P X → P Y
def link (K : Fam n) (T : Pt n) : Ev n := fun X => X ∪ T ∈ K
def rate (z : ℝ) := Real.exp z - 1
def rho (z : ℝ) := 1 - Real.exp (-z)
def Z (K : Fam n) (z : ℝ) := ∑ X ∈ K, (rate z) ^ X.card
def wt (K : Fam n) (z : ℝ) (X : Pt n) := rate z ^ X.card / Z K z
def prob (K : Fam n) (z : ℝ) (P : Ev n) := ∑ X ∈ K with P X, wt K z X

structure Domain (K : Fam n) : Prop where
  emp : ∅ ∈ K
  down : lower (fun X => X ∈ K)

structure Law (K : Fam n) (p t : ℝ) : Prop extends Domain K where
  pp : 0 < p
  pu : p ≤ 1
  tl : p/2 < t
  tu : t ≤ p
  compare : ∀ (P : Ev n), lower P → prob K t P ≤ prob K (p/8) P ^ 2

variable {K : Fam n} {p t z : ℝ} {P Q : Ev n} {X Y A T : Pt n}

lemma rate_pos (hz : 0 < z) : 0 < rate z := sub_pos.mpr (Real.one_lt_exp_iff.mpr hz)
lemma rho_pos (hz : 0 < z) : 0 < rho z :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hz))

lemma rate_low (z : ℝ) : z ≤ rate z := by unfold rate; linarith [Real.add_one_le_exp z]
lemma rho_le (z : ℝ) : rho z ≤ z := by unfold rho; linarith [Real.add_one_le_exp (-z)]
lemma rho_low (hz : 0 < z) (hu : z ≤ 1) : z/2 ≤ rho z := by
  unfold rho
  rw [Real.exp_neg]
  have a := Real.add_one_le_exp z
  have h : 1 ≤ (1-z/2)*Real.exp z :=
    calc
      _ ≤ (1-z/2)*(z+1) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left a (by linarith)
  have : (Real.exp z)⁻¹ ≤ 1-z/2 := (inv_le_iff_one_le_mul₀ (Real.exp_pos z)).mpr h
  linarith

lemma rate_le (hz : 0 < z) (hu : z ≤ 1) : rate z ≤ 2*z := by
  have a := convexOn_exp.2 (Set.mem_univ (1:ℝ)) (Set.mem_univ (0:ℝ)) hz.le
    (sub_nonneg.mpr hu) (by ring : z + (1-z) = 1)
  simp only [smul_eq_mul, mul_one, mul_zero, add_zero, Real.exp_zero] at a
  unfold rate
  nlinarith [Real.exp_one_lt_d9]

lemma Law.tp (h : Law K p t) : 0 < t := by linarith [h.tl,h.pp]
lemma Law.sp (h : Law K p t) : 0 < p/8 := by linarith [h.pp]
lemma Law.rcompare (h : Law K p t) : rho t ≤ 16 * rho (p/8) := by
  linarith [h.tu,rho_le t,rho_low h.sp (by linarith [h.pu])]
lemma Law.lcompare (h : Law K p t) : rate t ≤ 16 * rate (p/8) := by
  linarith [h.tu,rate_le h.tp (h.tu.trans h.pu), rate_low (p/8)]

lemma Domain.linklow (h : Domain K) (A : Pt n) : lower (link K A) :=
  fun _ _ sub a => h.down (union_subset_union sub (Subset.refl A)) a
lemma Domain.lmem (h : Domain K) {A X : Pt n} (hx : link K A X) : X ∈ K :=
  h.down subset_union_left hx

lemma zp (h : Domain K) (hz : 0 < z) : 0 < Z K z := by
  have := rate_pos hz
  exact sum_pos (fun _ _ => pow_pos this _) ⟨∅,h.emp⟩
lemma wp (h : Domain K) (hz : 0 < z) (X : Pt n) : 0 < wt K z X :=
  div_pos (pow_pos (rate_pos hz) _) (zp h hz)
lemma wn (hz : 0 < z) (X : Pt n) : 0 ≤ wt K z X :=
  div_nonneg (pow_nonneg (rate_pos hz).le _) (sum_nonneg fun _ _ => pow_nonneg (rate_pos hz).le _)
lemma pn (K : Fam n) (hz : 0 < z) (P : Ev n) : 0 ≤ prob K z P :=
  sum_nonneg (fun _ _ => wn hz _)
lemma prob_one (h : Domain K) (hz : 0 < z) : (∑ X ∈ K, wt K z X) = 1 := by
  unfold wt
  rw [← Finset.sum_div]
  exact div_self (zp h hz).ne'
lemma ple (h : Domain K) (hz : 0 < z) (P : Ev n) : prob K z P ≤ 1 := by
  rw [← prob_one h hz]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun X _ _ => wn hz X

lemma pmono (hz : 0 < z) (a : ∀ X ∈ K, P X → Q X) : prob K z P ≤ prob K z Q :=
  sum_le_sum_of_subset_of_nonneg (fun X hx => by
    obtain ⟨hX,hp⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hX,a X hX hp⟩) fun X _ _ => wn hz X

lemma pcongr (a : ∀ X ∈ K, P X ↔ Q X) : prob K z P = prob K z Q := by
  unfold prob
  rw [filter_congr a]

lemma pc (h : Domain K) (hz : 0 < z) (P : Ev n) :
    prob K z (fun X => ¬ P X) = 1 - prob K z P := by
  rw [eq_sub_iff_add_eq, ← prob_one h hz]
  simp only [prob, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro X _
  by_cases a : P X <;> simp [a]

lemma Law.sq (h : Law K p t) (hl : lower P) : prob K t P ≤ prob K (p/8) P ^ 2 := by
  exact h.compare P hl
lemma Law.rise (h : Law K p t) (hu : upper P) : prob K (p/8) P ≤ prob K t P := by
  have hc : lower (fun X => ¬ P X) := fun _ _ sub a b => a (hu sub b)
  have a := h.sq hc
  have b := pn K h.sp P
  have c := ple h.toDomain h.sp P
  rw [pc h.toDomain h.tp, pc h.toDomain h.sp] at a
  nlinarith

lemma wunion (K : Fam n) (z : ℝ) (hd : Disjoint X Y) :
    wt K z (X ∪ Y) = wt K z X * rate z ^ Y.card := by
  unfold wt
  rw [card_union_of_disjoint hd,pow_add]
  ring

lemma sumPow {α : Type} (V : Finset α) (a : ℝ) :
    ∑ W ∈ V.powerset, a ^ W.card = (1+a)^V.card := by
  simpa [add_comm] using sum_pow_mul_eq_add_pow a 1 V

lemma sum_cap {α : Type} {S : Finset α} {f : α → ℝ} {c : ℝ} (h : ∀ x ∈ S, f x ≤ c) :
    ∑ x ∈ S, f x ≤ S.card*c := by
  simpa using sum_le_card_nsmul S f c h

lemma coverSum {α β : Type} {S : Finset α} {T : Finset β}
    {f : α → ℝ} {g : β → ℝ} (F : α → β)
    (hF : ∀ i ∈ S, F i ∈ T) (_hg : ∀ j ∈ T, 0 ≤ g j)
    (h : ∀ j ∈ T, ∑ i ∈ S with F i = j, f i ≤ g j) :
    ∑ i ∈ S, f i ≤ ∑ j ∈ T, g j := by
  rw [← sum_fiberwise_of_maps_to hF f]
  exact sum_le_sum h

lemma pcover {α : Type} (hz : 0 < z) (S : Finset α) (Q : α → Ev n)
    (h : ∀ X ∈ K, P X → ∃ i ∈ S, Q i X) :
    prob K z P ≤ ∑ i ∈ S, prob K z (Q i) := by
  unfold prob
  simp only [sum_filter]
  rw [sum_comm (s := S)]
  apply sum_le_sum
  intro X hX
  have hn : ∀ i ∈ S, 0 ≤ if Q i X then wt K z X else 0 :=
    fun _ _ => by split; exact wn hz _; exact le_rfl
  by_cases hx : P X
  · obtain ⟨i,hi,qi⟩ := h X hX hx
    simpa only [ite_eq_left hx,ite_eq_left qi] using single_le_sum hn hi
  · simpa only [ite_eq_right hx] using sum_nonneg hn

lemma por (hz : 0 < z) {D : Ev n} (a : ∀ X ∈ K, D X → P X ∨ Q X) :
    prob K z D ≤ prob K z P + prob K z Q := by
  unfold prob
  simp only [sum_filter]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro X hX
  have w := wn (K:=K) hz X
  have h := a X hX
  split_ifs <;> grind

def hit (H : Fam n) : Ev n := fun X => ∃ E ∈ H, E ⊆ X
def rankLE (H : Fam n) (d : ℕ) := ∀ E ∈ H, E.card ≤ d
def restrictH (H : Fam n) (M : Pt n) : Fam n := H.filter (fun E => E ⊆ M)
def piv (H : Fam n) (T : Pt n) : Ev n := fun X =>
  hit H X ∧ ∀ E ∈ H, E ⊆ X → T ⊆ E
def DD (d : ℕ) : ℝ := 256 * (d : ℝ)
def capacity (H : Fam n) (w : Pt n → ℝ) (T : Pt n) :=
  ∑ E ∈ H with T ⊆ E, w E
def total (H : Fam n) (w : Pt n → ℝ) := ∑ E ∈ H, w E
def pack (H : Fam n) (w : Pt n → ℝ) (b : ℝ) : Prop :=
  (∀ E ∈ H, 0 ≤ w E) ∧ total H w ≤ 1 ∧ ∀ T : Pt n, T ≠ ∅ → capacity H w T ≤ b ^ T.card
def cover (H G : Fam n) := ∅ ∉ G ∧ ∀ E ∈ H, hit G E
def cost (q : ℝ) (G : Fam n) := ∑ T ∈ G, q ^ T.card
def tau (q : ℝ) (H : Fam n) := sInf {w : ℝ | ∃ G : Fam n, cover H G ∧ w = cost q G}
lemma hit_up (H : Fam n) : upper (hit H) := by
  rintro X Y h ⟨E,he,sub⟩
  exact ⟨E,he,sub.trans h⟩
lemma DD_ge {d : ℕ} (hd : 1 ≤ d) : 256 ≤ DD d := by
  have a : (1:ℝ) ≤ d := by exact_mod_cast hd
  unfold DD
  linarith
end
end SC21

namespace SC21
open Finset
open scoped Classical
noncomputable section
variable {n : ℕ}
variable {K : Fam n} {p t z : ℝ} {P Q : Ev n} {X Y A T V : Pt n}

def outsideFamily (K : Fam n) (V : Pt n) := K.filter (fun X => Disjoint X V)
def slice (K : Fam n) (V Y : Pt n) (P : Ev n) :=
  V.powerset.filter (fun W => Y ∪ W ∈ K ∧ P (Y ∪ W))

lemma mslice : X ∈ slice K V Y P ↔ X ⊆ V ∧ Y ∪ X ∈ K ∧ P (Y ∪ X) := by
  simp only [slice,mem_filter,mem_powerset]

lemma outside_union (hd : Disjoint Y V) (h : X ⊆ V) : (Y ∪ X) \ V = Y := by
  ext i
  have h1 : i ∈ Y → i ∈ V → False := fun y v => disjoint_left.mp hd y v
  have h2 : i ∈ X → i ∈ V := fun p => h p
  simp only [mem_union,mem_sdiff]
  tauto

lemma inside_union (hd : Disjoint Y V) (h : X ⊆ V) : (Y ∪ X) ∩ V = X := by
  ext i
  have h1 : i ∈ Y → i ∈ V → False := fun y v => disjoint_left.mp hd y v
  have h2 : i ∈ X → i ∈ V := fun p => h p
  simp only [mem_union,mem_inter]
  tauto

lemma union_parts (X V : Pt n) : X \ V ∪ X ∩ V = X := by
  ext i; simp only [mem_union,mem_sdiff,mem_inter]; tauto

lemma left_disj (X V : Pt n) : Disjoint (X \ V) V :=
  disjoint_left.mpr fun _ e => (mem_sdiff.mp e).2

lemma ext_of (h : Domain K) (V : Pt n) (a : X ∈ K) : X \ V ∈ outsideFamily K V :=
  mem_filter.mpr ⟨h.down sdiff_subset a,left_disj X V⟩

lemma split_sum (h : Domain K) (V : Pt n) (P : Ev n) (f : Pt n → ℝ) :
    (∑ X ∈ K with P X, f X) =
    ∑ Y ∈ outsideFamily K V, ∑ W ∈ slice K V Y P, f (Y ∪ W) := by
  have map : ∀ X ∈ K.filter P, X \ V ∈ outsideFamily K V :=
    fun _ hX => ext_of h V (mem_filter.mp hX).1
  rw [← sum_fiberwise_of_maps_to (g:=fun X => X \ V) map f]
  refine sum_congr rfl fun Y hy => ?_
  have dy := (mem_filter.mp hy).2
  refine sum_bij' (fun X _ => X ∩ V) (fun W _ => Y ∪ W) ?_ ?_ ?_ ?_ ?_
  · intro X hx
    obtain ⟨hx0,ex⟩ := mem_filter.mp hx
    subst Y
    exact mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right, by
      rw [union_parts]; exact mem_filter.mp hx0⟩
  · intro W hw
    obtain ⟨hw,a,b⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨a,b⟩,outside_union dy (mem_powerset.mp hw)⟩
  · intro X hx
    rw [← (mem_filter.mp hx).2,union_parts]
  · intro W hw
    exact inside_union dy (mem_powerset.mp (mem_filter.mp hw).1)

  · intro X hx
    rw [← (mem_filter.mp hx).2,union_parts]

lemma split_prob (h : Domain K) (z : ℝ) (V : Pt n) (P : Ev n) :
    prob K z P =
    ∑ Y ∈ outsideFamily K V, wt K z Y * ∑ W ∈ slice K V Y P, rate z ^ W.card := by
  unfold prob
  rw [split_sum h V P]
  refine sum_congr rfl fun Y hy => ?_
  rw [mul_sum]
  refine sum_congr rfl fun W hw => ?_
  exact wunion K z (Disjoint.mono_right (mem_powerset.mp (mem_filter.mp hw).1) (mem_filter.mp hy).2)

lemma union_self_of {Y W T : Pt n} (hw : W ⊆ T) : Y ∪ W ∪ T = Y ∪ T := by
  rw [union_assoc,union_eq_right.mpr hw]

lemma rho_rate (z : ℝ) : rho z * (1 + rate z) = rate z := by
  unfold rho rate
  rw [Real.exp_neg]
  have := (Real.exp_pos z).ne'
  field_simp
  ring

lemma force (h : Domain K) (z : ℝ) (T : Pt n) (P : Ev n) :
    prob K z (fun X => T ⊆ X ∧ P X) =
    rho z ^ T.card * prob K z (fun X => link K T X ∧ P (X ∪ T)) := by
  rw [split_prob h z T, split_prob h z T, mul_sum]
  refine sum_congr rfl fun Y hy => ?_
  have dy := (mem_filter.mp hy).2
  by_cases hyT : Y ∪ T ∈ K ∧ P (Y ∪ T)
  · have s1 : slice K T Y (fun X => T ⊆ X ∧ P X) = {T} := by
      ext W
      rw [mslice,mem_singleton]
      constructor
      · rintro ⟨a,_,b,_⟩
        exact Subset.antisymm a (fun i hi => (mem_union.mp (b hi)).resolve_left
          (fun e => disjoint_left.mp dy e hi))
      · rintro rfl
        exact ⟨Subset.rfl,hyT.1,subset_union_right,hyT.2⟩
    have s2 : slice K T Y (fun X => link K T X ∧ P (X ∪ T)) = T.powerset := by
      ext W; rw [mslice,mem_powerset]
      refine and_iff_left_of_imp fun hw => ?_
      unfold link
      rw [union_self_of hw]
      exact ⟨h.down (union_subset_union (Subset.refl _) hw) hyT.1,hyT⟩
    rw [s1,s2,sum_singleton,sumPow,mul_left_comm,← mul_pow,rho_rate]
  · have s1 : slice K T Y (fun X => T ⊆ X ∧ P X) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro W hw
      obtain ⟨a,b,c,d⟩ := mslice.mp hw
      have eq : W = T := Subset.antisymm a (fun i hi =>
        (mem_union.mp (c hi)).resolve_left (fun e => disjoint_left.mp dy e hi))
      exact hyT (eq ▸ (show Y ∪ W ∈ K ∧ P (Y ∪ W) from ⟨b,d⟩))
    have s2 : slice K T Y (fun X => link K T X ∧ P (X ∪ T)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro W hw
      obtain ⟨a,_,b⟩ := mslice.mp hw
      unfold link at b
      rw [union_self_of a] at b
      exact hyT b
    simp [s1,s2]

lemma force_le (h : Domain K) (hz : 0 < z) (T : Pt n) (hl : lower P) :
    prob K z (fun X => T ⊆ X ∧ P X) ≤ rho z ^ T.card * prob K z P := by
  rw [force h z T]
  exact mul_le_mul_of_nonneg_left (pmono hz (fun _ _ a => hl subset_union_left a.2))
    (pow_nonneg (rho_pos hz).le _)

lemma subset_le (h : Domain K) (hz : 0 < z) (T : Pt n) :
    prob K z (fun X => T ⊆ X) ≤ rho z ^ T.card := by
  have a := force_le h hz T (P:=fun _ => True) (fun _ _ _ a => a)
  have b : prob K z (fun _ => True) = 1 := by simpa [prob] using prob_one h hz
  rw [b,mul_one] at a
  simpa using a

lemma Law.rise_force (h : Law K p t) (T : Pt n) (hu : upper P) :
    prob K (p/8) (fun X => link K T X ∧ P (X ∪ T)) ≤
      16 ^ T.card * prob K t (fun X => link K T X ∧ P (X ∪ T)) := by
  have m := h.rise (P:=fun X => T ⊆ X ∧ P X)
    (fun _ _ sub a => ⟨Subset.trans a.1 sub,hu sub a.2⟩)
  rw [force h.toDomain (p/8) T,force h.toDomain t T] at m
  apply le_of_mul_le_mul_left _ (pow_pos (rho_pos h.sp) T.card)
  rw [←mul_assoc, ←mul_pow, mul_comm (rho (p/8))]
  exact m.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (rho_pos h.tp).le h.rcompare _) (pn K h.tp _))

lemma Law.link_lb (h : Law K p t) (ht : T ∈ K) :
    1 ≤ 256 ^ T.card * prob K t (link K T) := by
  have hL : 0 < prob K t (link K T) := by
    exact sum_pos (fun _ _ => wp h.toDomain h.tp _) ⟨∅,mem_filter.mpr
      ⟨h.emp,by simpa [link] using ht⟩⟩
  have A : prob K (p/8) (link K T) ≤ 16 ^ T.card * prob K t (link K T) := by
    simpa using h.rise_force T (P:=fun _ => True) (fun _ _ _ a => a)
  have b := (h.sq (h.linklow T)).trans (pow_le_pow_left₀ (pn K h.sp _) A 2)
  rw [mul_pow,← pow_mul,mul_comm T.card, pow_mul] at b
  norm_num only [show (16:ℝ)^2=256 by norm_num] at b
  apply le_of_mul_le_mul_right _ hL
  rw [one_mul, mul_assoc, ←pow_two]
  exact b
end
end SC21

namespace SC21
open Finset
open scoped Classical
noncomputable section

variable {Ω Γ ι : Type}

def ind (P : Prop) : ℝ := if P then 1 else 0

lemma ind_of {P : Prop} (h : P) : ind P = 1 := by simp [ind,h]
lemma ind_not {P : Prop} (h : ¬ P) : ind P = 0 := by simp [ind,h]
lemma ind_nn (P : Prop) : 0 ≤ ind P := by unfold ind; split <;> norm_num
lemma ind_le (P : Prop) : ind P ≤ 1 := by unfold ind; split <;> norm_num
lemma ind_mono {P Q : Prop} (h : P → Q) : ind P ≤ ind Q := by
  by_cases a : P
  · rw [ind_of a, ind_of (h a)]
  · rw [ind_not a]; exact ind_nn _
lemma ind_mul (P Q : Prop) : ind (P ∧ Q) = ind P * ind Q := by
  by_cases h : P <;> simp [h,ind]
lemma ind_or {R P Q : Prop} (h : R → P ∨ Q) : ind R ≤ ind P + ind Q := by
  by_cases a : R
  · rw [ind_of a]
    rcases h a with b|b
    · rw [ind_of b]; exact le_add_of_nonneg_right (ind_nn _)
    · rw [ind_of b]; exact le_add_of_nonneg_left (ind_nn _)
  · rw [ind_not a]; exact add_nonneg (ind_nn _) (ind_nn _)
lemma ind_union {R : Prop} {Q : ι → Prop} {I : Finset ι}
    (h : R → ∃ i ∈ I, Q i) : ind R ≤ ∑ i ∈ I, ind (Q i) := by
  by_cases a : R
  · obtain ⟨i,hi,hq⟩ := h a
    exact (ind_mono (fun _ => hq)).trans (single_le_sum (f:=fun i => ind (Q i))
      (fun _ _ => ind_nn _) hi)
  · rw [ind_not a]; exact sum_nonneg fun _ _ => ind_nn _
lemma ind_guard {P : Prop} {x y : ℝ} (h : P → x ≤ y) :
    ind P * x ≤ ind P * y := by
  by_cases a : P
  · simpa [ind_of a] using h a
  · simp [ind_not a]
lemma ind_move {P : Prop} {x y : ℝ} (h : P → x = y) :
    ind P * x = ind P * y := by
  by_cases a : P
  · exact congrArg (ind P * ·) (h a)
  · simp [ind_not a]
lemma ind_sum {I : Finset ι} (P : ι → Prop) (f : ι → ℝ) :
    (∑ i ∈ I, ind (P i) * f i) = ∑ i ∈ I with P i, f i := by
  simp [sum_filter, ind]

structure Avg (Ω : Type) where
  supp : Finset Ω
  w : Ω → ℝ
  nn : ∀ i ∈ supp, 0 ≤ w i
  one : ∑ i ∈ supp, w i = 1

namespace Avg
def eval (A : Avg Ω) (f : Ω → ℝ) : ℝ := ∑ i ∈ A.supp, A.w i * f i
instance : CoeFun (Avg Ω) (fun _ => (Ω → ℝ) → ℝ) := ⟨eval⟩

variable (A : Avg Ω) {f g : Ω → ℝ}

lemma congr (h : ∀ i ∈ A.supp, f i = g i) : A f = A g := by
  exact sum_congr rfl (fun i hi => congrArg (A.w i * ·) (h i hi))
lemma mono (h : ∀ i ∈ A.supp, f i ≤ g i) : A f ≤ A g :=
  sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (h i hi) (A.nn i hi))
lemma nonneg (h : ∀ i ∈ A.supp, 0 ≤ f i) : 0 ≤ A f :=
  sum_nonneg (fun i hi => mul_nonneg (A.nn i hi) (h i hi))
lemma ind_nonneg (P : Ω → Prop) : 0 ≤ A (fun i => ind (P i)) :=
  A.nonneg (fun _ _ => ind_nn _)
lemma ind_mono {P Q : Ω → Prop} (h : ∀ i ∈ A.supp, P i → Q i) :
    A (fun i => ind (P i)) ≤ A (fun i => ind (Q i)) :=
  A.mono (fun i hi => SC21.ind_mono (h i hi))
lemma const (c : ℝ) : A (fun _ => c) = c := by
  rw [eval, ← sum_mul,A.one,one_mul]
lemma le_const {c : ℝ} (h : ∀ i ∈ A.supp, f i ≤ c) : A f ≤ c :=
  (A.mono (g:=fun _ => c) h).trans_eq (A.const c)
lemma add (f g : Ω → ℝ) : A (fun i => f i + g i) = A f + A g := by
  simp [eval,mul_add,sum_add_distrib]
lemma sub (f g : Ω → ℝ) : A (fun i => f i - g i) = A f - A g := by
  simp [eval,mul_sub,sum_sub_distrib]
lemma mul (c : ℝ) (f : Ω → ℝ) : A (fun i => c * f i) = c * A f := by
  unfold eval
  rw [Finset.mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm .. 
lemma mul' (f : Ω → ℝ) (c : ℝ) : A (fun i => f i * c) = A f * c := by
  simp [eval, Finset.sum_mul, mul_assoc]
lemma div (f : Ω → ℝ) (c : ℝ) : A (fun i => f i / c) = A f / c := by
  simp only [div_eq_mul_inv,A.mul']
lemma sum (I : Finset ι) (F : Ω → ι → ℝ) :
    A (fun i => ∑ j ∈ I, F i j) = ∑ j ∈ I, A (fun i => F i j) := by
  unfold eval; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
lemma comm (B : Avg Γ) (F : Ω → Γ → ℝ) :
    A (fun i => B (F i)) = B (fun j => A (fun i => F i j)) := by
  unfold eval; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => mul_left_comm ..))
lemma union {P : Ω → Prop} (I : Finset ι) (Q : ι → Ω → Prop)
    (h : ∀ i ∈ A.supp, P i → ∃ j ∈ I, Q j i) :
    A (fun i => ind (P i)) ≤ ∑ j ∈ I, A (fun i => ind (Q j i)) := by
  rw [← A.sum I (fun i j => ind (Q j i))]
  exact A.mono (fun i hi => ind_union (h i hi))
lemma split {P Q R : Ω → Prop} (h : ∀ i ∈ A.supp, R i → P i ∨ Q i) :
    A (fun i => ind (R i)) ≤ A (fun i => ind (P i)) + A (fun i => ind (Q i)) := by
  rw [← A.add]
  exact A.mono (fun i hi => ind_or (h i hi))

lemma fiber [Fintype ι] (X : Ω → ι) (f : Ω → ℝ) :
    A f = ∑ x : ι, A (fun i => ind (X i = x) * f i) := by
  rw [← A.sum univ (fun i x => ind (X i = x) * f i)]
  exact A.congr fun i _ => by simp [ind]
end Avg

variable {n : ℕ} {K : Fam n} {z : ℝ}
def mu (h : Domain K) (hz : 0 < z) : Avg (Pt n) :=
  ⟨K,wt K z,fun _ _ => wn hz _,prob_one h hz⟩

lemma mu_prob (h : Domain K) (hz : 0 < z) (P : Ev n) :
    mu h hz (fun Y => ind (P Y)) = prob K z P := by
  simp [Avg.eval, mu, prob, ind, sum_filter]

end
end SC21

namespace SC21
open Finset
open scoped Classical
noncomputable section

variable {n d : ℕ}

def thick (H : Fam n) (T Y R C : Pt n) (d : ℕ) : Prop :=
  C ⊆ R ∧ C.card ≤ 16*d^2 ∧
  ∀ W ∈ H, W ⊆ Y → W ⊆ R → ∃ v ∈ W, v ∉ T ∧ v ∈ C

def miss (H : Fam n) (T Y R : Pt n) (d : ℕ) : Prop :=
  ¬ ∃ C, thick H T Y R C d

def charge (K H : Fam n) (p : ℝ) (T : Pt n) : ℝ :=
  prob K (p/8) (piv H T) / rho (p/8) ^ T.card

def theta (d : ℕ) := (1 / DD d) ^ 4
def gamma (d : ℕ) := (1 / DD d) ^ 2
def delta (d : ℕ) := (1 / DD d) ^ 2
def beta (d N l : ℕ) : ℝ := theta d * ((1:ℝ)/2)^((N+l-1)/l)
def eta (d N l : ℕ) : ℝ := (theta d)^(2*l) * beta d N l
def zeta (d l : ℕ) : ℝ := (1 / DD d) ^ (3*l)
def rare (N : ℕ) : ℝ := ((1:ℝ)/2)^N
def heavy (K H : Fam n) (p : ℝ) (d N : ℕ) (T : Pt n) : Prop :=
  T ≠ ∅ ∧ rare N * delta d ^ T.card < charge K H p T

end
end SC21

namespace SC21
open Finset
open scoped Classical
noncomputable section

variable {α : Type} [DecidableEq α]

def massBits (p : α → ℝ) (D X : Finset α) : ℝ :=
  (∏ a ∈ X, p a) * ∏ a ∈ D \ X, (1 - p a)
def coins (p : α → ℝ) (hp : ∀ a, p a ∈ Set.Icc 0 1) (D : Finset α) :
    Avg (Finset α) where
  supp := D.powerset
  w := massBits p D
  nn := fun X _ => mul_nonneg (prod_nonneg (fun i _ => (hp i).1))
    (prod_nonneg (fun i _ => sub_nonneg.mpr (hp i).2))
  one := by
    unfold massBits
    rw [← Finset.prod_add p (fun i => 1-p i) D]
    simp

variable {A B D X Y : Finset α} {p : α → ℝ} {hp : ∀ a, p a ∈ Set.Icc 0 1}

lemma coins_mem : X ∈ (coins p hp D).supp ↔ X ⊆ D := mem_powerset

lemma massBits_split (h : Disjoint A B) (hx : X ⊆ A) (hy : Y ⊆ B) :
    massBits p (A ∪ B) (X ∪ Y) = massBits p A X * massBits p B Y := by
  have h₁ : Disjoint X Y := h.mono hx hy
  have h₂ : Disjoint (A \ X) (B \ Y) := h.mono sdiff_subset sdiff_subset
  have e : (A ∪ B) \ (X ∪ Y) = (A \ X) ∪ (B \ Y) := by
    ext a
    have hA : a ∈ X → a ∈ A := fun t => hx t
    have hB : a ∈ Y → a ∈ B := fun t => hy t
    have hC : a ∈ A → a ∉ B := fun t => disjoint_left.mp h t
    simp only [mem_sdiff,mem_union]
    tauto
  unfold massBits
  rw [e, prod_union h₁,prod_union h₂]; ring

lemma coins_union (h : Disjoint A B) (f : Finset α → ℝ) :
    coins p hp (A ∪ B) f =
      coins p hp A (fun X => coins p hp B (fun Y => f (X ∪ Y))) := by
  simp only [Avg.eval, coins, Finset.mul_sum]
  rw [← sum_product' A.powerset B.powerset
    (fun X Y => massBits p A X * (massBits p B Y * f (X ∪ Y)))]
  symm
  refine sum_bij' (fun t _ => t.1 ∪ t.2) (fun Z _ => (Z ∩ A,Z ∩ B)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨X,Y⟩ u
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp (mem_product.mp u).1)
      (mem_powerset.mp (mem_product.mp u).2))
  · intro Z _
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,mem_powerset.mpr inter_subset_right⟩
  · rintro ⟨X,Y⟩ u
    have x : X ⊆ A := mem_powerset.mp (mem_product.mp u).1
    have y : Y ⊆ B := mem_powerset.mp (mem_product.mp u).2
    change ((X ∪ Y) ∩ A,(X ∪ Y) ∩ B) = (X,Y)
    rw [union_inter_distrib_right,union_inter_distrib_right,inter_eq_left.mpr x,
      inter_eq_left.mpr y,disjoint_iff_inter_eq_empty.mp (h.symm.mono_left y),
      disjoint_iff_inter_eq_empty.mp (h.mono_left x),union_empty,empty_union]
  · intro Z u
    change Z ∩ A ∪ Z ∩ B = Z
    rw [← inter_union_distrib_left, inter_eq_left.mpr (mem_powerset.mp u)]
  · rintro ⟨X,Y⟩ u
    rw [massBits_split h (mem_powerset.mp (mem_product.mp u).1)
      (mem_powerset.mp (mem_product.mp u).2),mul_assoc]

lemma coins_slice (h : A ⊆ D) (f : Finset α → ℝ) :
    coins p hp D f =
      coins p hp (D \ A) (fun X => coins p hp A (fun Y => f (X ∪ Y))) := by
  conv_lhs => rw [← sdiff_union_of_subset h]
  exact coins_union (disjoint_left.mpr fun _ u => (mem_sdiff.mp u).2) f


lemma coins_force_full (f : Finset α → ℝ) :
    coins p hp A (fun Y => ind (A ⊆ Y) * f Y) = (∏ a ∈ A, p a) * f A := by
  simp only [Avg.eval,coins]
  rw [sum_eq_single_of_mem A (mem_powerset.mpr (Subset.refl A))]
  · simp [massBits,ind]
  · intro Y hY h
    have ne : ¬ A ⊆ Y := fun a => h (Subset.antisymm (mem_powerset.mp hY) a)
    rw [ind_not ne,zero_mul,mul_zero]

lemma coins_force (h : A ⊆ D) (f : Finset α → ℝ)
    (hf : ∀ X ⊆ D \ A, ∀ Y ⊆ A, f (X ∪ Y) = f X) :
    coins p hp D (fun X => ind (A ⊆ X) * f X) =
      (∏ a ∈ A, p a) * coins p hp D f := by
  rw [coins_slice h,coins_slice h f,←Avg.mul]
  apply Avg.congr
  intro X hx
  have hX := coins_mem.mp hx
  have eq (Y : Finset α) : A ⊆ X ∪ Y ↔ A ⊆ Y := by
    refine ⟨fun sub j hj => (mem_union.mp (sub hj)).resolve_left ?_,fun sub =>
      sub.trans subset_union_right⟩
    exact fun v => (mem_sdiff.mp (hX v)).2 hj
  simp_rw [eq]
  rw [coins_force_full,hf X hX A Subset.rfl]
  congr 1
  symm
  exact (Avg.congr _ (fun Y hy => hf X hX Y (coins_mem.mp hy))).trans (Avg.const _ _)

lemma coins_prob (h : A ⊆ D) :
    coins p hp D (fun X => ind (A ⊆ X)) = ∏ a ∈ A, p a := by
  simpa only [mul_one, Avg.const] using
    (coins_force (hp:=hp) h (fun _ => 1) (by intros; rfl))

lemma coins_marg (h : A ⊆ D) (f : Finset α → ℝ)
    (hf : ∀ X, f (X ∩ A) = f X) :
    coins p hp D f = coins p hp A f := by
  rw [coins_slice h]
  refine (Avg.congr _ ?_).trans (Avg.const _ _)
  intro X hx
  apply Avg.congr
  intro Y hy
  have hX := coins_mem.mp hx
  have hY := coins_mem.mp hy
  have v : Disjoint X A := disjoint_left.mpr fun _ u => (mem_sdiff.mp (hX u)).2
  rw [← hf (X ∪ Y), union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp v,
    empty_union, inter_eq_left.mpr hY]

end
end SC21

namespace SC21
open Finset
open scoped Classical
noncomputable section

variable {n d N l : ℕ}
structure Stage (d N l : ℕ) : Prop where
  hd : 1 ≤ d
  hN : 1 ≤ N
  hNd : N ≤ 8*d
  hl : 1 ≤ l
  hld : l ≤ d

namespace Stage
variable (h : Stage d N l)
include h
lemma dg : 256 ≤ DD d := DD_ge h.hd
lemma dp : 0 < DD d := by linarith [h.dg]
lemma turn : 0 < 1 / DD d ∧ 1 / DD d ≤ 1 := by
  exact ⟨one_div_pos.mpr h.dp, (div_le_iff₀ h.dp).mpr (by linarith [h.dg])⟩
lemma tp : 0 < theta d := pow_pos h.turn.1 _
lemma tu : theta d ≤ 1 := pow_le_one₀ h.turn.1.le h.turn.2
lemma gp : 0 < gamma d := pow_pos h.turn.1 _
lemma gu : gamma d ≤ 1 := pow_le_one₀ h.turn.1.le h.turn.2
lemma bp : 0 < beta d N l := mul_pos h.tp (pow_pos (by norm_num) _)
lemma bu : beta d N l ≤ 1 :=
  by
    unfold beta
    exact (mul_le_of_le_one_left (by positivity) h.tu).trans (pow_le_one₀ (by norm_num) (by norm_num))
lemma ep : 0 < eta d N l := mul_pos (pow_pos h.tp _) h.bp
lemma eu : eta d N l ≤ 1 :=
  (mul_le_of_le_one_left h.bp.le (pow_le_one₀ h.tp.le h.tu)).trans h.bu
lemma zp : 0 < zeta d l := pow_pos h.turn.1 _
end Stage

abbrev Bit (n : ℕ) := ℕ × Bool × Fin n
abbrev Hist (n : ℕ) := Finset (Bit n)
def ticks (n k : ℕ) : Hist n := range k ×ˢ univ
def row (i : ℕ) (b : Bool) (S : Pt n) : Hist n :=
  S.image (fun v => (i,b,v))
def layer (i : ℕ) (b : Bool) (Z : Hist n) : Pt n :=
  univ.filter (fun v => (i,b,v) ∈ Z)
def line (a c : ℕ) (v : Fin n) : Hist n :=
  (Ico a c).image (fun i => (i,false,v))
def keep (m : ℕ) (Z : Hist n) : Pt n :=
  univ.filter (fun v => ∀ i < m, (i,false,v) ∈ Z)
def live (m : ℕ) (Z : Hist n) : Pt n :=
  univ.filter (fun v => ∀ i < m, ∀ b, (i,b,v) ∈ Z)
def finalR (l : ℕ) (Z : Hist n) := keep (2*l+1) Z
def bits (d N l : ℕ) (x : Bit n) : ℝ :=
  if x.2.1 then 1 - gamma d else if x.1 = 2*l then beta d N l else theta d
lemma Stage.bits_bound (h : Stage d N l) (v : Bit n) :
    bits d N l v ∈ Set.Icc (0:ℝ) 1 := by
  unfold bits
  split
  · exact ⟨sub_nonneg.mpr h.gu,sub_le_self _ h.gp.le⟩
  · split
    · exact ⟨h.bp.le,h.bu⟩
    · exact ⟨h.tp.le,h.tu⟩
def rolls (n : ℕ) (h : Stage d N l) :=
  coins (bits d N l) h.bits_bound (ticks n (2*l+1))


variable {i j m k : ℕ} {v : Fin n} {b : Bool} {Z W : Hist n} {T S : Pt n}
lemma in_ticks {x : Bit n} : x ∈ ticks n i ↔ x.1 < i := by
  simp [ticks]
lemma in_row {x : Bit n} : x ∈ row i b S ↔ x.1 = i ∧ x.2.1 = b ∧ x.2.2 ∈ S := by
  obtain ⟨t,q,u⟩ := x
  simp [row, and_comm, and_assoc, and_left_comm, eq_comm]
lemma in_layer : v ∈ layer i b Z ↔ (i,b,v) ∈ Z := by simp [layer]
lemma in_keep : v ∈ keep m Z ↔ ∀ i < m, (i,false,v) ∈ Z := by simp [keep]
lemma in_live : v ∈ live m Z ↔ ∀ i < m, ∀ b, (i,b,v) ∈ Z := by simp [live]
lemma in_line {x : Bit n} :
    x ∈ line i j v ↔ i ≤ x.1 ∧ x.1 < j ∧ x.2.1 = false ∧ x.2.2 = v := by
  obtain ⟨t,q,u⟩ := x
  simp [line, and_assoc, eq_comm]
lemma live_keep (m : ℕ) (Z : Hist n) : live m Z ⊆ keep m Z :=
  fun _ hv => in_keep.mpr fun i hi => in_live.mp hv i hi false
lemma live_layer (hi : i < m) (b : Bool) (Z : Hist n) : live m Z ⊆ layer i b Z :=
  fun _ hv => in_layer.mpr (in_live.mp hv i hi b)
lemma keep_layer (hi : i < m) (Z : Hist n) : keep m Z ⊆ layer i false Z :=
  fun _ hv => in_layer.mpr (in_keep.mp hv i hi)
lemma live_anti (h : i ≤ j) (Z : Hist n) : live j Z ⊆ live i Z :=
  fun _ hv => in_live.mpr fun k hk => in_live.mp hv k (hk.trans_le h)
lemma keep_anti (h : i ≤ j) (Z : Hist n) : keep j Z ⊆ keep i Z :=
  fun _ hv => in_keep.mpr fun k hk => in_keep.mp hv k (hk.trans_le h)

lemma row_sub : row i b S ⊆ Z ↔ S ⊆ layer i b Z := by
  rw [row,image_subset_iff]
  exact ⟨fun h _ hv => in_layer.mpr (h _ hv), fun h _ hv => in_layer.mp (h hv)⟩
lemma row_ticks (hi : i < m) (b : Bool) (S : Pt n) : row i b S ⊆ ticks n m := by
  intro x hx
  rw [in_ticks, (in_row.mp hx).1]; exact hi
lemma line_ticks (hj : j ≤ m) (i : ℕ) (v : Fin n) : line i j v ⊆ ticks n m :=
  fun _ hx => in_ticks.mpr ((in_line.mp hx).2.1.trans_le hj)
lemma keep_line (hv : v ∈ keep j Z) : line i j v ⊆ Z := by
  intro x hx
  obtain ⟨a,b,u⟩ := x
  obtain ⟨_,ha,hb,hu⟩ := in_line.mp hx
  change b = false at hb
  change u = v at hu
  subst b u
  exact in_keep.mp hv a ha
lemma live_line (hv : v ∈ live j Z) : line i j v ⊆ Z := keep_line (live_keep j Z hv)


def Past (k : ℕ) (Z W : Hist n) := ∀ x : Bit n, x.1 < k → (x ∈ Z ↔ x ∈ W)
def Known {α : Type} (k : ℕ) (f : Hist n → α) :=
  ∀ ⦃Z W⦄, Past k Z W → f Z = f W
lemma Past.cut (h : Past k Z W) (hi : i ≤ k) : Past i Z W :=
  fun _ hj => h _ (hj.trans_le hi)
lemma Past.keq (h : Past k Z W) (hi : i ≤ k) : keep i Z = keep i W := by
  ext v; rw [in_keep,in_keep]
  exact forall_congr' fun t => forall_congr' fun ht => h _ (ht.trans_le hi)
lemma Past.leq (h : Past k Z W) (hi : i ≤ k) : live i Z = live i W := by
  ext v; rw [in_live,in_live]
  exact forall_congr' fun t => forall_congr' fun ht => forall_congr' fun b => h _ (ht.trans_le hi)
lemma Past.req (h : Past k Z W) (hi : i < k) (b : Bool) : layer i b Z = layer i b W := by
  ext v; rw [in_layer,in_layer]; exact h _ hi
lemma past_add (Z : Hist n) (h : ∀ x ∈ W, k ≤ x.1) : Past k (Z ∪ W) Z := by
  intro x hx; rw [mem_union]
  exact or_iff_left (fun a => hx.not_ge (h x a))

end
end SC21

namespace SC21
open Finset
open scoped Classical
noncomputable section
variable {n d N l : ℕ} {h : Stage d N l}
variable {i j m k : ℕ} {v : Fin n} {b : Bool} {Z W : Hist n} {T S : Pt n}

lemma keep_next (i : ℕ) (Z : Hist n) :
    keep (i+1) Z = keep i Z ∩ layer i false Z := by
  ext v; rw [mem_inter,in_keep,in_keep,in_layer]
  exact ⟨fun a => ⟨fun j h => a j (by omega), a _ (by omega)⟩,
    fun a j hj => if he : j = i then he ▸ a.2 else a.1 j (by omega)⟩

lemma start_keep (Z : Hist n) : keep 0 Z = univ := by
  ext v; simp [in_keep]
lemma start_live (Z : Hist n) : live 0 Z = univ := by
  ext v; simp [in_live]

lemma bits_row (T : Pt n) :
    (∏ x ∈ row i false T, bits d N l x) =
    (if i = 2*l then beta d N l else theta d)^T.card := by
  have inj : Function.Injective (fun v : Fin n => (i,false,v)) := by
    intro u v h; simpa using h
  rw [row, prod_image inj.injOn]
  by_cases a : i = 2*l <;> simp [bits,a]

lemma bits_line (hj : j ≤ 2*l) (v : Fin n) :
    (∏ x ∈ line i j v, bits d N l x) = theta d ^ (j-i) := by
  have inj : Function.Injective (fun a : ℕ => (a,false,v)) := by
    intro u v h; simpa using h
  rw [line,prod_image inj.injOn]
  have e (x : ℕ) (hx : x ∈ Ico i j) : bits d N l (x,false,v) = theta d := by
    have ne := ((mem_Ico.mp hx).2.trans_le hj).ne
    simp [bits,ne]
  rw [prod_congr rfl e, prod_const, Nat.card_Ico]


lemma roll_layer (h : Stage d N l) (hi : i ≤ 2*l) (T : Pt n)
    (f : Hist n → ℝ) (hf : Known i f) :
    rolls n h (fun Z => ind (T ⊆ layer i false Z) * f Z) =
    (if i = 2*l then beta d N l else theta d)^T.card * rolls n h f := by
  simp_rw [← row_sub]
  rw [rolls,coins_force (row_ticks (show i < 2*l+1 by omega) false T),bits_row]
  intro X _ Y hy
  apply hf
  exact past_add _ (fun x hx => (in_row.mp (hy hx)).1.ge)

lemma roll_keep (h : Stage d N l) (hi : i ≤ 2*l) (T : Pt n)
    (f : Hist n → ℝ) (hf : Known i f) :
    rolls n h (fun Z => ind (T ⊆ keep (i+1) Z) * f Z) =
    (if i = 2*l then beta d N l else theta d)^T.card *
      rolls n h (fun Z => ind (T ⊆ keep i Z) * f Z) := by
  rw [← roll_layer h hi T]
  · apply Avg.congr
    intro Z _
    rw [keep_next, subset_inter_iff,ind_mul,mul_comm (ind (T ⊆ keep i Z)),mul_assoc]
  intro X Y a
  dsimp only
  rw [a.keq le_rfl,hf a]


lemma roll_upto (h : Stage d N l) (hi : i ≤ 2*l) (T : Pt n) :
    rolls n h (fun Z => ind (T ⊆ keep i Z)) = (theta d ^ i)^T.card := by
  induction i with
  | zero => simp [start_keep,ind,Avg.const]
  | succ j ih =>
    have a := roll_keep h (show j ≤ 2*l by omega) T (fun _ => 1) (fun _ _ _ => rfl)
    simp only [mul_one,ite_eq_right (by omega : j ≠ 2*l),ih (by omega)] at a
    rw [a, pow_succ',mul_pow]

lemma roll_B (h : Stage d N l) (T : Pt n) :
    rolls n h (fun Z => ind (T ⊆ finalR l Z)) = eta d N l ^ T.card := by
  have a := roll_keep h (le_refl (2*l)) T (fun _ => 1) (fun _ _ _ => rfl)
  simp only [mul_one,ite_true, roll_upto h (le_refl (2*l))] at a
  rw [eta,mul_comm,mul_pow]
  exact a


lemma roll_layer_prob (h : Stage d N l) (hi : i < 2*l) (T : Pt n) :
    rolls n h (fun Z => ind (T ⊆ layer i false Z)) = theta d ^ T.card := by
  simpa only [mul_one, ite_eq_right hi.ne, Avg.const] using
    roll_layer h hi.le T (fun _ => 1) (fun _ _ _ => rfl)

lemma roll_fresh (h : Stage d N l) (hi : i < 2*l) (F : Hist n → Pt n → ℝ)
    (hf : Known i F) :
    rolls n h (fun Z => F Z (layer i false Z)) =
    rolls n h (fun Z => rolls n h (fun W => F Z (layer i false W))) := by
  let R := row i false (univ : Pt n)
  have rs : R ⊆ ticks n (2*l+1) := row_ticks (by omega) false _
  have e (X W : Hist n) (hw : W ⊆ R) : F (X ∪ W) = F X :=
    hf (past_add _ (fun x hx => (in_row.mp (hw hx)).1.ge))
  have a (X : Hist n) : layer i false (X ∩ R) = layer i false X := by
    ext x; simp [in_layer,R,in_row]
  have b (X : Hist n) (hx : X ⊆ ticks n (2*l+1) \ R) (W : Hist n) :
      layer i false (X ∪ W) = layer i false W := by
    ext x; rw [in_layer,in_layer,mem_union]
    exact or_iff_right fun q => (mem_sdiff.mp (hx q)).2 (by simp [R,in_row])
  unfold rolls
  rw [coins_slice rs, coins_slice rs (fun Z => (coins _ _ _ (fun W => F Z (layer i false W))))]
  apply Avg.congr
  intro X hx
  trans coins (bits d N l) h.bits_bound R (fun W => F X (layer i false W))
  · apply Avg.congr; intro W hw
    rw [e X W (coins_mem.mp hw),b X (coins_mem.mp hx) W]
  · rw [← coins_marg rs (fun W => F X (layer i false W)) (fun W => by rw [a])]
    symm
    refine (Avg.congr _ ?_).trans (Avg.const _ _)
    intro W hw
    rw [e X W (coins_mem.mp hw)]

end
end SC21

namespace SC21
open Finset
open scoped Classical
noncomputable section
variable {d N l : ℕ}

def flagged {n : ℕ} (h : Stage d N l) (K H : Fam n) (p : ℝ) (X T : Pt n) : Prop :=
  T.card < l ∧ zeta d l * rolls n h (fun Z => ind (finalR l Z = X)) <
    rolls n h (fun Z => ind (finalR l Z = X ∧ heavy K (restrictH H (live (2*T.card) Z)) p d N T))

def BillProp : Prop := ∀ {n d N l : ℕ} {K H : Fam n} {p t W : ℝ},
  Law K p t → ∀ h : Stage d N l, rankLE H d → H ⊆ K → ∅ ∉ H → 0 < W → W ≤ 1 →
  prob K t (hit H) ≤ rare N * W → ∀ F : Pt n → Fam n,
  (∀ X, F X ⊆ restrictH H X ∧ ∀ E ∈ F X, ∀ T ⊆ E, ¬ flagged h K H p X T) →
    rolls n h (fun Z => prob K t (hit (F (finalR l Z)))) ≤ (7/8:ℝ) * rare N ^ 2 * W

end
end SC21

namespace SC21
open Finset
open scoped Classical
noncomputable section

def reachable {n : ℕ} (C : Pt n → Pt n) (T : Pt n) : Prop :=
  ∀ v ∈ T, ∃ U ⊂ T, v ∈ C U

def shield {n : ℕ} (C : Hist n → Pt n → Pt n) (Z : Hist n) (T : Pt n) :=
  ((T.powerset.filter (fun U => U ⊂ T)).biUnion (C Z)) \ T

def mask {n : ℕ} (C : Hist n → Pt n → Pt n) (Z : Hist n) (T : Pt n) :=
  live (2*T.card) Z \ shield C Z T

variable {n d l : ℕ} {H : Fam n} {Y T E W : Pt n}
variable {C D : Hist n → Pt n → Pt n} {Z Z' : Hist n}

lemma shield_mem {v : Fin n} :
    v ∈ shield C Z T ↔ (∃ U ⊂ T, v ∈ C Z U) ∧ v ∉ T := by
  rw [shield,mem_sdiff,mem_biUnion]
  refine and_congr_left' (exists_congr fun U => ?_)
  rw [mem_filter,mem_powerset,and_iff_right_of_imp (fun h : U ⊂ T => h.1)]

lemma reach_congr (h : ∀ U ⊂ T, C Z U = D Z' U) :
    reachable (C Z) T ↔ reachable (D Z') T := by
  unfold reachable
  exact forall_congr' fun v => forall_congr' fun _ => exists_congr fun U =>
    and_congr_right fun hu => by rw [h U hu]

lemma shield_congr (h : ∀ U ⊂ T, C Z U = D Z' U) :
    shield C Z T = shield D Z' T := by
  ext v
  rw [shield_mem,shield_mem]
  exact and_congr_left' (exists_congr fun U => and_congr_right fun hu => by rw [h U hu])

lemma shield_known (hc : ∀ U, Known (2*U.card+1) (fun Z => C Z U)) (T : Pt n) :
    Known (2*T.card) (fun Z => shield C Z T) := by
  intro Z W h
  apply shield_congr
  intro U hu
  exact hc U (h.cut (by have e := card_lt_card hu; omega))

lemma mask_known (hc : ∀ U, Known (2*U.card+1) (fun Z => C Z U)) (T : Pt n) :
    Known (2*T.card) (fun Z => mask C Z T) := by
  intro Z W h
  change mask C Z T = mask C W T
  have hs : shield C Z T = shield C W T := shield_known hc T h
  unfold mask
  rw [h.leq le_rfl,hs]

namespace Grow

def select (H : Fam n) (Y T R M : Pt n) (d : ℕ) : Pt n :=
  if h : ∃ A, thick (restrictH H M) T Y R A d then h.choose ∩ M else ∅

def op (d : ℕ) (H : Fam n) (Y : Pt n) (C : Hist n → Pt n → Pt n)
    (Z : Hist n) (T : Pt n) : Pt n :=
  if reachable (C Z) T then
    select H Y T (layer (2*T.card) false Z) (mask C Z T) d
  else ∅

lemma op_congr (h : ∀ U ⊂ T, C Z U = D Z' U)
    (hp : Past (2*T.card+1) Z Z') :
    op d H Y C Z T = op d H Y D Z' T := by
  unfold op mask
  rw [shield_congr h,reach_congr h,hp.leq (by omega),hp.req (by omega) false]

lemma construct (d : ℕ) (H : Fam n) (Y : Pt n) (k : ℕ) :
    ∃ C : Hist n → Pt n → Pt n, ∀ T : Pt n, T.card < k →
      (∀ Z, C Z T = op d H Y C Z T) ∧ Known (2*T.card+1) (fun Z => C Z T) := by
  induction k with
  | zero => exact ⟨fun _ _ => ∅,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ k ih =>
    obtain ⟨C,hC⟩ := ih
    refine ⟨op d H Y C,?_⟩
    intro T ht
    constructor
    · intro Z
      apply op_congr
      · intro U hu
        have e := card_lt_card hu
        exact (hC U (by omega)).1 Z
      exact fun _ _ => Iff.rfl
    · intro Z Z' hz
      apply op_congr _ hz
      intro U hu
      have e := card_lt_card hu
      exact (hC U (by omega)).2 (hz.cut (by omega))

lemma select_prop {M R : Pt n} (H : Fam n) (T Y : Pt n) (d : ℕ) :
    (select H Y T R M d).card ≤ 16*d^2 ∧ select H Y T R M d ⊆ R ∩ M ∧
      (∀ W ∈ restrictH H M, W ⊆ Y → W ⊆ R →
        (∀ v ∈ W, v ∈ select H Y T R M d → v ∈ T) →
        miss (restrictH H M) T Y R d) := by
  unfold select
  split
  · rename_i h
    have hh := h.choose_spec
    refine ⟨(card_le_card inter_subset_left).trans hh.2.1,
      inter_subset_inter hh.1 (Subset.refl M),?_⟩
    intro W hw hy hr hc
    obtain ⟨v,hv,ht,ha⟩ := hh.2.2 W hw hy hr
    exact False.elim (ht (hc v hv (mem_inter.mpr ⟨ha,(mem_filter.mp hw).2 hv⟩)))
  · rename_i h
    exact ⟨by simp,empty_subset _,fun _ _ _ _ _ => h⟩

end Grow
namespace Grow

lemma lift_reach {F : Pt n → Pt n} {A : Pt n}
    (hr : reachable F T) (h : T ⊆ A)
    (hx : ∀ v ∈ A, v ∉ T → ∃ U ⊆ T, v ∈ F U) :
    reachable F A := by
  intro v hv
  by_cases ht : v ∈ T
  · obtain ⟨U,hu,he⟩ := hr v ht
    exact ⟨U,⟨hu.1.trans h,fun hh => hu.2 (h.trans hh)⟩,he⟩
  obtain ⟨U,hu,he⟩ := hx v hv ht
  exact ⟨U,⟨hu.trans h,fun hh => ht (hu (hh hv))⟩,he⟩

lemma max_reach (F : Pt n → Pt n) (L : Pt n) :
    ∃ T ⊆ L, reachable F T ∧ ∀ U ⊆ T, ∀ v ∈ L, v ∈ F U → v ∈ T := by
  let G := L.powerset.filter (reachable F)
  have h0 : G.Nonempty := ⟨∅,mem_filter.mpr
    ⟨mem_powerset.mpr (empty_subset _), by simp [reachable]⟩⟩
  obtain ⟨T,ht,hm⟩ := exists_max_image G Finset.card h0
  obtain ⟨hs,hr⟩ := mem_filter.mp ht
  have htl := mem_powerset.mp hs
  refine ⟨T,htl,hr,?_⟩
  intro U hu v hv hc
  by_contra hn
  have hi : reachable F (insert v T) := by
    apply lift_reach hr (subset_insert _ _)
    intro u hU hne
    rw [(mem_insert.mp hU).resolve_right hne]
    exact ⟨U,hu,hc⟩
  have hl : insert v T ⊆ L := insert_subset hv htl
  have hh := hm (insert v T) (mem_filter.mpr ⟨mem_powerset.mpr hl,hi⟩)
  rw [card_insert_of_notMem hn] at hh
  omega

lemma reach_burden {B : Pt n} (hr : reachable (C Z) T) (ht : T ⊆ B)
    (h0 : ¬ ∃ A ⊆ B, l ≤ A.card ∧ reachable (C Z) A) :
    (shield C Z T ∩ B).card ≤ l := by
  let A := T ∪ (shield C Z T ∩ B)
  have ha : reachable (C Z) A := by
    apply lift_reach hr subset_union_left
    intro v hv hn
    obtain ⟨U,hu,hv⟩ := (shield_mem.mp (mem_inter.mp ((mem_union.mp hv).resolve_left hn)).1).1
    exact ⟨U,hu.1,hv⟩
  have hl : A.card < l := lt_of_not_ge (fun hh =>
    h0 ⟨A,union_subset ht inter_subset_right,hh,ha⟩)
  exact le_trans (card_le_card subset_union_right) hl.le

lemma stopping
    (hop : ∀ Z T, C Z T = op d H Y C Z T)
    (hr : reachable (C Z) T) (hW : W ∈ H) (hy : W ⊆ Y)
    (hl : W ⊆ live (2*T.card+1) Z)
    (hm : ∀ U ⊆ T, ∀ v ∈ W, v ∈ C Z U → v ∈ T) :
    hit (restrictH H (mask C Z T)) Y ∧
      miss (restrictH H (mask C Z T)) T Y (layer (2*T.card) false Z) d := by
  have hsub : W ⊆ mask C Z T := by
    intro v hv
    refine mem_sdiff.mpr ⟨live_anti (Nat.le_succ _) Z (hl hv),?_⟩
    intro h
    obtain ⟨⟨U,hu,hc⟩,hn⟩ := shield_mem.mp h
    exact hn (hm U hu.1 v hv hc)
  have hw' : W ∈ restrictH H (mask C Z T) := mem_filter.mpr ⟨hW,hsub⟩
  refine ⟨⟨W,hw',hy⟩,?_⟩
  have hR := hl.trans (live_layer (Nat.lt_succ_self _) false Z)
  apply (select_prop H T Y d).2.2 W hw' hy hR
  have h1 := hm T (Subset.refl T)
  rw [hop Z T,op,ite_eq_left hr] at h1
  exact h1

end Grow
namespace Grow

lemma pivot_found (hop : ∀ Z T, C Z T = op d H Y C Z T)
    (hE : E ∈ H) (hy : E ⊆ Y) (he : E ⊆ finalR l Z) (hl : E ⊆ live (2*l) Z)
    (h0 : ¬ ∃ A ⊆ finalR l Z, l ≤ A.card ∧ reachable (C Z) A) :
    ∃ T ⊆ E, T.card < l ∧ (shield C Z T ∩ finalR l Z).card ≤ l ∧
      piv (restrictH H (mask C Z T)) T Y ∧
      miss (restrictH H (mask C Z T)) T Y (layer (2*T.card) false Z) d := by
  let G := E.powerset.filter fun T =>
    reachable (C Z) T ∧ hit (restrictH H (mask C Z T)) Y ∧
      miss (restrictH H (mask C Z T)) T Y (layer (2*T.card) false Z) d
  have hb : ∀ T ⊆ E, reachable (C Z) T → T.card < l :=
    fun T ht hr => lt_of_not_ge (fun h => h0 ⟨T,ht.trans he,h,hr⟩)
  have hn : G.Nonempty := by
    obtain ⟨T,ht,hr,hm⟩ := max_reach (C Z) E
    have hcard := hb T ht hr
    have hw : E ⊆ live (2*T.card+1) Z := hl.trans (live_anti (by omega) Z)
    exact ⟨T,mem_filter.mpr ⟨mem_powerset.mpr ht,hr,stopping hop hr hE hy hw hm⟩⟩
  obtain ⟨T,ht,hmin⟩ := exists_min_image G Finset.card hn
  obtain ⟨ht,hr,hh,hmiss⟩ := mem_filter.mp ht
  have hs := mem_powerset.mp ht
  refine ⟨T,hs,hb T hs hr,reach_burden hr (hs.trans he) h0,⟨hh,?_⟩,hmiss⟩
  intro W hw hwy
  obtain ⟨hw,hwM⟩ := mem_filter.mp hw
  by_contra hne
  obtain ⟨V,hv,hrv,hm⟩ := max_reach (C Z) (W ∩ T)
  have hvt : V ⊂ T := ⟨hv.trans inter_subset_right,
    fun h => hne ((h.trans hv).trans inter_subset_left)⟩
  have hlt := card_lt_card hvt
  have hsmall : ∀ U ⊆ V, ∀ v ∈ W, v ∈ C Z U → v ∈ V := by
    intro U hu v hW hc
    have hut : U ⊂ T := ⟨hu.trans hvt.1,fun h => hvt.2 (h.trans hu)⟩
    have ht' : v ∈ T := by
      by_contra h
      exact (mem_sdiff.mp (hwM hW)).2 (shield_mem.mpr ⟨⟨U,hut,hc⟩,h⟩)
    exact hm U hu v (mem_inter.mpr ⟨hW,ht'⟩) hc
  have hw' : W ⊆ live (2*V.card+1) Z :=
    (hwM.trans sdiff_subset).trans (live_anti (by omega) Z)
  have hv' : V ∈ G := mem_filter.mpr ⟨mem_powerset.mpr (hvt.1.trans hs),hrv,
    stopping hop hrv hw hwy hw' hsmall⟩
  exact hlt.not_ge (hmin V hv')

lemma output (hop : ∀ Z T, C Z T = op d H Y C Z T) (Z : Hist n) (T : Pt n) :
    (C Z T).card ≤ 16*d^2 ∧ (C Z T ≠ ∅ → reachable (C Z) T) ∧
      C Z T ⊆ keep (2*T.card+1) Z := by
  rw [hop Z T,op]
  by_cases h : reachable (C Z) T
  · rw [ite_eq_left h]
    have hs := select_prop (M:=mask C Z T) (R:=layer (2*T.card) false Z) H T Y d
    refine ⟨hs.1,fun _ => h,?_⟩
    intro v hv
    obtain ⟨hr,hm⟩ := mem_inter.mp (hs.2.1 hv)
    apply in_keep.mpr
    intro i hi
    by_cases he : i = 2*T.card
    · rw [he]; exact in_layer.mp hr
    exact in_live.mp (mem_sdiff.mp hm).1 i (by omega) false
  rw [ite_eq_right h]
  exact ⟨by simp,fun h => False.elim (h rfl),empty_subset _⟩

end Grow

theorem grow {n d l : ℕ} (H : Fam n) (Y : Pt n) :
    ∃ (C : Hist n → Pt n → Pt n),
      (∀ Z U, (C Z U).card ≤ 16*d^2) ∧
      (∀ U, Known (2*U.card+1) (fun Z => C Z U)) ∧
      (∀ Z U, C Z U ≠ ∅ → reachable (C Z) U) ∧
      (∀ Z U, C Z U ⊆ keep (2*U.card+1) Z) ∧
      ∀ (Z : Hist n) (E : Pt n), E ∈ H → E ⊆ Y → E ⊆ finalR l Z →
        E ⊆ live (2*l) Z →
        (¬ ∃ A ⊆ finalR l Z, l ≤ A.card ∧ reachable (C Z) A) →
        ∃ T ⊆ E, T.card < l ∧ (shield C Z T ∩ finalR l Z).card ≤ l ∧
          piv (restrictH H (mask C Z T)) T Y ∧
          miss (restrictH H (mask C Z T)) T Y (layer (2*T.card) false Z) d := by
  obtain ⟨C,hc⟩ := Grow.construct d H Y (n+1)
  have hn (T : Pt n) : T.card < n+1 := Nat.lt_succ_of_le (by simpa using card_le_univ T)
  have ho : ∀ Z T, C Z T = Grow.op d H Y C Z T := fun Z T => (hc T (hn T)).1 Z
  exact ⟨C,fun Z T => (Grow.output ho Z T).1,fun T => (hc T (hn T)).2,
    fun Z T => (Grow.output ho Z T).2.1,fun Z T => (Grow.output ho Z T).2.2,
    fun _ _ => Grow.pivot_found ho⟩


end
end SC21

namespace SC21
open Finset
open scoped Classical
noncomputable section
variable {n d N l : ℕ} {h : Stage d N l}
variable {i j m k : ℕ} {v : Fin n} {b : Bool} {Z W : Hist n} {T S : Pt n}

def lightEvent (K H : Fam n) (p : ℝ) (d N : ℕ) (T Y M R : Pt n) : Prop :=
  ¬ heavy K (restrictH H M) p d N T ∧ piv (restrictH H M) T Y ∧ miss (restrictH H M) T Y R d
def tooHeavy (K H : Fam n) (p : ℝ) (d N l : ℕ)
    (C : Hist n → Pt n → Pt n) (Z : Hist n) (T : Pt n) : Prop :=
  (shield C Z T ∩ finalR l Z).card ≤ l ∧ heavy K (restrictH H (mask C Z T)) p d N T
def safePick (K H : Fam n) (p : ℝ) (d N l : ℕ)
    (C : Hist n → Pt n → Pt n) (F : Pt n → Fam n) (Y : Pt n) (Z : Hist n) : Prop :=
  ∃ E ∈ F (finalR l Z), E ⊆ Y ∧ E ⊆ live (2*l) Z ∧
    ∀ T ⊆ E, T.card < l → ¬ tooHeavy K H p d N l C Z T

end
end SC21

namespace SC21
open Finset
open scoped Classical
noncomputable section
variable {n d N l : ℕ} {h : Stage d N l}
variable {i j m k : ℕ} {v : Fin n} {b : Bool} {Z W : Hist n} {T S : Pt n}

def seenB (q : Bool) (l : ℕ) (Z : Hist n) : Pt n :=
  if q then finalR l Z else ∅
def pay (q : Bool) (d l m : ℕ) (f : Pt n → Pt n → ℝ) (J : Pt n) (Z : Hist n) :=
  gamma d ^ (J ∩ seenB q l Z).card * f (live m Z \ J) (seenB q l Z)
def PayStep : Prop :=
  ∀ {n d N l i m : ℕ}, i < m → m ≤ 2*l →
  ∀ (q : Bool) (f : Pt n → Pt n → ℝ), (∀ M B, 0 ≤ f M B) →
  ∀ (J : Pt n) (v : Fin n), v ∉ J →
  ∀ (a : Hist n → ℝ), (∀ Z, 0 ≤ a Z) → Known i a →
  ∀ h : Stage d N l,
  (1 - theta d ^ (m-i)) * rolls n h (fun Z => a Z * pay q d l m f (insert v J) Z) ≤
    rolls n h (fun Z => a Z * pay q d l m f J Z)

end
end SC21
