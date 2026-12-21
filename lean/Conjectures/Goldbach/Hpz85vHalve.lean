import Mathlib
/- Half-integrality by a tight incidence count. Motivated by the task brief
   following Le Cao's WEIGHTED-DIRECTION-COVER. -/
open Finset Filter Topology
namespace Half85
noncomputable section
open Classical
variable {n : ℕ}
abbrev Edge (n : ℕ) := Finset (Fin n)
abbrev Vec (n : ℕ) := Edge n → ℝ
def row (E : Finset (Edge n)) (i : Fin n) := E.filter fun e => i ∈ e
def ok (E : Finset (Edge n)) : Set (Vec n) :=
  Set.Icc 0 1 ∩ {y | ∀ i, 1 ≤ ∑ e ∈ row E i, y e}

def cost (E : Finset (Edge n)) (c y : Vec n) := ∑ e ∈ E, c e * y e
def q (y : Vec n) := ∑ e, (y e)^2

lemma extpt (E : Finset (Edge n)) (c x : Vec n) (hx : x ∈ ok E) :
    ∃ y ∈ ok E, cost E c y ≤ cost E c x ∧
      ∀ a ∈ ok E, ∀ b ∈ ok E, (∀ e, a e + b e = 2*y e) → a = b := by
  have hk : IsCompact (ok E) := by
    apply isCompact_Icc.inter_right
    rw [Set.ofPred_forall]
    exact isClosed_iInter (fun i => isClosed_le continuous_const
      (continuous_finsetSum _ fun e _ => continuous_apply e))
  have hc : Continuous (cost E c) :=
    continuous_finsetSum _ fun e _ => continuous_const.mul (continuous_apply e)
  have hq : Continuous (q (n:=n)) := continuous_finsetSum _ fun e _ => (continuous_apply e).pow 2
  obtain ⟨z,hz,hmin⟩ := hk.exists_isMinOn ⟨x,hx⟩ hc.continuousOn
  have hkm := hk.inter_right (isClosed_le hc (continuous_const (y:=cost E c z)))
  obtain ⟨y,⟨hy,hyz⟩,hm⟩ := hkm.exists_isMaxOn ⟨z,hz,show cost E c z ≤ cost E c z from le_rfl⟩ hq.continuousOn
  change cost E c y ≤ cost E c z at hyz
  refine ⟨y,hy,hyz.trans (hmin hx),?_⟩
  intro a ha b hb hav
  have h1 : cost E c a + cost E c b = 2*cost E c y := by
    unfold cost
    rw [← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun e _ => by rw [← mul_add,hav]; ring
  have h2 : cost E c z ≤ cost E c a := hmin ha
  have h3 : cost E c z ≤ cost E c b := hmin hb
  have h4 : q a ≤ q y := hm (show a ∈ _ from ⟨ha,show cost E c a ≤ cost E c z by linarith⟩)
  have h5 : q b ≤ q y := hm (show b ∈ _ from ⟨hb,show cost E c b ≤ cost E c z by linarith⟩)
  by_contra hne
  obtain ⟨e,he⟩ := Function.ne_iff.mp hne
  have hlt : 2 * q y < q a + q b := by
    unfold q
    rw [mul_sum,← sum_add_distrib]
    apply sum_lt_sum
    · intro i _
      nlinarith [congrArg (fun r : ℝ => r^2) (hav i), sq_nonneg (a i-b i)]
    · exact ⟨e,mem_univ _,by
        nlinarith [congrArg (fun r : ℝ => r^2) (hav e), sq_pos_of_ne_zero (sub_ne_zero.mpr he)]⟩
  linarith

variable {E : Finset (Edge n)} {y : Vec n}
def frac (E : Finset (Edge n)) (y : Vec n) :=
  E.filter fun e => 0 < y e ∧ y e < 1
def tight (E : Finset (Edge n)) (y : Vec n) :=
  univ.filter fun i => (∑ e ∈ row E i, y e) = 1 ∧ (row (frac E y) i).Nonempty

lemma localOK (hy : y ∈ ok E) (w : Vec n)
    (hs : ∀ e, e ∉ frac E y → w e = 0)
    (ht : ∀ i ∈ tight E y, ∑ e ∈ row E i, w e = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, (fun e => y e + t*w e) ∈ ok E := by
  have hc (e : Edge n) : Continuous (fun t : ℝ => y e + t*w e) := by fun_prop
  have h1 : ∀ᶠ t : ℝ in 𝓝 0, ∀ e, y e + t*w e ∈ Set.Icc (0:ℝ) 1 := by
    apply eventually_all.mpr
    intro e
    by_cases he : e ∈ frac E y
    · obtain ⟨_,h0,h1⟩ := mem_filter.mp he
      exact (((hc e).continuousAt (x:=0)).eventually (Ioo_mem_nhds (by simpa using h0) (by simpa using h1))).mono
        fun _ h => Set.Ioo_subset_Icc_self h
    · exact Eventually.of_forall fun t => by
        simpa [hs e he] using (show y e ∈ Set.Icc (0:ℝ) 1 from ⟨hy.1.1 e,hy.1.2 e⟩)
  have h2 : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 1 ≤ ∑ e ∈ row E i, (y e + t*w e) := by
    apply eventually_all.mpr
    intro i
    rcases (hy.2 i).eq_or_lt with hi|hi
    · have hw : ∑ e ∈ row E i, w e = 0 := by
        by_cases h : (row (frac E y) i).Nonempty
        · exact ht i (mem_filter.mpr ⟨mem_univ _,hi.symm,h⟩)
        · exact sum_eq_zero fun e he => hs e fun h' => h ⟨e,mem_filter.mpr ⟨h',(mem_filter.mp he).2⟩⟩
      exact Eventually.of_forall fun t => by rw [sum_add_distrib,← mul_sum,hw];simp [← hi]
    · have h := continuous_finsetSum (row E i) (fun e _ => hc e)
      exact ((h.continuousAt (x:=0)).eventually (Ioi_mem_nhds (by simpa using hi))).mono fun _ h => h.le
  filter_upwards [h1,h2] with t h k
  exact ⟨⟨fun e => (h e).1,fun e => (h e).2⟩,k⟩

def Extreme (E : Finset (Edge n)) (y : Vec n) :=
  ∀ a ∈ ok E, ∀ b ∈ ok E, (∀ e, a e + b e = 2*y e) → a = b

lemma vanish (hy : y ∈ ok E) (h : Extreme E y) (w : Vec n)
    (hs : ∀ e, e ∉ frac E y → w e = 0)
    (ht : ∀ i ∈ tight E y, ∑ e ∈ row E i, w e = 0) : w = 0 := by
  have ev := localOK hy w hs ht
  have ev' := (continuous_neg.tendsto (0:ℝ)).eventually (by rw [neg_zero]; exact ev :
    ∀ᶠ t : ℝ in 𝓝 (-0), (fun e => y e + t*w e) ∈ ok E)
  obtain ⟨t,⟨ha,hb⟩,ht⟩ := ((ev.and ev').filter_mono (nhdsWithin_le_nhds (s:=Set.Ioi 0)) |>.and
    (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin)).exists
  have hh := h _ ha _ hb (fun e => by ring)
  funext e
  have he := congrFun hh e
  change w e = 0
  exact (mul_eq_zero.mp (show t*w e = 0 by linarith)).resolve_left ht.ne'

lemma crank (hy : y ∈ ok E) (h : Extreme E y) : (frac E y).card ≤ (tight E y).card := by
  let F := frac E y
  let T := tight E y
  let W : (F → ℝ) → Vec n := fun b e => if ha : e ∈ F then b ⟨e,ha⟩ else 0
  let L : (F → ℝ) →ₗ[ℝ] (T → ℝ) :=
    { toFun := fun b i => ∑ e ∈ row E i.val, W b e
      map_add' := by
        intro a b
        funext i
        simp only [Pi.add_apply,← sum_add_distrib]
        exact sum_congr rfl fun e _ => by dsimp [W];split <;> simp
      map_smul' := by
        intro a b
        funext i
        simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
        exact sum_congr rfl fun e _ => by dsimp [W];split <;> simp }
  by_contra! hlt
  have hd : Module.finrank ℝ (T → ℝ) < Module.finrank ℝ (F → ℝ) := by
    simpa [Module.finrank_pi,T,F] using hlt
  obtain ⟨b,hb,hb'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f:=L) hd)
  have hw := vanish hy h (W b) (fun e he => dite_eq_right he)
    (fun i hi => congrFun (LinearMap.mem_ker.mp hb) ⟨i,hi⟩)
  apply hb'
  funext e
  simpa [W,e.property] using congrFun hw e.val

lemma rsub (E : Finset (Edge n)) (y : Vec n) (i : Fin n) : row (frac E y) i ⊆ row E i := by
  intro e he
  obtain ⟨h1,h2⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨(mem_filter.mp h1).1,h2⟩

lemma rsum (hy : y ∈ ok E) (i : Fin n) (hi : i ∈ tight E y) :
    ∑ e ∈ row (frac E y) i, y e = 1 := by
  obtain ⟨_,hi,⟨a,ha⟩⟩ := mem_filter.mp hi
  have ha' := rsub E y i ha
  have hav := (mem_filter.mp (mem_filter.mp ha).1).2
  refine (sum_subset (rsub E y i) ?_).trans hi
  intro e he hn
  have ne : e ≠ a := by rintro rfl;contradiction
  have hle : y e + y a ≤ ∑ e ∈ row E i, y e := by
    rw [← sum_pair ne]
    exact sum_le_sum_of_subset_of_nonneg (insert_subset he (singleton_subset_iff.mpr ha'))
      (fun j _ _ => hy.1.1 j)
  have h0 : 0 ≤ y e := hy.1.1 e
  by_contra h
  exact hn (mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp he).1, h0.lt_of_ne (Ne.symm h),
    by linarith [hav.1]⟩, (mem_filter.mp he).2⟩)

lemma two (hy : y ∈ ok E) (h : Extreme E y) (he : ∀ e ∈ E, e.card = 2) :
    ∀ i ∈ tight E y, (row (frac E y) i).card = 2 := by
  have h2 : ∀ i ∈ tight E y, 2 ≤ (row (frac E y) i).card := by
    intro i hi
    have h1 := card_pos.mpr (mem_filter.mp hi).2.2
    by_contra! hlt
    obtain ⟨e,hee⟩ := card_eq_one.mp (show (row (frac E y) i).card = 1 by omega)
    have ho := rsum hy i hi
    rw [hee,sum_singleton] at ho
    have hmem : e ∈ row (frac E y) i := by rw [hee];simp
    exact (mem_filter.mp (mem_filter.mp hmem).1).2.2.ne ho
  have h3 : (∑ i ∈ tight E y, (row (frac E y) i).card) ≤ ∑ _i ∈ tight E y, 2 := by
    calc
      _ ≤ ∑ i : Fin n, (row (frac E y) i).card := sum_le_sum_of_subset (subset_univ _)
      _ = ∑ e ∈ frac E y, e.card := by
        simp_rw [row, card_eq_sum_ones, sum_filter]
        rw [sum_comm]
        exact sum_congr rfl fun e _ => by rw [← sum_filter,filter_mem_eq_inter,univ_inter]
      _ = ∑ _e ∈ frac E y, 2 := sum_congr rfl fun e h => he e (mem_filter.mp h).1
      _ ≤ _ := by simp only [sum_const,smul_eq_mul]; simpa using Nat.mul_le_mul_right 2 (crank hy h)
  exact fun i hi => ((sum_eq_sum_iff_of_le h2).mp (le_antisymm (sum_le_sum h2) h3) i hi).symm

lemma half (hy : y ∈ ok E) (h : Extreme E y) (he : ∀ e ∈ E, e.card = 2) :
    ∀ e ∈ E, y e = 0 ∨ y e = 1/2 ∨ y e = 1 := by
  let w := fun e => if e ∈ frac E y then y e - 1/2 else 0
  have hw : w = 0 := by
    apply vanish hy h _ (fun e he => ite_eq_right he)
    intro i hi
    rw [← sum_subset (rsub E y i) (f:=w) (fun e ha hb =>
      ite_eq_right (fun hs => hb (mem_filter.mpr ⟨hs,(mem_filter.mp ha).2⟩)))]
    calc
      _ = ∑ e ∈ row (frac E y) i, (y e - 1/2) :=
        sum_congr rfl fun e h => ite_eq_left (mem_filter.mp h).1
      _ = 0 := by rw [sum_sub_distrib,rsum hy i hi,sum_const,two hy h he i hi];norm_num
  intro e he
  rcases (show 0 ≤ y e from hy.1.1 e).eq_or_lt with h0|h0
  · exact Or.inl h0.symm
  rcases (show y e ≤ 1 from hy.1.2 e).eq_or_lt with h1|h1
  · exact Or.inr (Or.inr h1)
  have hmem : e ∈ frac E y := mem_filter.mpr ⟨he,h0,h1⟩
  exact Or.inr (Or.inl (sub_eq_zero.mp (by simpa only [w,ite_eq_left hmem,Pi.zero_apply] using congrFun hw e)))

end
end Half85
open Half85


theorem Conjectures.Goldbach.Hpz85vHalve : (by
  classical
  exact
    ∀ (n : ℕ) (E : Finset (Finset (Fin n))), (∀ e ∈ E, e.card = 2) →
      let ok := fun x : Finset (Fin n) → ℝ => (∀ e ∈ E, 0 ≤ x e) ∧
        ∀ i : Fin n, 1 ≤ ∑ e ∈ E.filter (fun e => i ∈ e), x e
      ∀ c x : Finset (Fin n) → ℝ, (∀ e ∈ E, 0 ≤ c e) → ok x →
        ∃ y, ok y ∧ (∀ e ∈ E, y e = 0 ∨ y e = 1/2 ∨ y e = 1) ∧
          (∑ e ∈ E, c e * y e) ≤ ∑ e ∈ E, c e * x e) := by
  classical
  intro n E he
  dsimp only
  intro c x hc hx
  let z := fun e => min 1 (max 0 (x e))
  have hz0 : ∀ e, 0 ≤ z e := fun _ => le_min zero_le_one (le_max_left _ _)
  have hz : z ∈ ok E := by
    refine ⟨⟨hz0,fun _ => min_le_left _ _⟩,?_⟩
    intro i
    by_cases h : ∃ e ∈ row E i, 1 ≤ x e
    · obtain ⟨e,he',hx'⟩ := h
      exact (show 1 ≤ z e from le_min le_rfl (hx'.trans (le_max_right _ _))).trans
        (single_le_sum (f:=z) (fun j _ => hz0 j) he')
    push Not at h
    exact (hx.2 i).trans (sum_le_sum (s:=row E i) fun e h' =>
      le_min (h e h').le (le_max_right _ _))
  obtain ⟨y,hy,hc',hm⟩ := extpt E c z hz
  refine ⟨y,⟨fun e _ => hy.1.1 e,hy.2⟩,half hy hm he,hc'.trans ?_⟩
  exact sum_le_sum fun e he => mul_le_mul_of_nonneg_left
    ((min_le_right _ _).trans (max_le (hx.1 e he) le_rfl)) (hc _ he)
