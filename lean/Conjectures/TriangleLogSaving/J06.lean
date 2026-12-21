import Mathlib

/- A recovery set with at most n+1 rows has compatible splits. Two crossing
splits could be simultaneously balanced by a strictly positive vector, and
the remaining measurements then have a common null direction. Compatible
splits give a nearly perfect pairing with at most one pair crossing any cut. -/
namespace J06Cut
open Finset
noncomputable section

abbrev Family := Finset (Finset ℕ)

def sgn (U : Finset ℕ) (i : ℕ) : ℝ := if i ∈ U then -1 else 1
def obs (D U : Finset ℕ) (w : ℕ → ℝ) : ℝ := ∑ i ∈ D, sgn U i * w i
def Good (D : Finset ℕ) (w : ℕ → ℝ) : Prop :=
  (∀ i ∈ D, 0 ≤ w i) ∧ 3 ≤ (D.filter fun i => 0 < w i).card
def Recover (D : Finset ℕ) (H : Family) : Prop :=
  ∀ w v, Good D w → Good D v →
    (∀ U ∈ H, obs D U w ^ 2 = obs D U v ^ 2) → ∀ i ∈ D, w i = v i
def Adm (D : Finset ℕ) (a : ℝ) (w : ℕ → ℝ) : Prop :=
  Good D w ∧ ∑ i ∈ D, w i = 1 ∧ 3 ≤ (D.filter fun i => a ≤ w i).card
def Stable (D : Finset ℕ) (H : Family) (a r : ℝ) : Prop :=
  ∀ w v, Adm D a w → Adm D a v →
    ∃ U ∈ H, r * (∑ i ∈ D, |w i - v i|) ≤ |obs D U w ^ 2 - obs D U v ^ 2|

variable {D U V : Finset ℕ} {H : Family} {a r : ℝ}

theorem sabs (U : Finset ℕ) (i : ℕ) : |sgn U i| = 1 := by
  unfold sgn
  split <;> simp

theorem ob_raw (D U : Finset ℕ) (w : ℕ → ℝ) :
    (∑ i ∈ D, if i ∈ U then -w i else w i) = obs D U w := by
  unfold obs
  apply sum_congr rfl
  intro i _
  by_cases h : i ∈ U <;> simp [sgn,h]

theorem ob_single {i : ℕ} (hi : i ∈ D) (w : ℕ → ℝ) :
    obs D {i} w = (∑ j ∈ D, w j) - 2*w i := by
  rw [← ob_raw, ← add_sum_erase D _ hi, ← add_sum_erase D w hi]
  simp only [mem_singleton, ↓reduceIte]
  have e : (∑ j ∈ D.erase i, if j = i then -w j else w j) = ∑ j ∈ D.erase i, w j := by
    apply sum_congr rfl
    intro j hj
    exact if_neg (mem_erase.mp hj).1
  rw [e]
  ring

theorem ob_empty (D : Finset ℕ) (w : ℕ → ℝ) : obs D ∅ w = ∑ i ∈ D, w i := by
  simp [obs, sgn]

theorem ob_delta (D U : Finset ℕ) (w v : ℕ → ℝ) (c : ℝ) :
    obs D U (fun i => w i + c*v i) = obs D U w + c * obs D U v := by
  unfold obs
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro _ _
  ring

theorem ob_abs (D U : Finset ℕ) {w : ℕ → ℝ} (p : ∀ i ∈ D, 0 ≤ w i) :
    |obs D U w| ≤ ∑ i ∈ D, w i := by
  exact (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun i hi => by
    rw [abs_mul, sabs, one_mul, abs_of_nonneg (p i hi)]))

theorem mass {w : ℕ → ℝ} (p : ∀ i ∈ D, 0 ≤ w i)
    (large : 3 ≤ (D.filter fun i => a ≤ w i).card)
    {x y : ℕ} (hx : x ∈ D) (hy : y ∈ D) (hne : x ≠ y) :
    w x + w y + a ≤ ∑ i ∈ D, w i := by
  obtain ⟨z, hz, hn⟩ := not_subset.mp (show ¬ (D.filter fun i => a ≤ w i) ⊆ {x,y} from by
    intro he
    have hc := card_le_card he
    rw [card_insert_of_notMem (by simp [hne]), card_singleton] at hc
    omega)
  simp only [mem_insert, mem_singleton, not_or] at hn
  obtain ⟨hz,hw⟩ := mem_filter.mp hz
  have e := sum_le_sum_of_subset_of_nonneg (show ({z,x,y} : Finset ℕ) ⊆ D by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> assumption) (f:=w) (fun i hi _ => p i hi)
  rw [sum_insert (by simp [hn.1,hn.2]),sum_insert (by simp [hne]),sum_singleton] at e
  linarith

end
end J06Cut

namespace J06Cut
open Finset
noncomputable section
variable {D U V : Finset ℕ} {H : Family} {a r : ℝ}

def basisCuts (D : Finset ℕ) : Family := insert ∅ (D.image fun i => {i})

theorem sb {i : ℕ} (hi : i ∈ D) : {i} ∈ basisCuts D :=
  mem_insert_of_mem (mem_image_of_mem (fun i : ℕ => ({i} : Finset ℕ)) hi)

theorem good_strict {w : ℕ → ℝ} (h : Good D w)
    {x y : ℕ} (hx : x ∈ D) (hy : y ∈ D) (hne : x ≠ y) :
    w x + w y < ∑ i ∈ D, w i := by
  obtain ⟨z, hz, hn⟩ := not_subset.mp (show ¬ (D.filter fun i => 0 < w i) ⊆ {x,y} from by
    intro he
    have hc := card_le_card he
    rw [card_insert_of_notMem (by simp [hne]), card_singleton] at hc
    have := h.2
    omega)
  simp only [mem_insert, mem_singleton, not_or] at hn
  obtain ⟨hz,hw⟩ := mem_filter.mp hz
  have e := sum_le_sum_of_subset_of_nonneg (show ({z,x,y} : Finset ℕ) ⊆ D by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> assumption) (f:=w) (fun i hi _ => h.1 i hi)
  rw [sum_insert (by simp [hn.1,hn.2]),sum_insert (by simp [hne]),sum_singleton] at e
  linarith

theorem basisRecovers (D : Finset ℕ) : Recover D (basisCuts D) := by
  intro w v hw hv hr
  have h0 := hr ∅ (mem_insert_self _ _)
  rw [ob_empty, ob_empty] at h0
  have he : (∑ i ∈ D, w i) = ∑ i ∈ D, v i :=
    (sq_eq_sq₀ (sum_nonneg hw.1) (sum_nonneg hv.1)).mp h0
  have off : ∀ i ∈ D, w i ≠ v i → w i + v i = ∑ j ∈ D, v j := by
    intro i hi hne
    have h := hr {i} (sb hi)
    rw [ob_single hi, ob_single hi, he, sq_eq_sq_iff_eq_or_eq_neg] at h
    rcases h with h|h
    · exact (hne (by linarith)).elim
    linarith
  intro x hx
  by_contra hn
  by_cases hy : ∃ y ∈ D, x ≠ y ∧ w y ≠ v y
  · obtain ⟨y,hy,hxy,hn'⟩ := hy
    linarith [off x hx hn, off y hy hn', good_strict hw hx hy hxy,
      good_strict hv hx hy hxy]
  have hrest : ∑ i ∈ D.erase x, w i = ∑ i ∈ D.erase x, v i := by
    apply sum_congr rfl
    intro i hi
    obtain ⟨hn',hi⟩ := mem_erase.mp hi
    exact by_contra fun h => hy ⟨i,hi,hn'.symm,h⟩
  rw [sum_erase_eq_sub hx, sum_erase_eq_sub hx] at hrest
  exact hn (by linarith)

end
end J06Cut

namespace J06Cut
open Finset
noncomputable section
variable {D U V : Finset ℕ} {H : Family} {a r : ℝ}

theorem basisStable (hd : 0 < D.card) (ha : 0 < a) {b : ℝ} (hb : 0 < b) (hba : b ≤ a)
    (hbd : (D.card : ℝ)*b ≤ 1) : Stable D (basisCuts D) a (1/2*b) := by
  intro w v hw hv
  let d := fun i => w i - v i
  let s := fun i => w i + v i
  let e := fun i => |1 - s i|
  let f := fun i => |obs D {i} w ^ 2 - obs D {i} v ^ 2|
  have ne := card_pos.mp hd
  obtain ⟨x,hx,hx'⟩ := exists_min_image D e ne
  obtain ⟨y,hy,hy'⟩ := exists_max_image D f ne
  refine ⟨{y},sb hy,?_⟩
  have ef : ∀ i ∈ D, f i = 4 * |d i| * e i := by
    intro i hi
    unfold f
    rw [ob_single hi, ob_single hi, hw.2.1,hv.2.1]
    have iden : (1 - 2*w i)^2 - (1 - 2*v i)^2 = -4*d i*(1-s i) := by
      unfold d s
      ring
    rw [iden, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ)<4)]
  have hp : 0 ≤ f y := abs_nonneg _
  have hs : ∀ i ∈ D, 0 ≤ s i := fun i hi => add_nonneg (hw.1.1 i hi) (hv.1.1 i hi)
  have paid : ∀ i ∈ D.erase x, 4*b*|d i| ≤ (b+s i)*f y := by
    intro i hi
    obtain ⟨hn,hi⟩ := mem_erase.mp hi
    have ma := mass hw.1.1 hw.2.2 hi hx hn
    have mb := mass hv.1.1 hv.2.2 hi hx hn
    rw [hw.2.1] at ma
    rw [hv.2.1] at mb
    have ei : 1 - s i ≤ e i := le_abs_self _
    have ex : 1 - s x ≤ e x := le_abs_self _
    have be : b ≤ e i := by
      have cmp := hx' i hi
      dsimp only [s] at ei ex
      linarith
    have hi' : b ≤ (b + s i) * e i := by
      nlinarith [mul_le_mul_of_nonneg_left be (hs i hi), mul_le_mul_of_nonneg_left ei hb.le]
    calc
      _ ≤ 4*((b+s i)*e i)*|d i| := by gcongr
      _ = (b+s i) * f i := by rw [ef i hi]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hy' i hi) (add_nonneg hb.le (hs i hi))
  have sall : (∑ i ∈ D, (b + s i)) ≤ 3 := by
    simp only [s, sum_add_distrib, sum_const, nsmul_eq_mul, hw.2.1,hv.2.1]
    linarith
  have hp' := sum_le_sum paid
  rw [← mul_sum, ← sum_mul] at hp'
  have ht : (∑ i ∈ D.erase x, (b + s i)) ≤ 3 := by
    rw [sum_erase_eq_sub hx]
    linarith [hs x hx]
  have part := hp'.trans (mul_le_mul_of_nonneg_right ht hp)
  have dz : (∑ i ∈ D, d i) = 0 := by simp [d,sum_sub_distrib,hw.2.1,hv.2.1]
  have z : |d x| ≤ ∑ i ∈ D.erase x, |d i| := by
    have h := abs_sum_le_sum_abs d (D.erase x)
    rwa [sum_erase_eq_sub hx, dz, zero_sub, abs_neg] at h
  change 1/2*b*(∑ i ∈ D, |d i|) ≤ f y
  rw [← add_sum_erase D _ hx]
  nlinarith [mul_le_mul_of_nonneg_left z hb.le]

end
end J06Cut

namespace J06Cut
open Finset
noncomputable section
variable {D U V : Finset ℕ} {H : Family} {a r : ℝ}

def extend (z : D → ℝ) (i : ℕ) : ℝ := if hi : i ∈ D then z ⟨i,hi⟩ else 0

def sensing (D : Finset ℕ) (K : Family) : (D → ℝ) →ₗ[ℝ] (K → ℝ) where
  toFun z U := obs D U (extend z)
  map_add' z y := by
    ext U
    change obs D U _ = obs D U _ + obs D U _
    unfold obs
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    simp [extend,hi,mul_add]
  map_smul' c z := by
    ext U
    change obs D U _ = c * obs D U _
    unfold obs
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    simp [extend,hi]
    <;> ring

theorem common_null (hk : H.card < D.card) :
    ∃ z : ℕ → ℝ, (∃ i ∈ D, z i ≠ 0) ∧ ∀ U ∈ H, obs D U z = 0 := by
  have ex : ∃ z : D → ℝ, sensing D H z = 0 ∧ z ≠ 0 := by
    by_contra! hc
    have hi : Function.Injective (sensing D H) :=
      LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr hc)
    have bound := LinearMap.finrank_le_finrank_of_injective hi
    simp at bound
    omega
  obtain ⟨z, hz, hn⟩ := ex
  refine ⟨extend z, ?_, fun U hu => congrFun hz ⟨U,hu⟩⟩
  by_contra! he
  apply hn
  funext i
  simpa [extend, i.property] using he i i.property

def miss (D U V : Finset ℕ) : Prop :=
  ∃ b c : Prop, ∀ i ∈ D, (i ∈ U ↔ b) → ¬ (i ∈ V ↔ c)

def Compat (D : Finset ℕ) (H : Family) : Prop :=
  ∀ U ∈ H, ∀ V ∈ H, miss D U V

theorem balanced (hc : ¬ miss D U V) (z : ℕ → ℝ) :
    ∃ w, (∀ i ∈ D, |z i| < w i) ∧ obs D U w = 0 ∧ obs D V w = 0 := by
  classical
  let A := fun i j : ℕ =>
    if ((i ∈ U ↔ j ∉ U) ∧ (i ∈ V ↔ j ∉ V)) then |z i| + |z j| + 1 else 0
  refine ⟨fun i => ∑ j ∈ D, A i j, ?_, ?_⟩
  · intro i hi
    have opp : ∃ j ∈ D, (j ∈ U ↔ i ∉ U) ∧ (j ∈ V ↔ i ∉ V) := by
      by_contra! h
      exact hc ⟨i ∉ U, i ∉ V, fun j hj ha => by have := h j hj ha; tauto⟩
    obtain ⟨j,hj,h1,h2⟩ := opp
    have nn : ∀ j ∈ D, 0 ≤ A i j := by
      intro t _
      unfold A
      split <;> positivity
    refine lt_of_lt_of_le ?_ (single_le_sum nn hj)
    have h3 : (i ∈ U ↔ j ∉ U) ∧ (i ∈ V ↔ j ∉ V) := by tauto
    simp only [A, if_pos h3]
    linarith [abs_nonneg (z j)]
  have both : ∀ W : Finset ℕ, W = U ∨ W = V →
      obs D W (fun i => ∑ j ∈ D, A i j) = 0 := by
    intro W hW
    have skew : ∀ i j, sgn W i * A i j = -(sgn W j * A j i) := by
      intro i j
      have e : A j i = A i j := by
        unfold A
        rw [add_comm |z j| |z i|]
        congr 1
        apply propext
        tauto
      rw [e]
      unfold A
      split
      · rename_i h
        have hh : i ∈ W ↔ j ∉ W := by rcases hW with rfl | rfl <;> tauto
        unfold sgn
        by_cases hi : i ∈ W
        · rw [if_pos hi, if_neg (hh.mp hi)]
          ring
        rw [if_neg hi, if_pos (by tauto)]
        ring
      simp
    simp only [obs,mul_sum]
    have eq : (∑ i ∈ D, ∑ j ∈ D, sgn W i * A i j) =
        ∑ i ∈ D, ∑ j ∈ D, -(sgn W j * A j i) := by
      apply sum_congr rfl
      intro i _
      exact sum_congr rfl fun j _ => skew i j
    simp only [sum_neg_distrib] at eq
    rw [sum_comm] at eq ⊢
    linarith
  exact ⟨both U (.inl rfl),both V (.inr rfl)⟩

end
end J06Cut

namespace J06Cut
open Finset
noncomputable section
variable {D U V : Finset ℕ} {H : Family} {a r : ℝ}

theorem good_of_pos (hd : 3 ≤ D.card) {w : ℕ → ℝ} (hw : ∀ i ∈ D, 0 < w i) : Good D w := by
  refine ⟨fun i hi => (hw i hi).le,?_⟩
  rwa [filter_eq_self.mpr hw]

theorem compat_of_recover (hd : 3 ≤ D.card) (hh : H.card ≤ D.card + 1) (hr : Recover D H) :
    Compat D H := by
  intro U hu V hv
  by_cases huv : U = V
  · subst V
    exact ⟨True, False, fun i _ h hh => hh.mp (h.mpr trivial)⟩
  by_contra hc
  have hk : ((H.erase U).erase V).card < D.card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm huv,hv⟩),card_erase_of_mem hu]
    omega
  obtain ⟨z,⟨i,hi,hz⟩,he⟩ := common_null hk
  obtain ⟨w,hw,h1,h2⟩ := balanced hc z
  have eq := hr (fun i => w i + 1*z i) (fun i => w i + (-1)*z i)
    (good_of_pos hd (fun j hj => by linarith [(abs_lt.mp (hw j hj)).1]))
    (good_of_pos hd (fun j hj => by linarith [(abs_lt.mp (hw j hj)).2]))
  have same : ∀ X ∈ H,
      obs D X (fun j => w j + 1*z j)^2 = obs D X (fun j => w j + (-1)*z j)^2 := by
    intro X hX
    rw [ob_delta,ob_delta]
    by_cases x : X = U
    · rw [x,h1]; ring
    by_cases y : X = V
    · rw [y,h2]; ring
    rw [he X (mem_erase.mpr ⟨y,mem_erase.mpr ⟨x,hX⟩⟩)]
    ring
  exact hz (by linarith [eq same i hi])

theorem Compat.sub {E : Finset ℕ} (hc : Compat D H) (hs : E ⊆ D) : Compat E H := by
  intro U hU V hV
  obtain ⟨b,c,h⟩ := hc U hU V hV
  exact ⟨b,c,fun i hi => h i (hs hi)⟩

end
end J06Cut

namespace J06Cut
open Finset
noncomputable section
variable {D U V : Finset ℕ} {H : Family} {a r : ℝ}

def side (D : Finset ℕ) (H : Family) (S : Finset ℕ) : Prop :=
  S = D ∨ ∃ U ∈ H, ∃ b : Prop, ∀ i ∈ D, i ∈ S ↔ (i ∈ U ↔ b)

theorem side_inner {S : Finset ℕ} {x y : ℕ} (hc : Compat D H)
    (hs : side D H S) (hx : x ∈ S) (hy : y ∈ S) (hsub : S ⊆ D)
    (hv : V ∈ H) (split : ¬ (x ∈ V ↔ y ∈ V)) :
    ∃ c : Prop, ∀ i ∈ D, (i ∈ V ↔ c) → i ∈ S := by
  rcases hs with rfl | ⟨U,hu,b,h⟩
  · exact ⟨True,fun i hi _ => hi⟩
  obtain ⟨b',c,hm⟩ := hc U hu V hv
  have hnot : ¬ (b ↔ b') := by
    intro he
    have h1 := hm x (hsub hx) (((h x (hsub hx)).mp hx).trans he)
    have h2 := hm y (hsub hy) (((h y (hsub hy)).mp hy).trans he)
    tauto
  refine ⟨c, fun i hi hvi => (h i hi).mpr ?_⟩
  have hni : ¬ (i ∈ U ↔ b') := fun h' => hm i hi h' hvi
  tauto

theorem twin_pair (hc : Compat D H) (hd : 1 < D.card) :
    ∃ x ∈ D, ∃ y ∈ D, x ≠ y ∧ ∀ V ∈ H, sgn V x = sgn V y ∨
      ∃ t, ∀ i ∈ (D.erase x).erase y, sgn V i = t := by
  classical
  let L := D.powerset.filter fun S => side D H S ∧ 1 < S.card
  have hL : D ∈ L := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),.inl rfl,hd⟩
  obtain ⟨S,hS,hmin⟩ := exists_min_image L card ⟨D,hL⟩
  obtain ⟨hs,hh,h2⟩ := mem_filter.mp hS
  have sub := mem_powerset.mp hs
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp h2
  refine ⟨x,sub hx,y,sub hy,hxy,fun V hv => ?_⟩
  by_cases sp : x ∈ V ↔ y ∈ V
  · left
    simp [sgn,sp]
  right
  obtain ⟨c,hc'⟩ := side_inner hc hh hx hy sub hv sp
  let T := D.filter fun i => (i ∈ V ↔ c)
  have ht : T ⊆ S := by
    intro i hi
    exact hc' i (mem_filter.mp hi).1 (mem_filter.mp hi).2
  have lt : T.card < S.card := by
    apply card_lt_card
    refine ⟨ht,fun hn => ?_⟩
    exact sp (((mem_filter.mp (hn hx)).2).trans (mem_filter.mp (hn hy)).2.symm)
  have ht1 : ¬ 1 < T.card := by
    intro h
    exact (not_le.mpr lt) (hmin T (mem_filter.mpr ⟨mem_powerset.mpr (ht.trans sub),
      .inr ⟨V,hv,c,fun i hi => by simp only [T,mem_filter,hi,true_and]⟩,h⟩))
  refine ⟨if c then 1 else -1,fun i hi => ?_⟩
  obtain ⟨hiy,hi⟩ := mem_erase.mp hi
  obtain ⟨hix,hi⟩ := mem_erase.mp hi
  have missi : ¬ (i ∈ V ↔ c) := by
    intro h
    have hit : i ∈ T := mem_filter.mpr ⟨hi,h⟩
    have he : (x ∈ V ↔ c) ∨ (y ∈ V ↔ c) := by tauto
    rcases he with he|he
    · exact ht1 (one_lt_card.mpr ⟨i,hit,x,mem_filter.mpr ⟨sub hx,he⟩,hix⟩)
    exact ht1 (one_lt_card.mpr ⟨i,hit,y,mem_filter.mpr ⟨sub hy,he⟩,hiy⟩)
  unfold sgn
  by_cases hi' : i ∈ V
  · rw [if_pos hi',if_neg (by tauto)]
  rw [if_neg hi',if_pos (by tauto)]

end
end J06Cut

namespace J06Cut
open Finset
noncomputable section
variable {D U V : Finset ℕ} {H : Family} {a r : ℝ}

theorem discrepancy (D : Finset ℕ) (hc : Compat D H) :
    ∃ z : ℕ → ℝ, (∀ i ∈ D, |z i| ≤ 1) ∧
      (∑ i ∈ D, z i) = 0 ∧ (D.card:ℝ) - 1 ≤ ∑ i ∈ D, |z i| ∧
      ∀ V ∈ H, |obs D V z| ≤ 2 := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases hd : 1 < D.card
    · obtain ⟨x,hx,y,hy,hxy,hpair⟩ := twin_pair hc hd
      let E := (D.erase x).erase y
      have hye : y ∈ D.erase x := mem_erase.mpr ⟨hxy.symm,hy⟩
      have lt : E ⊂ D := Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hx)
      obtain ⟨z,hz,h0,h1,hh⟩ := ih E lt (hc.sub lt.1)
      let f := fun i => if i = x then (1:ℝ) else if i = y then -1 else z i
      have fx : f x = 1 := by simp [f]
      have fy : f y = -1 := by simp [f,hxy.symm]
      have fz : ∀ i ∈ E, f i = z i := by
        intro i hi
        obtain ⟨hiy,hi⟩ := mem_erase.mp hi
        obtain ⟨hix,hi⟩ := mem_erase.mp hi
        simp [f,hix,hiy]
      have addf : ∀ p : ℕ → ℝ → ℝ, (∑ i ∈ D, p i (f i)) =
          p x 1 + (p y (-1) + ∑ i ∈ E, p i (z i)) := by
        intro p
        rw [← add_sum_erase D _ hx, ← add_sum_erase (D.erase x) _ hye, fx, fy]
        exact congrArg (p x 1 + ·) (congrArg (p y (-1) + ·) (sum_congr rfl fun i hi => by rw [fz i hi]))
      refine ⟨f,?_,?_,?_,?_⟩
      · intro i hi
        by_cases q : i = x
        · simp [q,fx]
        by_cases t : i = y
        · simp [t,fy]
        have hm : i ∈ E := mem_erase.mpr ⟨t,mem_erase.mpr ⟨q,hi⟩⟩
        rw [fz i hm]
        exact hz i hm
      · rw [addf (fun _ r => r),h0]
        ring
      · rw [addf (fun _ r => |r|),abs_neg,abs_one]
        have he : D.card = E.card+2 := by
          dsimp only [E]
          rw [card_erase_of_mem hye,card_erase_of_mem hx]
          omega
        rw [he]
        push_cast
        linarith
      intro V hv
      unfold obs
      rw [addf (fun i r => sgn V i*r)]
      rcases hpair V hv with he | ⟨t,ht⟩
      · rw [he, mul_neg_one, mul_one, add_neg_cancel_left]
        exact hh V hv
      have hsum : ∑ i ∈ E, sgn V i * z i = 0 := by
        rw [sum_congr rfl (g:=fun i => t*z i) (fun i hi => by rw [ht i hi]), ← mul_sum, h0, mul_zero]
      rw [hsum, add_zero, mul_neg_one, mul_one]
      exact (abs_add_le _ _).trans (by rw [sabs,abs_neg,sabs]; norm_num)
    refine ⟨fun _ => 0, by simp, by simp, ?_, by simp [obs]⟩
    have h : (D.card:ℝ) ≤ 1 := by exact_mod_cast le_of_not_gt hd
    simp [sub_nonpos.mpr h]

end
end J06Cut

namespace J06Cut
open Finset
noncomputable section
variable {D U V : Finset ℕ} {H : Family} {a r : ℝ}

theorem admissible {w : ℕ → ℝ} (ha : 0 < a) (np : ∀ i ∈ D, 0 ≤ w i)
    (hs : ∑ i ∈ D, w i = 1) (hn : ∀ i ∈ range 3, i ∈ D ∧ a ≤ w i) :
    Adm D a w := by
  refine ⟨⟨np,?_⟩, hs,?_⟩
  · exact (card_range 3).ge.trans (card_le_card (s:=range 3) fun i hi =>
      mem_filter.mpr ⟨(hn i hi).1,ha.trans_le (hn i hi).2⟩)
  exact (card_range 3).ge.trans (card_le_card (s:=range 3) fun i hi => mem_filter.mpr (hn i hi))

def base (a : ℝ) (i : ℕ) := if i ∈ range 3 then a else 0

theorem base_sum (hs : range 3 ⊆ D) (a : ℝ) : (∑ i ∈ D, base a i) = 3*a := by
  unfold base
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hs]
  simp

theorem bound_n {n : ℕ} (hd : 6 ≤ n) (ha : 0 < a) (ha' : a ≤ 1/6)
    (hc : Compat (range n) H) (stab : Stable (range n) H a r) : r ≤ 12 * (1/(n:ℝ)) := by
  have hnr : 6 ≤ (n:ℝ) := by exact_mod_cast hd
  have hn : 0 < (n:ℝ) := by linarith
  have sub : range 3 ⊆ range n := range_mono (by omega)
  obtain ⟨z,hz,h0,h1,hh⟩ := discrepancy (range n) hc
  rw [card_range] at h1
  let b := (1:ℝ)/(2*n)
  have bp : 0 < b := by unfold b; positivity
  let f := fun i => base (1/6) i + b
  have fp : ∀ i ∈ range n, 0 ≤ f i := by
    intro i _
    unfold f base
    split <;> positivity
  have fs : ∑ i ∈ range n, f i = 1 := by
    simp only [f,sum_add_distrib,base_sum sub,sum_const,card_range,nsmul_eq_mul,b]
    field_simp
    <;> ring
  have ok : ∀ c : ℝ, |c| = b → Adm (range n) a (fun i => f i + c*z i) := by
    intro c hcb
    have cmin : ∀ i ∈ range n, 0 ≤ b + c*z i := by
      intro i hi
      have le : |c*z i| ≤ b := by
        rw [abs_mul,hcb]
        exact mul_le_of_le_one_right bp.le (hz i hi)
      linarith [(abs_le.mp le).1]
    apply admissible ha
    · intro i hi
      have : (0:ℝ) ≤ base (1/6) i := by unfold base; split <;> norm_num
      unfold f
      linarith [cmin i hi]
    · rw [sum_add_distrib,fs,← mul_sum,h0,mul_zero,add_zero]
    intro i hi
    refine ⟨sub hi, ?_⟩
    dsimp only [f,base]
    rw [if_pos hi]
    linarith [cmin i (sub hi)]
  obtain ⟨V,hv,he⟩ := stab _ _ (ok b (abs_of_pos bp)) (ok (-b) (by rw [abs_neg, abs_of_pos bp]))
  have dist : (∑ i ∈ range n, |f i+b*z i-(f i+ -b*z i)|) = 2*b * ∑ i ∈ range n, |z i| := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [show f i+b*z i-(f i+ -b*z i)=2*b*z i by ring,abs_mul,
      abs_of_pos (show 0 < 2*b by positivity)]
  rw [dist, ob_delta,ob_delta,show (obs (range n) V f + b*obs (range n) V z)^2 -
      (obs (range n) V f + -b*obs (range n) V z)^2 =
      4*b*obs (range n) V f *obs (range n) V z by ring,abs_mul,abs_mul,
      abs_of_pos (show 0 < 4*b by positivity)] at he
  have hab := ob_abs (range n) V fp
  rw [fs] at hab
  have he' : r*(2*b*∑ i ∈ range n, |z i|) ≤ 4*b*1*2 :=
    he.trans (by gcongr; exact hh V hv)
  have ht : r*(∑ i ∈ range n, |z i|) ≤ 4 := by
    apply le_of_mul_le_mul_left _ bp
    linarith
  by_cases hr : 0 ≤ r
  · rw [← mul_div_assoc,le_div_iff₀ hn]
    nlinarith [mul_le_mul_of_nonneg_left h1 hr, mul_le_mul_of_nonneg_left hnr hr]
  exact (le_of_not_ge hr).trans (by positivity)

end
end J06Cut

namespace J06Cut
open Finset
noncomputable section
variable {D U V : Finset ℕ} {H : Family} {a r : ℝ}

theorem bound_a {n : ℕ} (hd : 6 ≤ n) (ha : 0 < a) (ha' : a ≤ 1/6)
    (stab : Stable (range n) H a r) : r ≤ 12*a := by
  have sub : range 3 ⊆ range n := range_mono (by omega)
  let b := 1-3*a
  have bp : 0 < b := by unfold b; linarith
  let f := fun x i : ℕ => base a i + (if i = x then b else 0)
  have ok : ∀ x ∈ range 3, Adm (range n) a (f x) := by
    intro x hx
    apply admissible ha
    · intro i _
      unfold f base
      split_ifs <;> positivity
    · unfold f
      rw [sum_add_distrib,base_sum sub]
      simp [sub hx,b]
      <;> ring
    intro i hi
    refine ⟨sub hi,?_⟩
    unfold f base
    rw [if_pos hi]
    split <;> linarith
  obtain ⟨V,hv,he⟩ := stab _ _ (ok 0 (by decide)) (ok 1 (by decide))
  have ob : ∀ x ∈ range 3, obs (range n) V (f x) = obs (range n) V (base a) + sgn V x * b := by
    intro x hx
    unfold f obs
    simp [mul_add,sum_add_distrib, mul_ite,sub hx]
  have hsig : ∀ i, sgn V i ^ 2 = 1 := by
    intro i
    unfold sgn
    split <;> norm_num
  have ident : obs (range n) V (f 0) ^ 2 - obs (range n) V (f 1) ^ 2 =
      2 * obs (range n) V (base a) * (sgn V 0 - sgn V 1) * b := by
    rw [ob 0 (by decide),ob 1 (by decide)]
    linear_combination (b^2)*(hsig 0) - (b^2)*(hsig 1)
  have bound : |obs (range n) V (base a)| ≤ 3*a := by
    rw [← base_sum sub]
    apply ob_abs
    intro i _
    unfold base
    split <;> positivity
  have bs : |sgn V 0 - sgn V 1| ≤ 2 :=
    (abs_sub _ _).trans (by rw [sabs,sabs]; norm_num)
  rw [ident,abs_mul,abs_mul,abs_mul,abs_of_pos bp, abs_of_pos (by norm_num : (0:ℝ) < 2)] at he
  have upper : r * (∑ i ∈ range n, |f 0 i - f 1 i|) ≤ 2*(3*a)*2*b :=
    he.trans (by gcongr)
  have lower : b ≤ ∑ i ∈ range n, |f 0 i - f 1 i| := by
    refine le_trans ?_ (single_le_sum (f:=fun i => |f 0 i - f 1 i|)
      (fun _ _ => abs_nonneg _) (sub (show 0 ∈ range 3 by decide)))
    simp [f,abs_of_pos bp]
  by_cases hr : 0 ≤ r
  · apply le_of_mul_le_mul_right _ bp
    linarith [mul_le_mul_of_nonneg_left lower hr]
  exact (le_of_not_ge hr).trans (by positivity)

theorem card_basis (D : Finset ℕ) : (basisCuts D).card = D.card+1 := by
  unfold basisCuts
  rw [card_insert_of_notMem (by simp),card_image_of_injective]
  intro x y h
  simpa using h

theorem basis_subset (D : Finset ℕ) : basisCuts D ⊆ D.powerset := by
  intro U hu
  refine mem_powerset.mpr ?_
  rcases mem_insert.mp hu with h|h
  · simp [h]
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  exact singleton_subset_iff.mpr hi

end
end J06Cut

open J06Cut Finset

theorem Conjectures.TriangleLogSaving.J06 : (open scoped Classical in
let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let readSq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let recovers := fun (D : Finset ℕ) (cut : Finset ℕ → Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ w v : ℕ → ℝ, good D w → good D v →
    (∀ V ∈ H, readSq D (cut V) w = readSq D (cut V) v) → ∀ x ∈ D, w x = v x
let normed := fun (D : Finset ℕ) (a : ℝ) (w : ℕ → ℝ) =>
  good D w ∧ (∑ x ∈ D, w x) = 1 ∧ 3 ≤ (D.filter fun x => a ≤ w x).card
let stable := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) (a r : ℝ) =>
  ∀ w v : ℕ → ℝ, normed D a w → normed D a v →
    ∃ U ∈ H, r * (∑ x ∈ D, |w x-v x|) ≤ |readSq D U w - readSq D U v|
∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ n : ℕ, 6 ≤ n →
  let D := Finset.range n
  ∀ a : ℝ, 0 < a → a ≤ 1/6 →
    let v := min a (1/(n:ℝ))
    let valid := fun H : Finset (Finset ℕ) =>
      H ⊆ D.powerset ∧ H.card = n+1 ∧ recovers D (fun U => U) H
    (∃ H, valid H ∧ stable D H a (c*v)) ∧
    (∀ H, valid H → ∀ r : ℝ, stable D H a r → r ≤ C*v)) := by
  classical
  dsimp only
  simp only [ob_raw]
  refine ⟨1/2,12,by norm_num,by norm_num,?_⟩
  intro n hn a ha ha'
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  constructor
  · refine ⟨basisCuts (range n), ⟨basis_subset _, by rw [card_basis,card_range], basisRecovers _⟩,
      basisStable (by rw [card_range]; omega) ha (lt_min ha (by positivity)) (min_le_left _ _) ?_⟩
    rw [card_range]
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hn'.le).trans
      (le_of_eq (by field_simp))
  intro H hv r hs
  have hh := compat_of_recover (D:=range n) (H:=H)
    (by rw [card_range]; omega) (by rw [hv.2.1, card_range]) hv.2.2
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 12)]
  exact le_min (bound_a hn ha ha' hs) (bound_n hn ha ha' hh hs)
