import Conjectures.Goldbach.AlreadZetaCompositumC4.Block022
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block024

section FileGBReverse
/-!
# 有限商内反向恢复与三组真实变换

向足够高的原行填零后再投到消元行。正向生成给单射，
逐层数目守恒给满射。只在取值同态的核中使用生成和三角条件。
历史上保持 D = x + z − c N⁻¹ y，换成 N D 只在当前同顶组进行。
-/
noncomputable section
namespace Goldbach.Arithmetic.Mixer
open OAI.NumberTheory.Beal.Jets
open Finset Sum
open scoped Classical BigOperators

variable {B A : Type} [Fintype B] [AddCommGroup A] (M : Mixer B)

def evaluate (x : B → A) : RowMap B A →+ A where
  toFun f := f x
  map_zero' := rfl
  map_add' _ _ := rfl

def reduced (q : B → ℕ) (i : B) : RowMap B A :=
  M.vary (RowMap B A) q projection i

def marked (q : B → ℕ) (d : ℕ) : Finset B := univ.filter fun i => d ≤ q i

theorem hit {q : B → ℕ} {d : ℕ} {i : B} :
    i ∈ marked q d ↔ d ≤ q i := by simp [marked]

theorem count_marked (q : B → ℕ) (d : ℕ) :
    (marked (M.order q) d).card = (marked q d).card := by
  simpa only [marked,Finset.sum_boole,Nat.cast_id] using
    M.balance q (fun n => if d ≤ n then 1 else 0)

def raw (q : B → ℕ) (d : ℕ) (x : B → A) (i : marked q d) := x i.val

def read (q : B → ℕ) (d : ℕ) (x : B → A) (j : marked (M.order q) d) :=
  M.reduced q j.val x

def pad (q : B → ℕ) (d : ℕ) (a : marked q d → A) (i : B) :=
  if hi : i ∈ marked q d then a ⟨i,hi⟩ else 0

theorem raw_pad (q : B → ℕ) (d : ℕ) (a : marked q d → A) : raw q d (pad q d a) = a := by
  funext i
  simp [raw,pad,i.property]

theorem forward (q : B → ℕ) (d : ℕ) {x y : B → A}
    (h : M.read q d x = M.read q d y) : raw q d x = raw q d y := by
  let H := (evaluate (x-y)).ker
  have hp (j : B) (hj : d ≤ M.order q j) : M.reduced q j ∈ H := by
    change M.reduced q j (x-y) = 0
    rw [map_sub,sub_eq_zero]
    exact congrFun h ⟨j,hit.mpr hj⟩
  funext i
  have he := M.generate q (projection (F := A)) H d hp i.val (hit.mp i.property)
  change x i.val - y i.val = 0 at he
  exact sub_eq_zero.mp he

theorem complete [Finite A] (q : B → ℕ) (d : ℕ) :
    Function.Bijective (fun a : marked q d → A => M.read q d (pad q d a)) := by
  let _ := Fintype.ofFinite A
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro a b h
    simpa only [raw_pad] using M.forward q d h
  · simp only [Fintype.card_fun,Fintype.card_coe,M.count_marked]

theorem reverse [Finite A] (q : B → ℕ) (d : ℕ) {x y : B → A}
    (h : raw q d x = raw q d y) : M.read q d x = M.read q d y := by
  have get (z : B → A) : M.read q d (pad q d (raw q d z)) = M.read q d z := by
    obtain ⟨a,ha⟩ := (M.complete (A := A) q d).surjective (M.read q d z)
    have he : a = raw q d z := by simpa only [raw_pad] using M.forward q d ha
    rw [← he]
    exact ha
  exact (get x).symm.trans ((congrArg (fun a => M.read q d (pad q d a)) h).trans (get y))

theorem exact_rows [Finite A] (q : B → ℕ) (d : ℕ) (x y : B → A) :
    (∀ j, d ≤ M.order q j → M.reduced q j x = M.reduced q j y) ↔
      ∀ i, d ≤ q i → x i = y i := by
  constructor
  · intro h i hi
    have he : M.read q d x = M.read q d y :=
      funext fun j => h j.val (hit.mp j.property)
    exact congrFun (M.forward q d he) ⟨i,hit.mpr hi⟩
  · intro h j hj
    have he : raw q d x = raw q d y := funext fun i => h i.val (hit.mp i.property)
    exact congrFun (M.reverse q d he) ⟨j,hit.mpr hj⟩

theorem act_apply (x : B → A) (i : B) :
    M.act (RowMap B A) projection i x = M.act A x i := by
  exact M.commute (evaluate x) projection i

theorem last [Finite A] (q : B → ℕ) (d : ℕ) {x y : B → A} (i : B)
    (hi : d ≤ M.order q i) (h : ∀ k, d ≤ q k → x k = y k)
    (early : ∀ j, M.rank i < M.rank j → M.act A x j = M.act A y j) :
    M.act A x i = M.act A y i := by
  let H := (evaluate (x-y)).ker
  have prev (j : B) (hj : M.rank i < M.rank j) :
      M.act (RowMap B A) projection j ∈ H := by
    change M.act (RowMap B A) projection j (x-y) = 0
    rw [M.act_apply,map_sub,Pi.sub_apply,sub_eq_zero]
    exact early j hj
  have h1 : M.reduced q i ∈ H := by
    change M.reduced q i (x-y) = 0
    rw [map_sub,sub_eq_zero]
    exact (M.exact_rows q d x y).mpr h i hi
  have h2 : M.reduced q i - M.act (RowMap B A) projection i ∈ H :=
    M.earlier q projection H i prev
  have h3 : M.act (RowMap B A) projection i ∈ H := by
    simpa only [sub_sub_cancel] using H.sub_mem h1 h2
  change M.act (RowMap B A) projection i (x-y) = 0 at h3
  rwa [M.act_apply,map_sub,Pi.sub_apply,sub_eq_zero] at h3

end Goldbach.Arithmetic.Mixer
end

noncomputable section
namespace Goldbach.Arithmetic.Mixer
open Board Sum Finset
open scoped Classical BigOperators

variable {B A F : Type} [Fintype B] [AddCommGroup A] [AddCommGroup F] (M : Mixer B)

theorem commute_inv (f : A →+ F) (x : B → A) (i : B) :
    f ((M.act A).symm x i) = (M.act F).symm (fun j => f (x j)) i := by
  have h : (fun j => f ((M.act A).symm x j)) = (M.act F).symm (fun j => f (x j)) := by
    apply (M.act F).injective
    rw [AddEquiv.apply_symm_apply]
    funext j
    rw [← M.commute,AddEquiv.apply_symm_apply]
  exact congrFun h i

def drive (c : ℕ) (x y z : B → A) := x - c • (M.act A).symm y + z

theorem same_top (c : ℕ) (x y z : B → A) :
    M.act A (M.drive c x y z) = M.act A (x+z) - c • y := by
  rw [drive,map_add,map_sub,map_nsmul,AddEquiv.apply_symm_apply,map_add]
  abel

def front (v : Row B → A) (i : B) := v (.inl i)
def middle (v : Row B → A) (i : B) := v (.inr (.inl i))
def reserveRows (v : Row B → A) (i : B) := v (.inr (.inr i))

def three (x y z : B → A) : Row B → A := Sum.elim x (Sum.elim y z)

theorem assemble (v : Row B → A) : three (front v) (middle v) (reserveRows v) = v := by
  funext j
  rcases j with i|i|i <;> rfl

def gate (A : Type) [AddCommGroup A] (c : ℕ) : (Row B → A) ≃+ (Row B → A) where
  toFun v := three (M.drive c (front v) (middle v) (reserveRows v)) (middle v) (reserveRows v)
  invFun v := three (front v - reserveRows v + c • (M.act A).symm (middle v)) (middle v) (reserveRows v)
  left_inv v := by
    change three (M.drive c (front v) (middle v) (reserveRows v) - reserveRows v +
      c • (M.act A).symm (middle v)) (middle v) (reserveRows v) = v
    rw [drive,add_sub_cancel_right,sub_add_cancel,assemble]
  right_inv v := by
    change three (M.drive c (front v - reserveRows v + c • (M.act A).symm (middle v))
      (middle v) (reserveRows v)) (middle v) (reserveRows v) = v
    rw [drive,add_sub_cancel_right,sub_add_cancel,assemble]
  map_add' v w := by
    have h : M.drive c (front (v+w)) (middle (v+w)) (reserveRows (v+w)) =
        M.drive c (front v) (middle v) (reserveRows v) + M.drive c (front w) (middle w) (reserveRows w) := by
      change M.drive c (front v + front w) (middle v + middle w) (reserveRows v + reserveRows w) = _
      unfold drive
      rw [map_add,smul_add]
      abel
    rw [h]
    funext j
    rcases j with i|i|i <;> rfl

theorem gate_map (c : ℕ) (f : A →+ F) (v : Row B → A) (j : Row B) :
    f (M.gate A c v j) = M.gate F c (f ∘ v) j := by
  rcases j with i|i|i
  · change f (v (.inl i) - c • (M.act A).symm (middle v) i + v (.inr (.inr i))) =
      f (v (.inl i)) - c • (M.act F).symm (fun k => f (middle v k)) i +
        f (v (.inr (.inr i)))
    rw [map_add,map_sub,map_nsmul,M.commute_inv]
  · rfl
  · rfl

theorem cancel_nat {c n : ℕ} (h : c.Coprime n) (hz : ∀ x : A, n • x = 0) :
    Function.Injective (fun x : A => c • x) := by
  obtain ⟨u,v,he⟩ := h.isCoprime
  have get (x : A) : u • (c • x) = x := by
    have hp := congrArg (fun i : ℤ => i • x) he
    simpa only [add_smul,mul_smul,natCast_zsmul,hz,smul_zero,add_zero,one_smul] using hp
  intro x y hxy
  calc
    x = u • (c • x) := (get x).symm
    _ = u • (c • y) := congrArg (fun z => u • z) hxy
    _ = y := get y

variable {x y z x' y' z' : B → A} {c : ℕ}

/- At a fixed jet level compare two outcomes. At the pure top
all D and R have already been read, and only strictly earlier Y. -/
theorem pure [Finite A] (q : B → ℕ) (d : ℕ) (i : B) (hi : d ≤ M.order q i)
    (hc : Function.Injective (fun x : A => c • x))
    (hx : ∀ k, d ≤ q k → x k = x' k) (hr : z = z')
    (hd : M.drive c x y z = M.drive c x' y' z')
    (prev : ∀ k, M.rank i < M.rank k → y k = y' k) : y i = y' i := by
  subst z'
  have h := congrArg (M.act A) hd
  rw [M.same_top,M.same_top,map_add,map_add] at h
  have row (k : B) : M.act A x k + M.act A z k - c • y k =
      M.act A x' k + M.act A z k - c • y' k := congrFun h k
  have early (k : B) (hk : M.rank i < M.rank k) : M.act A x k = M.act A x' k := by
    have he := row k
    rw [prev k hk] at he
    exact add_right_cancel (sub_left_inj.mp he)
  have hi' := row i
  rw [M.last q d i hi hx early] at hi'
  exact hc (sub_right_inj.mp hi')

/- At the mixed top only the selected original coordinate is needed. -/
theorem mixed (i : B) (hx : x i = x' i) (hy : y = y')
    (hd : M.drive c x y z = M.drive c x' y' z') : z i = z' i := by
  subst y'
  have h := congrFun hd i
  simp only [drive,Pi.add_apply,Pi.sub_apply,hx] at h
  exact add_left_cancel h

end Goldbach.Arithmetic.Mixer
end

noncomputable section
namespace Goldbach.Arithmetic.Mixer
open Board Sum Finset
open scoped Classical BigOperators

variable {B A F J : Type} [Fintype B] [AddCommGroup A] [AddCommGroup F] (M : Mixer B)

def unitRow {I : Type} (i j : I) : ℤ := if i = j then 1 else 0

def dot {I : Type} [Fintype I] (v : I → A) : (I → ℤ) →+ A where
  toFun a := ∑ j, a j • v j
  map_zero' := by simp
  map_add' a b := by simp only [Pi.add_apply,add_smul,sum_add_distrib]

theorem dot_id {I : Type} [Fintype I] (v : I → A) : dot v ∘ unitRow = v := by
  funext i
  change ∑ j, unitRow i j • v j = v i
  simp only [unitRow,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq,mem_univ,ite_true]

def entry (c : ℕ) := M.gate (Row B → ℤ) c unitRow

theorem matrix (c : ℕ) (v : Row B → A) (i : Row B) :
    M.gate A c v i = ∑ j, M.entry c i j • v j := by
  have h := M.gate_map c (dot v) unitRow i
  rw [dot_id] at h
  exact h.symm

variable [Fintype J] [DecidableEq J] (c : J → ℕ)

def tensor (v : (J → Row B) → A) (a : J → Row B) :=
  ∑ b : J → Row B, (∏ j, M.entry (c j) (a j) (b j)) • v b

def fiber (v : (J → Row B) → A) (a : J → Row B) (k : J) (i : Row B) :=
  ∑ z : {j : J // j ≠ k} → Row B,
    (∏ j ∈ univ.erase k, M.entry (c j) (a j) (line k (i,z) j)) • v (line k (i,z))

theorem split_tensor (v : (J → Row B) → A) (a : J → Row B) (k : J) (i : Row B) :
    M.tensor c v (Function.update a k i) = M.gate A (c k) (M.fiber c v a k) i := by
  rw [tensor,← Equiv.sum_comp (line k) _,Fintype.sum_prod_type,M.matrix]
  refine sum_congr rfl fun j _ => ?_
  rw [fiber,Finset.smul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [← Finset.mul_prod_erase _ _ (mem_univ k),Function.update_self,
    show line k (j,z) k = j by simp [line],← mul_smul]
  have h : (∏ l ∈ univ.erase k, M.entry (c l) (Function.update a k i l) (line k (j,z) l)) =
      ∏ l ∈ univ.erase k, M.entry (c l) (a l) (line k (j,z) l) := by
    exact prod_congr rfl fun l hl => by rw [Function.update_of_ne (mem_erase.mp hl).1]
  rw [h]

theorem observed (f : A →+ F) (v : (J → Row B) → A) (a : J → Row B) (k : J)
    (i : Row B) :
    f (M.tensor c v (Function.update a k i)) =
      M.gate F (c k) (f ∘ M.fiber c v a k) i := by
  rw [M.split_tensor,M.gate_map]

theorem slice_known (f : A →+ F) (v w : (J → Row B) → A) (a : J → Row B) (k : J)
    (i : Row B) (h : ∀ b, b k = i → f (v b) = f (w b)) :
    (f ∘ M.fiber c v a k) i = (f ∘ M.fiber c w a k) i := by
  simp only [Function.comp_apply,fiber,map_sum,map_zsmul]
  exact sum_congr rfl fun z _ => by rw [h _ (by simp [line])]

def before (mix : Bool) (i j : Row B) : Prop :=
  match i,j with
  | .inr (.inl _),.inl _ => mix = false
  | .inr (.inl a),.inr (.inl b) => mix = false ∧ M.rank a < M.rank b
  | .inr (.inl _),.inr (.inr _) => mix = false
  | .inr (.inr _),.inl _ => mix = true
  | .inr (.inr _),.inr (.inl _) => mix = true
  | _,_ => False

def supply (q : B → ℕ) (mix : Bool) : Row B → ℕ :=
  three (fun _ => 0) (fun i => if mix then 0 else M.order q i)
    (fun i => if mix then q i else 0)

theorem ascending (q : B → ℕ) (mix : Bool) (w : ℕ → ℕ) (hw : w 0 = 0) :
    (∑ j, w (M.supply q mix j)) = ∑ i, w (q i) := by
  cases mix <;> simp [supply,three,Row,Fintype.sum_sum_type,hw,M.balance q w]

set_option maxHeartbeats 460000 in
theorem terminal_read [Finite F] (f : A →+ F) (v w : (J → Row B) → A)
    (a : J → Row B) (k : J) (q : B → ℕ) (mix : Bool) {d : ℕ} (hd : 0 < d)
    (hi : d ≤ M.supply q mix (a k))
    (hc : mix = false → Function.Injective (fun z : F => c k • z))
    (hx : ∀ i, d ≤ q i → ∀ b, b k = .inl i → f (v b) = f (w b))
    (prev : ∀ j, M.before mix (a k) j →
      f (M.tensor c v (Function.update a k j)) = f (M.tensor c w (Function.update a k j))) :
    f (M.tensor c v a) = f (M.tensor c w a) := by
  let V := f ∘ M.fiber c v a k
  let W := f ∘ M.fiber c w a k
  have hp (j : Row B) (hj : M.before mix (a k) j) :
      M.gate F (c k) V j = M.gate F (c k) W j := by
    have p := prev j hj
    rw [M.observed,M.observed] at p
    exact p
  have tx (i : B) (h : d ≤ q i) : front V i = front W i :=
    M.slice_known c f v w a k _ (hx i h)
  have target : M.gate F (c k) V (a k) = M.gate F (c k) W (a k) := by
    rcases he : a k with i | i | i <;> rw [he] at hi
    · exact (hd.not_ge hi).elim
    · cases mix
      · refine M.pure (c := c k) (x := front V) (y := middle V) (z := reserveRows V)
          (x' := front W) (y' := middle W) (z' := reserveRows W) q d i hi (hc rfl) tx ?_ ?_ ?_
        · exact funext fun j => hp (.inr (.inr j)) (by rw [he]; rfl)
        · exact funext fun j => hp (.inl j) (by rw [he]; rfl)
        · exact fun j hj => hp (.inr (.inl j)) (by rw [he]; exact ⟨rfl,hj⟩)
      · exact (hd.not_ge hi).elim
    · cases mix
      · exact (hd.not_ge hi).elim
      · refine M.mixed (c := c k) (x := front V) (y := middle V) (z := reserveRows V)
          (x' := front W) (y' := middle W) (z' := reserveRows W) i (tx i hi) ?_ ?_
        · exact funext fun j => hp (.inr (.inl j)) (by rw [he]; rfl)
        · exact funext fun j => hp (.inl j) (by rw [he]; rfl)
  simpa only [Function.update_eq_self] using
    (M.observed c f v a k (a k)).trans (target.trans (M.observed c f w a k (a k)).symm)

end Goldbach.Arithmetic.Mixer
end

noncomputable section
namespace Goldbach.Arithmetic.Mixer
open Board Sum Finset
open scoped Classical BigOperators

variable {B J : Type} [Fintype B] (M : Mixer B)

def peakRank : ℤ := (∑ i, |M.rank i|) + 1

theorem less_peak (i : B) : M.rank i < M.peakRank := by
  have h := single_le_sum (f := fun j => |M.rank j|) (fun j _ => abs_nonneg _) (mem_univ i)
  exact lt_of_le_of_lt ((le_abs_self _).trans h) (lt_add_one _)

def priority (mix : Bool) : Row B → ℤ :=
  if mix then three (fun _ => 1) (fun _ => 1) (fun _ => 0)
  else three (fun _ => M.peakRank) M.rank (fun _ => M.peakRank)

theorem prior_lt {mix : Bool} {i j : Row B} (h : M.before mix i j) :
    M.priority mix i < M.priority mix j := by
  rcases i with a|a|a <;> rcases j with b|b|b <;> cases mix <;>
    simp [before,priority,three] at h ⊢ <;> first | exact h | exact M.less_peak _

theorem prior_le {mix : Bool} {i j : Row B} (h : M.before mix i j)
    {δ : B → ℝ} {R : ℝ} {r a : ℕ} (H : Schedule.Layout M R r a δ)
    (hR : 0 < R) (hd : ∀ i, 0 ≤ δ i) :
    roof H.t δ H.U mix i ≤ roof H.t δ H.U mix j := by
  have hu : 0 ≤ H.U := (mul_nonneg (by positivity) hR.le).trans H.top
  have he (k : B) : H.t k - δ k ≤ H.U :=
    (sub_le_self _ (hd k)).trans ((sub_nonneg.mp
      ((mul_nonneg (by positivity) hR.le).trans (H.gap k))).trans (H.high k))
  rcases i with a|a|a <;> rcases j with b|b|b <;> cases mix <;>
    simp [before,roof] at h ⊢ <;>
    first | exact sub_le_iff_le_add.mp (he _) | exact sub_le_iff_le_add.mp (H.order _ _ h).le | exact hu | exact H.bot _

variable [Fintype J] [DecidableEq J]

def senior (mix : J → Bool) (v : J → Row B) := ∑ j, M.priority (mix j) (v j)

theorem earlier_in_word (mix : J → Bool) (v : J → Row B) (k : J) {j : Row B}
    (h : M.before (mix k) (v k) j) :
    M.senior mix v < M.senior mix (Function.update v k j) := by
  refine sum_lt_sum (fun l _ => ?_) ⟨k,mem_univ _,?_⟩
  · by_cases eq : l = k
    · subst l
      rw [Function.update_self]
      exact (M.prior_lt h).le
    · rw [Function.update_of_ne eq]
  · rw [Function.update_self]
    exact M.prior_lt h

theorem earlier_clipped (mix : J → Bool) (v : J → Row B) (k : J) {j : Row B}
    (h : M.before (mix k) (v k) j)
    {δ : B → ℝ} {R : ℝ} {r a : ℕ} (H : Schedule.Layout M R r a δ)
    (hR : 0 < R) (hd : ∀ i, 0 ≤ δ i) (d w : ℝ) :
    clipped (fun l => roof H.t δ H.U (mix l)) d w v ≤
      clipped (fun l => roof H.t δ H.U (mix l)) d w (Function.update v k j) := by
  refine sub_le_sub (max_le_max le_rfl (add_le_add le_rfl ?_)) le_rfl
  refine sum_le_sum fun l _ => ?_
  by_cases eq : l = k
  · subst l
    rw [Function.update_self]
    exact M.prior_le h H hR hd
  · rw [Function.update_of_ne eq]

end Goldbach.Arithmetic.Mixer
end
end FileGBReverse

section FileGBLength
/-!
# 实际历史行的整基坐标计数

张量使用逐位置真实逆矩阵。单个 D 行的主项是第一组输入的权，
Y 与 R 均为单位权。最后逐坐标作前缀整数除法并容纳鲜字母。
-/
noncomputable section
namespace Goldbach.Arithmetic.Mixer
open Board Sum Finset Real
open scoped Classical BigOperators

variable {B J : Type} [Fintype B] (M : Mixer B)

def invEntry (i j : B) : ℤ := (M.act ℤ).symm (fun k => unitRow k j) i

def coordRow (j : Row B) : (Row B → ℤ) →+ ℤ where
  toFun f := f j
  map_zero' := rfl
  map_add' _ _ := rfl

theorem value (c : ℕ) (i j : Row B) :
    M.entry c i j = M.gate ℤ c (fun l => unitRow l j) i :=
  M.gate_map c (coordRow j) unitRow i

theorem first_first (c : ℕ) (i j : B) :
    M.entry c (.inl i) (.inl j) = unitRow i j := by
  rw [M.value]
  have h : middle (fun l => unitRow l (.inl j)) = (0 : B → ℤ) := by
    funext l
    simp [middle,unitRow]
  change unitRow (.inl i : Row B) (.inl j) -
    c • (M.act ℤ).symm (middle (fun l => unitRow l (.inl j))) i +
      unitRow (.inr (.inr i) : Row B) (.inl j) = _
  rw [h,map_zero]
  simp [unitRow]

theorem first_middle (c : ℕ) (i j : B) :
    M.entry c (.inl i) (.inr (.inl j)) = -((c:ℤ) * M.invEntry i j) := by
  rw [M.value]
  have h : middle (fun l => unitRow l (.inr (.inl j))) = (fun l : B => unitRow l j) := by
    funext l
    simp [middle,unitRow]
  change unitRow (.inl i : Row B) (.inr (.inl j)) -
    c • (M.act ℤ).symm (middle (fun l => unitRow l (.inr (.inl j)))) i +
      unitRow (.inr (.inr i) : Row B) (.inr (.inl j)) = _
  rw [h]
  simp [unitRow,invEntry,nsmul_eq_mul]

theorem first_back (c : ℕ) (i j : B) :
    M.entry c (.inl i) (.inr (.inr j)) = unitRow i j := by
  rw [M.value]
  have h : middle (fun l => unitRow l (.inr (.inr j))) = (0 : B → ℤ) := by
    funext l
    simp [middle,unitRow]
  change unitRow (.inl i : Row B) (.inr (.inr j)) -
    c • (M.act ℤ).symm (middle (fun l => unitRow l (.inr (.inr j)))) i +
      unitRow (.inr (.inr i) : Row B) (.inr (.inr j)) = _
  rw [h,map_zero]
  simp [unitRow]

def gamma (z : ℝ) : Row B → ℝ := three (fun _ => z) (fun _ => 0) (fun _ => 0)

def size (c : ℕ) (z : ℝ) (i : Row B) : ℝ :=
  ∑ j, |(M.entry c i j : ℝ)| * exp (gamma z j)

theorem size_first (c : ℕ) (z : ℝ) (i : B) :
    M.size c z (.inl i) = exp z + (c:ℝ)*(∑ j, |(M.invEntry i j : ℝ)|) + 1 := by
  unfold size Row
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [M.first_first,M.first_middle,M.first_back,gamma,three,Sum.elim_inl,Sum.elim_inr,
    exp_zero,Int.cast_neg,Int.cast_mul,Int.cast_natCast,abs_neg,abs_mul,Nat.abs_cast,mul_one]
  have h : ∑ j, |(unitRow i j : ℝ)| = 1 := by
    rw [sum_eq_single_of_mem i (mem_univ i)]
    · simp [unitRow]
    · exact fun j _ hj => by simp [unitRow,Ne.symm hj]
  rw [← sum_mul,h,← mul_sum]
  ring

theorem size_unit (c : ℕ) (z : ℝ) (i : B ⊕ B) :
    M.size c z (.inr i) = 1 := by
  have h (j : Row B) : M.entry c (.inr i) j = unitRow (.inr i : Row B) j := by
    cases i <;> rfl
  rw [size,Finset.sum_eq_single_of_mem (.inr i) (mem_univ _)]
  · rw [h]
    cases i <;> simp [unitRow,gamma,three]
  · intro j _ hj
    simp [h,unitRow,Ne.symm hj]

def excess := (∑ i, ∑ j, |(M.invEntry i j : ℝ)|) + 1

theorem extra_nonneg : 0 ≤ M.excess := by unfold excess; positivity

theorem size_le {a c : ℕ} {z : ℝ} (hc : 1 ≤ c) (hs : (c:ℝ)*2^a ≤ exp z) (i : Row B) :
    M.size c z i ≤ exp (gamma z i + M.excess/2^a) := by
  rcases i with j|j
  · have hi : (∑ k, |(M.invEntry j k : ℝ)|) ≤ (∑ i, ∑ k, |(M.invEntry i k : ℝ)|) :=
      single_le_sum (f := fun i => ∑ k, |(M.invEntry i k : ℝ)|)
        (fun i _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ j)
    have h1 : (1:ℝ) ≤ c := by exact_mod_cast hc
    have h2 : (c:ℝ) ≤ exp z / (2:ℝ)^a := (le_div_iff₀ (by positivity)).mpr hs
    have hx := mul_le_mul_of_nonneg_right h2 M.extra_nonneg
    have hy := mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg c : (0:ℝ) ≤ c)
    have hw := mul_le_mul_of_nonneg_left (add_one_le_exp (M.excess/2^a)) (exp_pos z).le
    rw [M.size_first,exp_add]
    change _ ≤ exp z * exp (M.excess / 2^a)
    refine le_trans ?_ hw
    rw [div_mul_eq_mul_div] at hx
    rw [mul_add,← mul_div_assoc]
    unfold excess at hx ⊢
    linarith only [h1,hx,hy]
  · rw [M.size_unit,one_le_exp_iff]
    have hq : 0 ≤ M.excess / (2:ℝ)^a := div_nonneg M.extra_nonneg (by positivity)
    cases j <;> simpa [gamma,three] using hq

end Goldbach.Arithmetic.Mixer
end

noncomputable section
namespace Goldbach.Arithmetic.Mixer
open Board Sum Finset Real
open scoped Classical BigOperators

variable {B J A : Type} [Fintype B] [Fintype J] [AddCommGroup A] (M : Mixer B)
variable (c : J → ℕ) (z : ℝ)

def boost (v : J → Row B) := ∑ j, gamma z (v j)

theorem weighted [DecidableEq J] (v : J → Row B) :
    (∑ u : J → Row B, |((∏ j, M.entry (c j) (v j) (u j) : ℤ) : ℝ)| * exp (boost z u)) =
      ∏ j, M.size (c j) z (v j) := by
  unfold size
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [boost,Int.cast_prod,Finset.abs_prod,exp_sum,Finset.prod_mul_distrib]

theorem expansion (f : A →+ ℝ) (x : (J → Row B) → A) (R : ℝ)
    (h : ∀ u, |f (x u)| ≤ exp (R + boost z u)) (v : J → Row B) :
    |f (M.tensor c x v)| ≤ exp R * ∏ j, M.size (c j) z (v j) := by
  classical
  rw [tensor,map_sum,← M.weighted c z v,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans (sum_le_sum fun u _ => ?_)
  rw [map_zsmul,zsmul_eq_mul,abs_mul,mul_left_comm (exp R),← exp_add]
  exact mul_le_mul_of_nonneg_left (h u) (abs_nonneg _)

def drift (J : Type) [Fintype J] (a : ℕ) := (Fintype.card J:ℝ) * (M.excess / 2^a)

theorem length (f : A →+ ℝ) (x : (J → Row B) → A) (R : ℝ)
    (h : ∀ u, |f (x u)| ≤ exp (R + boost z u)) {a : ℕ}
    (hc : ∀ j, 1 ≤ c j) (hs : ∀ j, (c j:ℝ)*2^a ≤ exp z) (v : J → Row B) :
    |f (M.tensor c x v)| ≤ exp (R + (boost z v + M.drift J a)) := by
  refine (M.expansion c z f x R h v).trans ?_
  rw [exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  refine (Finset.prod_le_prod₀ (fun j _ => ?_) (fun j _ =>
    M.size_le (hc j) (hs j) (v j))).trans_eq ?_
  · unfold size
    positivity
  · rw [← exp_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
    rfl

end Goldbach.Arithmetic.Mixer
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal
open OAI.NumberTheory.Beal.ProbeCalculus.SectorTap
open NumberField Real Finset
open scoped Classical BigOperators

variable {K I X : Type} [Field K] [NumberField K] [Fintype I]
variable (b : Module.Basis I ℤ (𝓞 K))

def coord (i : I) : 𝓞 K →+ ℝ where
  toFun x := b.equivFun x i
  map_zero' := by simp
  map_add' x y := by simp

def quotient (P : ℕ) (x : 𝓞 K) :=
  b.equivFun.symm fun i => ⌊coord b i x / P⌋

def rem (P : ℕ) (x : 𝓞 K) := x - P • quotient b P x

def reveal (P : ℕ) (x z : 𝓞 K) := quotient b P x + z

theorem reconstruct (P : ℕ) (x z : 𝓞 K) :
    rem b P x + P • reveal b P x z = x + P • z := by
  rw [rem,reveal,smul_add]
  abel

theorem q_coord (P : ℕ) (x : 𝓞 K) (i : I) :
    coord b i (quotient b P x) = ⌊coord b i x / P⌋ := by
  change (b.equivFun (quotient b P x) i : ℝ) = _
  rw [quotient,b.equivFun.apply_symm_apply]

theorem in_prefix {P : ℕ} (hp : 0 < P) (x : 𝓞 K) (i : I) :
    coord b i (rem b P x) ∈ Set.Ico (0:ℝ) P := by
  have h : (0:ℝ) < P := by exact_mod_cast hp
  rw [rem,map_sub,map_nsmul,q_coord,nsmul_eq_mul]
  constructor
  · exact sub_nonneg.mpr ((le_div_iff₀' h).mp (Int.floor_le _))
  · have e := (div_lt_iff₀' h).mp (Int.lt_floor_add_one (coord b i x / P))
    linarith only [e]

theorem residue {P : ℕ} (hp : 0 < P) {x y : 𝓞 K} (h : ∃ z, x-y = P • z) :
    rem b P x = rem b P y := by
  obtain ⟨z,hz⟩ := h
  have he : rem b P x - rem b P y = P • (z - quotient b P x + quotient b P y) := by
    rw [rem,rem,smul_add,smul_sub,← hz]
    abel
  apply b.equivFun.injective
  funext i
  have e := congrArg (fun u => b.equivFun u i) he
  simp only [map_sub,map_nsmul,Pi.sub_apply,Pi.smul_apply] at e
  rw [nsmul_eq_mul] at e
  have hx := in_prefix b hp x i
  have hy := in_prefix b hp y i
  change (b.equivFun (rem b P x) i : ℝ) ∈ Set.Ico (0:ℝ) P at hx
  change (b.equivFun (rem b P y) i : ℝ) ∈ Set.Ico (0:ℝ) P at hy
  have tx : b.equivFun (rem b P x) i ∈ Set.Ico (0:ℤ) P := by
    exact ⟨by exact_mod_cast hx.1,by exact_mod_cast hx.2⟩
  have ty : b.equivFun (rem b P y) i ∈ Set.Ico (0:ℤ) P := by
    exact ⟨by exact_mod_cast hy.1,by exact_mod_cast hy.2⟩
  have aux (u v k : ℤ) (hu : u ∈ Set.Ico (0:ℤ) P) (hv : v ∈ Set.Ico (0:ℤ) P)
      (h : u-v = P*k) : u = v := by
    rcases lt_trichotomy k 0 with hk|hk|hk
    · have hz := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) (Int.natCast_nonneg P)
      linarith only [h,hz,hu.1,hv.2]
    · rw [hk,mul_zero] at h
      exact sub_eq_zero.mp h
    · have hz := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) (Int.natCast_nonneg P)
      linarith only [h,hz,hu.2,hv.1]
  exact aux _ _ _ tx ty e

variable {P : ℕ} {R : ℝ}

theorem radius (hp : 0 < P) (hr : log P ≤ R) (x z : 𝓞 K) (i : I)
    (hx : |coord b i x| ≤ exp R) (hz : |coord b i z| ≤ exp (R-log P)) :
    |coord b i (reveal b P x z)| ≤ 3 * exp (R-log P) := by
  have h : (0:ℝ) < P := by exact_mod_cast hp
  have hu : |coord b i x / P| ≤ exp (R-log P) := by
    rw [abs_div,Nat.abs_cast,exp_sub,exp_log h]
    exact div_le_div_of_nonneg_right hx h.le
  have hd := abs_le.mp hu
  have he := one_le_exp_iff.mpr (sub_nonneg.mpr hr)
  rw [reveal,map_add,q_coord]
  have hl := Int.floor_le (coord b i x/P)
  have hh := Int.lt_floor_add_one (coord b i x/P)
  exact abs_le.mpr ⟨by linarith only [hd.1,he,hh,(abs_le.mp hz).1],
    by linarith only [hd.2,he,hl,(abs_le.mp hz).2]⟩

theorem price [Finite X] [Nonempty X] (hp : 0 < P) (hr : log P ≤ R)
    (x z : X → 𝓞 K) (hx : ∀ u i, |coord b i (x u)| ≤ exp R)
    (hz : ∀ u i, |coord b i (z u)| ≤ exp (R-log P)) :
    log (Set.range (fun u => reveal b P (x u) (z u))).ncard ≤
      Fintype.card I * (R - log P + log 7) := by
  let t := exp (R-log P)
  have h := log_range_le (fun u => reveal b P (x u) (z u)) b.equivFun b.equivFun.injective
    (fun _ => -(3*t)) (fun _ => 3*t) (fun u i => abs_le.mp
      (radius b hp hr (x u) (z u) i (hx u i) (hz u i)))
  refine h.trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have ht : 1 ≤ t := one_le_exp_iff.mpr (sub_nonneg.mpr hr)
  rw [Real.log_le_iff_le_exp (by linarith only [ht]),exp_add,exp_log (by norm_num)]
  change 3*t - -(3*t) + 1 ≤ t*7
  linarith only [ht]

end Goldbach.Arithmetic.Terminal
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal
open OAI.NumberTheory.Beal ProbeCalculus Cone SectorTap
open NumberField Real Finset Filter
open scoped Classical BigOperators

variable {K I X E : Type} [Field K] [NumberField K] [Fintype I] [Fintype E]
  [Finite X] [Nonempty X] {P : ℕ} {R : ℝ}
variable (b : Module.Basis I ℤ (𝓞 K))

def vector (P : ℕ) (x z : X → E → 𝓞 K) (u : X) (j : E) :=
  reveal b P (x u j) (z u j)

theorem range_bound (hp : 0 < P) (hr : log P ≤ R)
    (x z : X → E → 𝓞 K) (hx : ∀ u j i, |coord b i (x u j)| ≤ exp R)
    (hz : ∀ u j i, |coord b i (z u j)| ≤ exp (R-log P)) :
    log (Set.range (vector b P x z)).ncard ≤
      Fintype.card E * (Fintype.card I * (R - log P + log 7)) := by
  let t := exp (R-log P)
  let c (y : E → 𝓞 K) (j : E × I) := b.equivFun (y j.1) j.2
  have hc : Function.Injective c := fun _ _ h =>
    funext fun j => b.equivFun.injective (funext fun i => congrFun h (j,i))
  have h := log_range_le (vector b P x z) c hc (fun _ => -(3*t)) (fun _ => 3*t)
    (fun u ji => abs_le.mp (radius b hp hr _ _ ji.2 (hx u ji.1 ji.2) (hz u ji.1 ji.2)))
  refine h.trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have ht : 1 ≤ t := one_le_exp_iff.mpr (sub_nonneg.mpr hr)
  rw [Real.log_le_iff_le_exp (by linarith only [ht]),exp_add,exp_log (by norm_num)]
  change 3*t - -(3*t) + 1 ≤ t*7
  linarith only [ht]

variable {ι : Type} {u : Ultrafilter ι} (L : Series u)
  {A : Env X} {J : Sector} {h t : ℝ}

theorem tap (hp : 0 < P) (hr : log P ≤ R) (ht : t ≤ h)
    (x z : X → E → 𝓞 K) (h₁ : A.Typed J x) (h₂ : A.Typed J z)
    (hx : ∀ u j i, |coord b i (x u j)| ≤ exp R)
    (hz : ∀ u j i, |coord b i (z u j)| ≤ exp (R-log P)) :
    (Read.tap (up h) (fun _ => vector b P x z) : Read L (fun _ => A)).UB
      (Read.tap (up t) (fun _ => vector b P x z))
      (Asymptotic.const u (J.mass*(h-t)*(Fintype.card E *
        (Fintype.card I * (R - log P + log 7))))) := by
  have hv : A.Typed J (vector b P x z) := by
    intro u v he
    funext j
    rw [vector,vector,h₁ he,h₂ he]
  have hu := Read.tap_ub (L := L) (up h) (up t) (.of_forall fun _ => hv)
  simp only [temp_up,max_eq_left (sub_nonneg.mpr ht),Sector.width_const,Asymptotic.mk_const] at hu
  exact hu.weaken (Asymptotic.const_le.mpr (mul_le_mul_of_nonneg_left
    (range_bound b hp hr x z hx hz) (mul_nonneg J.mass_pos.le (sub_nonneg.mpr ht))))

theorem rem_at {W : World L} {y : W.Val (fun _ => 𝓞 K)} {Y : Type}
    {ρ : 𝓞 K → Y} (hp : 0 < P) (hd : ∀ x y, ρ x = ρ y → ∃ z, x-y = P • z)
    (he : W.At (up h) (fun i w => ρ (y i w))) :
    W.At (up h) (fun i w => rem b P (y i w)) := by
  exact he.of_factors (.of_forall fun _ _ _ heq => residue b hp (hd _ _ heq))

theorem joined {W : World L} {x z : W.Val (fun _ => 𝓞 K)}
    (hr : W.At (up h) (fun i w => rem b P (x i w)))
    (hw : W.At (up h) (fun i w => reveal b P (x i w) (z i w))) :
    W.At (up h) (fun i w => x i w + P • z i w) := by
  have ht := hr.map₂ hw (fun _ u v => u + P • v)
  simp_rw [reconstruct] at ht
  exact ht

end Goldbach.Arithmetic.Terminal
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus NumberField Module Width WindowPrice SectorTap Finset Cone Shadow Filter
open Real (log exp)
open Board Mixer
open scoped Classical BigOperators

variable {K X B J : Type} [Field K] [NumberField K] [Fintype B] [Fintype J]
  {b m : ℕ} {I : Sector} {A : Env X}
variable (M : Mixer B) (c : J → ℕ) (β : Basis (K →+* ℂ) ℤ (𝓞 K))
variable (P : (J → Row B) → Pack K b I) (map : ∀ u, X → (P u).X)

def output (v : J → Row B) (x : X) (i : Fin b) : 𝓞 K :=
  M.tensor c (fun u => (P u).out (map u x) i) v

theorem typed (v : J → Row B) (h : ∀ u, A.Local (P u).env (map u)) :
    A.Typed I (output M c P map v) := by
  intro x y he
  funext i
  unfold output
  have eq : (fun u => (P u).out (map u x) i) = fun u => (P u).out (map u y) i :=
    funext fun u => congrFun (((P u).typed.comp (h u)) he) i
  rw [eq]

def gateLoss (C ℓ : ℝ) (m : ℕ) := (2:ℝ)^m*C + ((2:ℝ)^m-1)*(9*C+3*ℓ)+C

variable {S : (J → Row B) → ℕ → Stage K b} {L : (J → Row B) → Leaf K b}
  {C ℓ W z : ℝ} {a : ℕ}

theorem pack_length
    (hs : ∀ u, RangeBound (L u) (S u) β C ℓ)
    (hb : ∀ u, RangeBound.Bounded (L u) C ℓ m (P u))
    (hw : ∀ u, (2:ℝ)^m*(L u).width ≤ W + boost z u)
    (hc : ∀ j, 1 ≤ c j) (hS : ∀ j, (c j:ℝ)*2^a ≤ exp z)
    (v : J → Row B) (x : X) (i : Fin b) (j : K →+* ℂ) :
    |coord β j (output M c P map v x i)| ≤
      exp (W + gateLoss C ℓ m + (boost z v + M.drift J a)) := by
  refine M.length c z (coord β j) _ _ ?_ hc hS v
  intro u
  refine ((hs u).code _ _ (hb u (map u x) i) j).trans (Real.exp_le_exp.mpr ?_)
  rw [span_formula,gateLoss]
  linarith only [hw u]

variable {ι : Type} {U : Ultrafilter ι} (T : Series U) [Finite X] [Nonempty X]

set_option maxHeartbeats 440000 in
theorem charge
    (hs : ∀ u, RangeBound (L u) (S u) β C ℓ)
    (hb : ∀ u, RangeBound.Bounded (L u) C ℓ m (P u))
    (hw : ∀ u, (2:ℝ)^m*(L u).width ≤ W + boost z u)
    (hc : ∀ j, 1 ≤ c j) (hS : ∀ j, (c j:ℝ)*2^a ≤ exp z)
    (v : J → Row B) (h : ∀ u, A.Local (P u).env (map u))
    {p : ℕ} (hp : 0 < p) {t H : ℝ} (ht : t ≤ H)
    (fresh : X → Fin b → 𝓞 K) (hf : A.Typed I fresh)
    (hr : log p ≤ W + gateLoss C ℓ m + (boost z v + M.drift J a))
    (hz : ∀ x i j, |coord β j (fresh x i)| ≤
      exp (W + gateLoss C ℓ m + (boost z v + M.drift J a) - log p)) :
    (Read.tap (up H) (fun _ => vector β p (output M c P map v) fresh) :
      Read T (fun _ => A)).UB
      (Read.tap (up t) (fun _ => vector β p (output M c P map v) fresh))
      (Asymptotic.const U (I.mass*(H-t)*((b:ℝ)*(Fintype.card (K →+* ℂ) *
        (W + gateLoss C ℓ m + (boost z v + M.drift J a) - log p + log 7))))) := by
  simpa only [Fintype.card_fin] using tap β T hp hr ht _ fresh
    (typed M c P map v h) hf (pack_length M c β P map hs hb hw hc hS v) hz

end Goldbach.Arithmetic.Terminal
end

noncomputable section
namespace Goldbach.Arithmetic.Mixer
open Goldbach.Cubic.Period Goldbach.Cubic.Period.Family
open Board Finset Real NumberField
open scoped Classical BigOperators

variable {K B E J : Type} [Field K] [NumberField K] [Fintype B] [Fintype E] [Fintype J]
  (M : Mixer B) (u : E → Band Gal(K/ℚ)) (q : B → E → ℕ)

def debit (m : Bool) (i : Row B) :=
  width (withOrders u (fun e => M.supply (fun b => q b e) m i))

theorem debit_change {z e : ℝ} (hw : ∀ i, src u q i = e*z) (m : Bool) (i : Row B) :
    change (src u q) (M.dst u q) m i = e * gamma z i - M.debit u q m i := by
  have h0 : width (withOrders u (fun _ => 0)) = 0 := by
    simp [Family.width,Band.width,withOrders]
  rcases i with i|i|i
  · change src u q i = e*z - width (withOrders u (fun _ => 0))
    rw [hw i,h0,sub_zero]
  · cases m
    · change -M.dst u q i = e*0 - M.dst u q i
      rw [mul_zero,zero_sub]
    · change 0 = e*0 - width (withOrders u (fun _ => 0))
      rw [mul_zero,h0,sub_zero]
  · cases m
    · change 0 = e*0 - width (withOrders u (fun _ => 0))
      rw [mul_zero,h0,sub_zero]
    · change -src u q i = e*0 - src u q i
      rw [mul_zero,zero_sub]

variable (m : J → Bool)

theorem ledger {z e : ℝ} (hw : ∀ i, src u q i = e*z)
    (W loss : ℝ) (P : ℕ) (v : J → Row B) :
    e * (W+loss+boost z v-log P) - total (fun j => M.debit u q (m j)) v =
      e*(W-log P) + total (fun j => change (src u q) (M.dst u q) (m j)) v + e*loss := by
  simp only [total,M.debit_change u q hw,sum_sub_distrib,← Finset.mul_sum,boost]
  ring

theorem charged_rows {z e : ℝ} (hw : ∀ i, src u q i = e*z)
    (t : B → ℝ) (U d w W loss : ℝ) (P : ℕ) (cost : (J → Row B) → ℝ)
    (h : ∀ v, cost v ≤ e*(W+loss+boost z v-log P)) :
    let x := fun j => roof t (M.notch u q) U (m j)
    let b := e*(W-log P)
    (d+Board.center x-w)*b +
      (𝔼 v, clipped x d w v * (cost v - total (fun j => M.debit u q (m j)) v)) ≤
      Board.bill (src u q) (M.dst u q) t (M.notch u q) b d U m w (e*loss) := by
  intro x b
  refine add_le_add le_rfl (expect_le_expect fun v _ => ?_)
  have hn : 0 ≤ clipped x d w v := sub_nonneg.mpr (le_max_left ..)
  exact mul_le_mul_of_nonneg_left ((sub_le_sub (h v) le_rfl).trans_eq
    (M.ledger u q m hw W loss P v)) hn

end Goldbach.Arithmetic.Mixer
end

/-!
# 把有限商消元送入末次上扫

世界的取值族未必有限。只在有限行映射群上对已经读出的子群
取商。可见性沿商映射的核传递，不要求字面读数逐点相等。
-/
noncomputable section
namespace Goldbach.Arithmetic.Mixer
open Board Finset OAI.NumberTheory.Beal.Jets
open scoped Classical BigOperators

variable {B J A F : Type} [Fintype B] [Fintype J] [DecidableEq J]
  [AddCommGroup A] [AddCommGroup F] (M : Mixer B) (c : J → ℕ)

theorem tensor_map (f : A →+ F) (x : (J → Row B) → A) (a : J → Row B) :
    f (M.tensor c x a) = M.tensor c (f ∘ x) a := by
  simp only [tensor,map_sum,map_zsmul,Function.comp_apply]

theorem terminal_span [Finite A] (H : AddSubgroup A)
    (x : (J → Row B) → A) (a : J → Row B) (k : J) (q : B → ℕ)
    (mix : Bool) {d n : ℕ} (hd : 0 < d) (hi : d ≤ M.supply q mix (a k))
    (hz : ∀ y : A, n • y = 0) (hc : mix = false → (c k).Coprime n)
    (hx : ∀ i, d ≤ q i → ∀ b, b k = .inl i → x b ∈ H)
    (prev : ∀ j, M.before mix (a k) j → M.tensor c x (Function.update a k j) ∈ H) :
    M.tensor c x a ∈ H := by
  let f := QuotientAddGroup.mk' H
  have kill (y : A ⧸ H) : n • y = 0 := by
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective H y
    rw [← map_nsmul,hz,map_zero]
  have hzero (a' : J → Row B) : M.tensor c (fun _ => (0:A)) a' = 0 := by simp [tensor]
  have h := M.terminal_read c f x (fun _ => 0) a k q mix hd hi
    (fun h => cancel_nat (hc h) kill)
    (fun i hj b hb => by rw [map_zero]; exact (QuotientAddGroup.eq_zero_iff _).mpr (hx i hj b hb))
    (fun j hj => by rw [hzero,map_zero]; exact (QuotientAddGroup.eq_zero_iff _).mpr (prev j hj))
  rw [hzero,map_zero] at h
  exact (QuotientAddGroup.eq_zero_iff _).mp h

variable {ι : Type} {u : Ultrafilter ι}
open OAI.NumberTheory.Beal ProbeCalculus Cone
variable {L : Series u} {W : World L} {I : Sector}

def known [Finite A] (W : World L) (Q : Probe L I (fun _ => A)) :
    AddSubgroup (W.Val (fun _ => A)) :=
  AddSubgroup.ofSub {x | W.Has Q x} ⟨0,World.has_zero⟩ fun x hx y hy => by
    change W.Has Q (x + -y)
    rw [← sub_eq_add_neg]
    exact World.Has.sub hx hy

def feed {D : Type} (W : World L) (x : D → W.Val (fun _ => A)) :
    RowMap D A →+ W.Val (fun _ => A) where
  toFun g := fun i w => g (fun z => x z i w)
  map_zero' := rfl
  map_add' _ _ := rfl

def worldTensor (W : World L) (x : (J → Row B) → W.Val (fun _ => A))
    (a : J → Row B) : W.Val (fun _ => A) :=
  fun i w => M.tensor c (fun e => x e i w) a

theorem terminal_has [Finite A] (Q : Probe L I (fun _ => A))
    (x : (J → Row B) → W.Val (fun _ => A)) (a : J → Row B) (k : J) (q : B → ℕ)
    (mix : Bool) {d n : ℕ} (hd : 0 < d) (hi : d ≤ M.supply q mix (a k))
    (hz : ∀ y : A, n • y = 0) (hc : mix = false → (c k).Coprime n)
    (hx : ∀ i, d ≤ q i → ∀ b, b k = .inl i → W.Has Q (x b))
    (prev : ∀ j, M.before mix (a k) j →
      W.Has Q (M.worldTensor c W x (Function.update a k j))) : W.Has Q (M.worldTensor c W x a) := by
  let H := (known W Q).comap (feed W x)
  let _ : Finite (RowMap (J → Row B) A) :=
    Finite.of_injective (fun g : RowMap (J → Row B) A => ⇑g) DFunLike.coe_injective
  have kill (g : RowMap (J → Row B) A) : n • g = 0 := by
    apply AddMonoidHom.ext
    intro z
    change evaluate z (n • g) = 0
    rw [map_nsmul,hz]
  have key (a' : J → Row B) :
      M.tensor c (projection (F := A)) a' ∈ H ↔ W.Has Q (M.worldTensor c W x a') := by
    change W.Has Q (feed W x (M.tensor c projection a')) ↔ _
    have hh : feed W x (M.tensor c (projection (F := A)) a') = M.worldTensor c W x a' := by
      funext i w
      exact M.tensor_map c (evaluate (fun e => x e i w)) projection a'
    rw [hh]
  exact (key a).mp (M.terminal_span c H projection a k q mix hd hi kill hc
    (fun i he b hh => hx i he b hh) (fun j hj => (key _).mpr (prev j hj)))

section
open NumberField OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} {W : World L.series} {P : Prism v.resPrime K}
  {b : Budget v.resPrime} {T : Frame L.series P b}
  {D : Band} {t : ℝ}

def finiteImage (W : World L.series) (n : ℕ) :
    W.Val (fun _ => 𝓞 K) →+ W.Val (fun _ => ModO K n) where
  toFun x i w := modO n (x i w)
  map_zero' := funext fun i => funext fun _ => map_zero (modO n)
  map_add' _ _ := funext fun i => funext fun _ => map_add (modO n) _ _

theorem world_finite (n : ℕ) (x : (J → Row B) → W.Val (fun _ => 𝓞 K))
    (a : J → Row B) :
    finiteImage W n (M.worldTensor c W x a) =
      M.worldTensor c W (finiteImage W n ∘ x) a := by
  funext i w
  exact M.tensor_map c (modO n).toAddMonoidHom (fun e => x e i w) a

theorem finite_lit {Q : BProbe L.series I T.X}
    {x : W.Val (fun _ => 𝓞 K)} (ht : W.Typed I x) (hf : W.At 0 x)
    (hx : W.Supplies (.full I) Q (T.push W x)) :
    W.Has (Q.pull T.lit).raw (finiteImage W (v.resPrime.val ^ b.n) x) :=
  World.supplies_full.mp (Frame.supply_lit ht hf hx)

theorem exact_lit {Q : BProbe L.series I T.X} (hq : Q.Ceil t)
    {x : W.Val (fun _ => 𝓞 K)} (ht : W.Typed I x) (hf : W.At 0 x)
    (ha : W.At (up t) x) :
    W.Has (Q.pull T.lit).raw (finiteImage W (v.resPrime.val ^ b.n) x) :=
  finite_lit ht hf (Frame.supply_exact hq (World.hasTapMod_of_at ht hf ha (by simp)))

set_option maxHeartbeats 520000 in
theorem terminal_frame (x : (J → Row B) → W.Val (fun _ => 𝓞 K))
    (a : J → Row B) (k : J) (q : B → ℕ) (mix : Bool)
    {d : ℕ} (hd : 0 < d) (hi : d ≤ M.supply q mix (a k))
    (hc : mix = false → (c k).Coprime v.resPrime.val)
    (ht : ∀ i, W.Typed I (x i)) (hf : ∀ i, W.At 0 (x i))
    {Q : BProbe L.series I T.X}
    (hx : ∀ i, d ≤ q i → ∀ e, e k = .inl i → W.Supplies (.full I) Q (T.push W (x e)))
    (prev : ∀ j, M.before mix (a k) j →
      W.Has (Q.pull T.lit).raw
        (finiteImage W (v.resPrime.val ^ b.n) (M.worldTensor c W x (Function.update a k j)))) :
    W.Supplies (.full I) Q (T.push W (M.worldTensor c W x a)) := by
  have h : W.Has (Q.pull T.lit).raw
      (finiteImage W (v.resPrime.val ^ b.n) (M.worldTensor c W x a)) := by
    rw [M.world_finite]
    refine M.terminal_has c _ _ a k q mix hd hi (fun z => ModO.smul_self z)
      (fun e => (hc e).pow_right _) (fun i h e he => finite_lit (ht e) (hf e) (hx i h e he)) ?_
    intro j hj
    rw [← M.world_finite]
    exact prev j hj
  exact (World.supplies_full.mpr h).image

variable [IsGalois ℚ K]

set_option maxHeartbeats 620000 in
theorem terminal_jet (x : (J → Row B) → W.Val (fun _ => 𝓞 K))
    (a : J → Row B) (k : J) (q : B → ℕ) (mix : Bool)
    (hr : Ready T) (g : Gal(K/ℚ)) (hb : ∀ i, 2 * q i ≤ b.n)
    (hc : mix = false → (c k).Coprime v.resPrime.val)
    (ht : ∀ i, W.Typed I (x i)) (hf : ∀ i, W.At 0 (x i))
    (hx : ∀ i, 0 < q i → ∀ e, e k = .inl i →
      ∃ t' : ℝ, t ≤ t' ∧ Branches L W g (.full I) D (q i) t' (x e))
    (hs : ∀ j, M.before mix (a k) j → W.Typed I (M.worldTensor c W x (Function.update a k j)))
    (prev : ∀ j, M.before mix (a k) j → W.At (up t) (M.worldTensor c W x (Function.update a k j)))
    (h0 : 0 ≤ t) {F : Strip b} (hF : F.Wants (freq v κ 0) D t)
    (hd : 0 < M.supply q mix (a k)) :
    W.Supplies (.full I)
      (T.jet I (0,Prism.branchEquiv (Prism.atPlace v) g) (M.supply q mix (a k)) F)
      (T.push W (M.worldTensor c W x a)) := by
  refine M.terminal_frame c x a k q mix hd le_rfl hc ht hf ?_ ?_
  · intro i h e he
    obtain ⟨t',hle,hx'⟩ := hx i (hd.trans_le h) e he
    have hF' : F.Wants (freq v κ 0) D t' := ⟨hF.1.mono hle,hF.2⟩
    exact (hx'.supplies hr (Nat.zero_le _) (hb i) hF').mono
      (T.jet_order I (s := (0,_)) (Nat.zero_le _) h (hb i) F)
  · intro j hj
    exact exact_lit (T.ceil_jet _ _ _ hF.1) (hs j hj)
      ((prev j hj).cool (fun _ => by simpa using h0)) (prev j hj)

end
end Goldbach.Arithmetic.Mixer
end

/-!
# 一行整数商的终端净费

鲜字母只用预定阶数的商环。把当前行与鲜字母同时读到目标高度，
从解耦下界扣去整套未冷却读数。基准高度的鲜字母费用精确抵消。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal
open OAI.NumberTheory.Beal ProbeCalculus Cone Jets SectorTap
open NumberField Real Finset Filter
open scoped Classical BigOperators

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
  {K X Y D E : Type} [Field K] [NumberField K] [Finite X] [Nonempty X] [Fintype D]
  {A : Env X} {h t R : ℝ} {P n N : ℕ} [NeZero n] [NeZero N]
  (β : Module.Basis D ℤ (𝓞 K))

theorem fresh_bound (hs : (N:ℝ) ≤ exp (R - log P)) (z : ModO K N) (i : D) :
    |coord β i (ModO.rep β z)| ≤ exp (R-log P) := by
  have hz := ModO.rep_bound β z i
  have ha : coord β i (ModO.rep β z) ∈ Set.Ico (0:ℝ) N := by
    change (β.equivFun (ModO.rep β z) i : ℝ) ∈ Set.Ico (0:ℝ) N
    exact ⟨by exact_mod_cast hz.1,by exact_mod_cast hz.2⟩
  rw [abs_of_nonneg ha.1]
  exact ha.2.le.trans hs

def pay (P : ℕ) (x : X → 𝓞 K) (w : X × ModO K N) :=
  reveal β P (x w.1) (ModO.rep β w.2)

theorem pay_ub (L : Series u) (hp : 0 < P) (hr : log P ≤ R) (ht : t ≤ h)
    (x : X → 𝓞 K) (hty : A.Typed I x) (hx : ∀ u i, |coord β i (x u)| ≤ exp R)
    (hs : (N:ℝ) ≤ exp (R-log P)) :
    (Read.tap (up h) (fun _ => pay β P x) :
      Read L (fun _ => A.prod (Env.atom I (ModO K N)))).UB
      (Read.tap (up t) (fun _ => pay β P x))
      (Asymptotic.const u (I.mass*(h-t)*(Fintype.card D * (R-log P+log 7)))) := by
  have hv : (A.prod (Env.atom I (ModO K N))).Typed I (pay β P x) := by
    intro w w' hw
    have h₁ : x w.1 = x w'.1 := hty (Env.local_fst hw)
    have h₂ : w.2 = w'.2 :=
      (Env.typed_atom (f := id) : (Env.atom I (ModO K N)).Typed I id) (Env.local_snd hw)
    rw [pay,pay,h₁,h₂]
  have hu := Read.tap_ub (L := L) (up h) (up t) (.of_forall fun _ => hv)
  simp only [temp_up,max_eq_left (sub_nonneg.mpr ht),Sector.width_const,Asymptotic.mk_const] at hu
  exact hu.weaken (Asymptotic.const_le.mpr (mul_le_mul_of_nonneg_left
    (price β hp hr (fun w : X × ModO K N => x w.1) (fun w => ModO.rep β w.2)
      (fun w i => hx _ _) (fun w i => fresh_bound β hs _ _))
    (mul_nonneg I.mass_pos.le (sub_nonneg.mpr ht))))

theorem unscale {W : World L} {Q : BProbe L I (fun _ => ModO K n)}
    {x y : W.Val (fun _ => 𝓞 K)} (hc : P.Coprime n) (hq : Q.Ceil h)
    (hx : W.Has Q.raw (fun i w => modO n (x i w)))
    (hy : W.Typed I y) (ha : W.At (up h) (fun i w => x i w + P • y i w)) :
    W.Has Q.raw (fun i w => modO n (y i w)) := by
  let H := Mixer.known W Q.raw
  let z : W.Val (fun _ => ModO K n) := fun i w => modO n (y i w)
  let a : W.Val (fun _ => ModO K n) := fun i w => modO n (x i w)
  have h₁ : W.Has Q.raw (a + P • z) := by
    refine (World.has_tap.mpr ⟨hx.typed.add ((hy.map (fun _ => modO n)).map
      (fun _ v => P • v)),?_⟩).mono hq
    have hh := ha.map (fun _ => modO n)
    simp only [map_add,map_nsmul] at hh
    exact hh
  have hm : P • z ∈ H := by
    have h₂ : W.Has Q.raw (a + P • z - a) := h₁.sub hx
    rw [add_sub_cancel_left] at h₂
    exact h₂
  obtain ⟨b,c,he⟩ := hc.isCoprime
  have hz : n • z = 0 := funext fun i => funext fun w => ModO.smul_self (z i w)
  have h₃ := congrArg (fun i : ℤ => i • z) he
  simp only [add_smul,mul_smul,natCast_zsmul,hz,smul_zero,add_zero,one_smul] at h₃
  change z ∈ H
  exact h₃ ▸ H.zsmul_mem hm b

variable (old : Read L (fun _ => A)) (x : X → 𝓞 K)
  (S : Finset E) (Q : E → BProbe L I (fun _ => ModO K n))

def discount (β : Module.Basis D ℤ (𝓞 K)) (S : Finset E)
    (Q : E → BProbe L I (fun _ => ModO K n)) (N : ℕ) [NeZero N] (t : ℝ) :
    Read L (fun _ => Env.atom I (ModO K N)) :=
  Read.tap (up t) (fun _ => id) ⊔
    S.sup (fun i => (Q i).read (fun _ w => modO n (ModO.rep β w)))

theorem from_residue {ρ : 𝓞 K → Y} (hp : 0 < P)
    (hk : ∀ v w, ρ v = ρ w → ∃ z, v-w = P • z)
    (hr : Read.tap (up h) (fun _ a => ρ (x a)) ≤ old) :
    Read.tap (up h) (fun _ a => rem β P (x a)) ≤ old := by
  refine Read.le_iff.mpr fun W z hz => ?_
  exact World.sees_tap.mpr ⟨hz.assigns,rem_at β L (y := fun i w => x (z i w)) hp hk
    (World.sees_tap.mp (hz.mono hr)).2⟩

theorem modular (hp : 0 < P)
    (hr : Read.tap (up h) (fun _ a => modO P (x a)) ≤ old) :
    Read.tap (up h) (fun _ a => rem β P (x a)) ≤ old := by
  refine from_residue β old x hp ?_ hr
  intro v w he
  have hh := (modO_eq_zero (n := P) (x := v-w)).mp (by rw [map_sub,he,sub_self])
  obtain ⟨z,hz⟩ := hh
  exact ⟨z,by rw [nsmul_eq_mul,hz]⟩

theorem split_read
    (hrem : Read.tap (up h) (fun _ a => rem β P (x a)) ≤ old)
    (hc : P.Coprime n) (hq : ∀ i ∈ S, (Q i).Ceil h)
    (hx : ∀ (W : World L) (z : W.Val (fun _ => X)), W.Sees old z →
      ∀ i ∈ S, W.Has (Q i).raw (fun k w => modO n (x (z k w)))) :
    let U : Read L (fun _ => Env.atom I (ModO K N)) := Read.tap (up t) (fun _ => id)
    let V := old.prod U ⊔ Read.tap (up h) (fun _ => pay β P x)
    (old ⊔ Read.tap (up h) (fun _ => x)).cost + (discount β S Q N t).cost ≤ V.cost := by
  intro U V
  let D' : Read L (fun _ => Env.atom I (ModO K N)) := Read.tap (up h) (fun _ => id)
  have joint (W : World L) (z : W.Val (fun _ => X × ModO K N)) (hz : W.Sees V z) :
      W.Sees old (fun k w => (z k w).1) ∧ W.Sees U (fun k w => (z k w).2) ∧
      W.At (up h) (fun k w => x (z k w).1 + P • ModO.rep β (z k w).2) := by
    obtain ⟨hu,hv⟩ := World.sees_sup.mp hz
    obtain ⟨ha,hb⟩ := World.sees_prod.mp hu
    exact ⟨ha,hb,joined β L (x := fun i w => x (z i w).1)
      (z := fun i w => ModO.rep β (z i w).2) (World.sees_tap.mp (ha.mono hrem)).2
      (World.sees_tap.mp hv).2⟩
  refine Read.cost_decouple ?_ D' ?_
  · refine Read.le_iff.mpr fun W z hz => ?_
    obtain ⟨ha,hb,hd⟩ := joint W z hz
    refine World.sees_right.mpr ⟨hz.assigns,World.sees_sup.mpr ⟨hb,
      World.sees_finset_sup.mpr ⟨hb.assigns,?_⟩⟩⟩
    intro i hi
    refine BProbe.sees_read.mpr ⟨hb.assigns,?_⟩
    exact unscale (x := fun k w => x (z k w).1) (y := fun k w => ModO.rep β (z k w).2)
      hc (hq i hi) (hx _ _ ha i hi) ((World.assigns_atom.mp hb.assigns).1.map
        (fun _ => ModO.rep β)) hd
  · refine Read.le_iff.mpr fun W z hz => ?_
    obtain ⟨hv,hu⟩ := World.sees_sup.mp hz
    obtain ⟨ha,_,hd⟩ := joint W z hv
    have hh := (World.sees_tap.mp (World.sees_right.mp hu).2).2
    refine World.sees_left.mpr ⟨hz.assigns,World.sees_sup.mpr ⟨ha,
      World.sees_tap.mpr ⟨ha.assigns,?_⟩⟩⟩
    exact (hd.map₂ hh (fun _ a y => a - P • ModO.rep β y)).congr
      (.of_forall fun _ => funext fun _ => add_sub_cancel_right _ _)

set_option maxHeartbeats 540000 in
theorem refund (hp : 0 < P) (hr : log P ≤ R) (ht : t ≤ h)
    (hty : A.Typed I x) (hsize : ∀ u i, |coord β i (x u)| ≤ exp R)
    (hs : (N:ℝ) ≤ exp (R-log P))
    (hlow : Read.tap (up t) (fun _ => x) ≤ old)
    (hrem : Read.tap (up h) (fun _ a => rem β P (x a)) ≤ old)
    (hc : P.Coprime n) (hq : ∀ i ∈ S, (Q i).Ceil h)
    (hx : ∀ (W : World L) (z : W.Val (fun _ => X)), W.Sees old z →
      ∀ i ∈ S, W.Has (Q i).raw (fun k w => modO n (x (z k w)))) :
    let U : Read L (fun _ => Env.atom I (ModO K N)) := Read.tap (up t) (fun _ => id)
    (old ⊔ Read.tap (up h) (fun _ => x)).cost + (discount β S Q N t).cost ≤
      old.cost + U.cost +
        Asymptotic.const u (I.mass*(h-t)*(Fintype.card D * (R-log P+log 7))) := by
  intro U
  refine (split_read β old x S Q (t := t) hrem hc hq hx (N := N)).trans ?_
  have below : Read.tap (up t) (fun _ => pay β P x) ≤ old.prod U := by
    refine Read.le_iff.mpr fun W z hz => ?_
    obtain ⟨ha,hb⟩ := World.sees_prod.mp hz
    exact World.sees_tap.mpr ⟨hz.assigns, (World.sees_tap.mp (ha.mono hlow)).2.map₂
      (World.sees_tap.mp hb).2 (fun _ a y => reveal β P a (ModO.rep β y))⟩
  have hu := ((pay_ub β L hp hr ht x hty hsize hs).sup_left (old.prod U)).cost
  rw [sup_eq_left.mpr below,Read.prod_cost] at hu
  exact hu

end Goldbach.Arithmetic.Terminal
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal
open OAI.NumberTheory.Beal ProbeCalculus Cone Jets
open NumberField Real Finset Filter
open scoped Classical BigOperators

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
  {K X D E : Type} [Field K] [NumberField K] [Finite X] [Nonempty X] [Fintype D]
  {A : Env X} {h t H R κ : ℝ} {P r : ℕ}
  (β : Module.Basis D ℤ (𝓞 K)) (old : Read L (fun _ => A)) (x : X → 𝓞 K)
  {p : Nat.Primes} {b : Budget p} {F : Prism p K} (T : Frame L F b)
  {B : Band} (C : Chart b κ B H) (S : Finset E) (σ : E → (K →+* ℂ_[p]))
  (V : E → Band) (q : E → ℕ)

def slots (I : Sector) (h : ℝ) (i : E) :=
  (T.slotted C σ V q (fun _ => h) I i).pull T.lit

def gain (S : Finset E) (V : E → Band) (q : E → ℕ) := ∑ i ∈ S, (q i:ℝ) * (V i).len

variable (hu : ‖(discr K : ℂ_[p])‖ = 1) (hr : 1 ≤ r) (hb : 2*r ≤ b.n)
  (hq : ∀ i ∈ S, q i ≤ r) (hs : ∀ i ∈ S, V i ≤ B)
  (ha : (S : Set E).Pairwise fun i k => σ i = σ k →
    Disjoint (V i : Set ℝ) (V k : Set ℝ))

include hu hr hb hq hs ha in
theorem deduct (ht : 0 ≤ t) (hh : t ≤ h) (hH : h ≤ H) :
    let U : Read L (fun _ => Env.atom I (ModO K (p.val ^ r))) := Read.tap (up t) (fun _ => id)
    (discount β S (slots T C σ V q I h) (p.val ^ r) t).cost =
      U.cost + Asymptotic.const u (I.mass*(h-t)*gain S V q) := by
  intro U
  have e := T.tile_joint C σ V q (fun _ => h) (I := I) hu hr hb hq hs
    (fun _ _ => ⟨ht.trans hh,hH⟩) ha ht (ModO.rep β) (ModO.modO_rep β)
  dsimp only at e
  refine e.trans ?_
  refine congrArg (fun t => U.cost + Asymptotic.const u t) ?_
  rw [gain,Finset.mul_sum,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [max_eq_left (sub_nonneg.mpr hh)]
  ring

set_option maxHeartbeats 650000 in
include hu hr hb hq hs ha in
theorem row (ht : 0 ≤ t) (hh : t ≤ h) (hH : h ≤ H)
    (hp : 0 < P) (hc : P.Coprime p.val) (hR : log P ≤ R)
    (hty : A.Typed I x) (hsize : ∀ u i, |coord β i (x u)| ≤ exp R)
    (hz : ((p.val^r:ℕ):ℝ) ≤ exp (R-log P))
    (hlow : Read.tap (up t) (fun _ => x) ≤ old)
    (hrem : Read.tap (up h) (fun _ a => modO P (x a)) ≤ old)
    (hx : ∀ (W : World L) (z : W.Val (fun _ => X)), W.Sees old z →
      ∀ i ∈ S, W.Has (slots T C σ V q I h i).raw (fun k w => modO _ (x (z k w)))) :
    (old ⊔ Read.tap (up h) (fun _ => x)).cost ≤
      old.cost + Asymptotic.const u
        (I.mass*(h-t)*(Fintype.card D*(R-log P+log 7) - gain S V q)) := by
  have he (i : E) (_ : i ∈ S) : (slots T C σ V q I h i).Ceil h :=
    (T.ceil_jet I _ _ (C.wants (D := V i) (ht.trans hh)).1).pull (ht.trans hh) _
  have hq' := refund β old x S _ hp hR hh hty hsize hz hlow
    (modular β old x hp hrem) (hc.pow_right _) he hx
  have hg := deduct β T C S σ V q (I := I) hu hr hb hq hs ha ht hh hH
  dsimp only at hq' hg
  let U : Read L (fun _ => Env.atom I (ModO K (p.val ^ r))) := Read.tap (up t) (fun _ => id)
  rw [hg,← add_assoc,add_right_comm _ U.cost,add_right_comm old.cost U.cost] at hq'
  rw [mul_sub,map_sub,← add_sub_assoc,le_sub_iff_add_le]
  exact le_of_add_le_add_right hq'

end Goldbach.Arithmetic.Terminal
end


/-!
# 同一标签的终端带族只收一次费用

每个实际小片取原带、层、格为下标。标签不同的小片允许重叠。
输入仍按中间的公共细分取读数，计费则恢复每个原带的对数宽度。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Pieces
open Goldbach.Cubic Goldbach.Cubic.Period.Family OAI.NumberTheory.Beal Jets
open Finset NumberField
open scoped Classical BigOperators

variable {G E D : Type} [Fintype E] [Fintype D] {p : Nat.Primes} {N : ℕ}
  (u : E → Period.Band G) (A : Mesh p N D) (q : E → ℕ) {κ : ℝ}

abbrev Index (E D : Type) (N : ℕ) := E × Fin N × D

def face (i : Index E D N) := A.slab i.2.1 i.2.2

def live : Finset (Index E D N) :=
  univ.filter fun i => (face A i).lo ∈ Set.Ico (u i.1).lo (u i.1).hi ∧ 0 < q i.1

def window (hk : 0 < κ) (i : Index E D N) := (face A i).scale κ hk

def grade (q : E → ℕ) (i : Index E D N) := q i.1

def tag (i : Index E D N) := (u i.1).tag

theorem mem (i : Index E D N) : i ∈ live u A q ↔
    (face A i).lo ∈ Set.Ico (u i.1).lo (u i.1).hi ∧ 0 < q i.1 := by
  simp [live]

theorem all_cells (h : onMesh u A) (i : Index E D N) :
    cell u (face A i) := fun j => h.2.2 j i.2.1 i.2.2

theorem unique (hd : Period.Arch.DisjointTags u) {i j : E} {x : ℝ}
    (hi : x ∈ Set.Ico (u i).lo (u i).hi) (hj : x ∈ Set.Ico (u j).lo (u j).hi)
    (he : (u i).tag = (u j).tag) : i = j := by
  by_contra hn
  rcases hd i j hn he with h|h
  · exact (h.trans hj.1).not_gt hi.2
  · exact (h.trans hi.1).not_gt hj.2

theorem value (hd : Period.Arch.DisjointTags u) (i : Index E D N)
    (hi : i ∈ live u A q) (a : E → ℕ) :
    counts u a (tag u i) (face A i).lo = a i.1 := by
  have hm := ((mem u A q i).mp hi).1
  rw [counts,sum_eq_single_of_mem i.1 (mem_univ _)]
  · simp [tag,hm]
  · intro j _ hn
    split_ifs with he ht
    · exact (hn (unique u hd ht hm he)).elim
    all_goals rfl

theorem apart {Y : Type} (hd : Period.Arch.DisjointTags u)
    (f : G → Y) (hf : Function.Injective f) (hk : 0 < κ) :
    (live u A q : Set (Index E D N)).Pairwise fun i j => f (tag u i) = f (tag u j) →
      Disjoint (window A hk i : Set ℝ) (window A hk j : Set ℝ) := by
  intro i hi j hj hn he
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  have h₁ : x / κ ∈ face A i := (Band.mem_scale _ _ hk).mp hx
  have h₂ : x / κ ∈ face A j := (Band.mem_scale _ _ hk).mp hy
  by_cases h : i.2 = j.2
  · have e : face A i = face A j := by simp only [face,h]
    have hi' := ((mem u A q i).mp hi).1
    rw [e] at hi'
    exact hn (Prod.ext (unique u hd hi' ((mem u A q j).mp hj).1 (hf he)) h)
  · exact Set.disjoint_left.mp (A.slabs_sep _ _ h) h₁ h₂

theorem within {B : Band} (hk : 0 < κ) (hm : onMesh u A)
    (hr : ∀ i, ∀ y ∈ Set.Ico (u i).lo (u i).hi, κ*y ∈ B) :
    ∀ i ∈ live u A q, window A hk i ≤ B := by
  intro i hi x hx
  have he := (all_cells u A hm i i.1 _ ((Band.mem_scale _ _ hk).mp hx)).mpr
    ((mem u A q i).mp hi).1
  have hy := hr i.1 _ he
  rw [mul_div_cancel₀ _ hk.ne'] at hy
  exact hy

theorem recover (hk : 0 < κ) (ha : onMesh u A) :
    gain (live u A q) (window A hk) (grade q) = width (withOrders u q) := by
  unfold onMesh at ha
  rw [gain,live,sum_filter,Fintype.sum_prod_type,Period.Family.width]
  refine sum_congr rfl fun i _ => ?_
  change _ = (q i:ℝ)*Real.log ((u i).hi/(u i).lo)
  rw [Fintype.sum_prod_type,← ha.length i (u i).ordered,Finset.mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun d _ => ?_
  simp only [face,window,grade,Band.len_scale,Mesh.slab_len,Mesh.active]
  by_cases h : 0 < q i
  · simp [h,mul_ite]
  · simp [show q i = 0 by omega]

end Goldbach.Arithmetic.Terminal.Pieces
end

noncomputable section
namespace Goldbach.Arithmetic.Mixer
open Board Finset
open scoped Classical BigOperators

variable {B : Type} [Fintype B] (M : Mixer B)

theorem supply_le {r : ℕ} {q : B → ℕ} (h : ∀ i, q i ≤ r) (m : Bool) (j : Row B) :
    M.supply q m j ≤ r := by
  have hz : ∑ i, (M.supply q m i - r) = 0 := by
    refine (M.ascending q m (fun a => a-r) (Nat.zero_sub _)).trans ?_
    exact sum_eq_zero fun i _ => Nat.sub_eq_zero_of_le (h i)
  have he := single_le_sum (f := fun i => M.supply q m i - r)
    (fun _ _ => Nat.zero_le _) (mem_univ j)
  rw [hz] at he
  omega

end Goldbach.Arithmetic.Mixer
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal
open Goldbach.Cubic Goldbach.Cubic.Period.Family OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone Jets
open NumberField Finset Board Pieces
open scoped Classical BigOperators

variable {B D E J X K : Type} [Field K] [NumberField K] [Fintype B] [Fintype J]
  [DecidableEq J] [Fintype E] [Fintype D] [Finite X] [Nonempty X] {N r : ℕ}
  (M : Mixer B) (c : J → ℕ) (m : J → Bool) (q : J × E → B → ℕ)
  (x : (J → Row B) → X → 𝓞 K) (a : J → Row B) {A : Env X} {I : Sector}

def initial (q : J × E → B → ℕ) (a : J → Row B) (i : J × E) : ℕ :=
  (a i.1).elim (q i) (fun _ => 0)

def finalOrder (i : J × E) := M.supply (q i) (m i.1) (a i.1)

def signal (y : X) := M.tensor c (fun b => x b y) a

theorem signal_typed (ht : ∀ i, A.Typed I (x i)) :
    A.Typed I (signal M c x a) := by
  intro y z he
  exact congrArg (fun v => M.tensor c v a) (funext fun b => ht b he)

variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}

theorem signal_eval (z : W.Val (fun _ => X)) :
    M.worldTensor c W (fun j => fun i w => x j (z i w)) a =
      fun i w => signal M c x a (z i w) := by
  rfl

variable [IsGalois ℚ K] (u : J × E → Period.Band Gal(K/ℚ))
  (F : Mesh v.resPrime N D) (old : Read L.series (fun _ => A))
  {P : Prism v.resPrime K} {b : Budget v.resPrime} (T : Frame L.series P b)
  {U : Band} {h H : ℝ} (C : Chart b κ U H)

def branch (v : FinPlace K) (u : J × E → Period.Band Gal(K/ℚ))
    (i : Index (J × E) D N) := Prism.branchEquiv (Prism.atPlace v) (tag u i)

def allSlots (hk : 0 < κ) (I : Sector) (h : ℝ) :=
  slots T C (branch (D := D) (N := N) v u) (window F hk) (grade (finalOrder M m q a)) I h

theorem supply_bound (hr : ∀ e j, q e j ≤ r) (i : Index (J × E) D N) :
    grade (finalOrder M m q a) i ≤ r := M.supply_le (hr i.1) _ _

theorem slots_apart (hk : 0 < κ) (hd : Period.Arch.DisjointTags u) :
    (live u F (finalOrder M m q a) : Set (Index (J × E) D N)).Pairwise fun i j =>
      branch v u i = branch v u j →
      Disjoint (window F hk i : Set ℝ) (window F hk j : Set ℝ) :=
  apart u F _ hd _ (Prism.branchEquiv (Prism.atPlace v)).injective hk

set_option maxHeartbeats 880000 in
theorem joint (ht : ∀ i, A.Typed I (x i)) (hr : Ready T)
    (hm : onMesh u F) (hd : Period.Arch.DisjointTags u)
    (hc : ∀ j, m j = false → (c j).Coprime v.resPrime.val)
    (hb : ∀ e i, 2*q e i ≤ b.n) (h0 : 0 ≤ h) (hH : h ≤ H)
    (hx : ∀ (W : World L.series) (z : W.Val (fun _ => X)), W.Sees old z →
      ∀ i, markedOn u (initial q i) L W (.full I) hr.pos H (fun d w => x i (z d w)))
    (prev : ∀ k j, M.before (m k) (a k) j →
      Read.tap (up h) (fun _ => signal M c x (Function.update a k j)) ≤ old) :
    ∀ (W : World L.series) (z : W.Val (fun _ => X)), W.Sees old z →
      ∀ i ∈ live u F (finalOrder M m q a), W.Has (allSlots M m q a u F T C hr.pos I h i).raw
        (fun d w => modO _ (signal M c x a (z d w))) := by
  intro W z hz i hi
  let k := i.1.1
  let y (e : J → Row B) : W.Val (fun _ => 𝓞 K) := fun d w => x e (z d w)
  have hval : ∀ e, M.worldTensor c W y e = fun d w => signal M c x e (z d w) :=
    fun e => signal_eval M c x e z
  have typ (e) : W.Typed I (M.worldTensor c W y e) := by
    rw [hval]
    exact hz.assigns.typed (.of_forall fun _ => signal_typed M c x e ht)
  have now : W.At 0 (M.worldTensor c W y a) := by
    rw [hval]
    exact hz.assigns.zero.map (fun _ => signal M c x a)
  let s := window F hr.pos i
  have hv : (C.rect s h).Wants (freq v κ 0) s h := by
    rw [freq_zero]
    exact C.wants h0
  have input (j : B) (_ : 0 < q i.1 j) (e : J → Row B) (he : e k = .inl j) :
      ∃ t' : ℝ, h ≤ t' ∧ Branches L W (tag u i) (.full I) s (q i.1 j) t' (y e) := by
    refine ⟨H,hH,?_⟩
    have hh := hx W z hz e (tag u i) (face F i) (all_cells u F hm i)
    rw [Pieces.value u F _ hd i hi (initial q e)] at hh
    have heq : initial q e i.1 = q i.1 j := by
      change (e k).elim _ _ = _
      rw [he]
      rfl
    rw [heq] at hh
    exact hh
  have hh := M.terminal_jet c y a k (q i.1) (m k) hr (tag u i) (hb i.1) (hc k)
    (fun e => hz.assigns.typed (.of_forall fun _ => ht e))
    (fun e => hz.assigns.zero.map (fun _ => x e)) input
    (fun _ _ => typ _) (fun j hj => by
      rw [hval]
      exact (World.sees_tap.mp (hz.mono (prev k j hj))).2)
    h0 hv ((Pieces.mem u F _ i).mp hi).2
  have out := Mixer.finite_lit (typ a) now hh
  rw [hval] at out
  exact out

variable {p₀ : ℕ} {t R : ℝ} {Y : Type} [Fintype Y] (β : Module.Basis Y ℤ (𝓞 K))

set_option maxHeartbeats 1100000 in
include C in
theorem spend (ht : ∀ i, A.Typed I (x i)) (hr : Ready T)
    (hm : onMesh u F) (hd : Period.Arch.DisjointTags u)
    (hu : ‖(discr K : ℂ_[v.resPrime])‖ = 1)
    (hw : ∀ i, ∀ y ∈ Set.Ico (u i).lo (u i).hi, κ*y ∈ U)
    (hc : ∀ j, m j = false → (c j).Coprime v.resPrime.val)
    (hr₁ : 1 ≤ r) (hb : 2*r ≤ b.n) (hq : ∀ e i, q e i ≤ r)
    (h0 : 0 ≤ t) (hh : t ≤ h) (hH : h ≤ H)
    (hp : 0 < p₀) (hcop : p₀.Coprime v.resPrime.val) (hR : Real.log p₀ ≤ R)
    (hsize : ∀ z i, |coord β i (signal M c x a z)| ≤ Real.exp R)
    (hz : ((v.resPrime.val^r:ℕ):ℝ) ≤ Real.exp (R-Real.log p₀))
    (hlow : Read.tap (up t) (fun _ => signal M c x a) ≤ old)
    (hrem : Read.tap (up h) (fun _ z => modO p₀ (signal M c x a z)) ≤ old)
    (hx : ∀ (W : World L.series) (z : W.Val (fun _ => X)), W.Sees old z →
      ∀ i, markedOn u (initial q i) L W (.full I) hr.pos H (fun d w => x i (z d w)))
    (prev : ∀ k j, M.before (m k) (a k) j →
      Read.tap (up h) (fun _ => signal M c x (Function.update a k j)) ≤ old) :
    (old ⊔ Read.tap (up h) (fun _ => signal M c x a)).cost ≤
      old.cost + Asymptotic.const L.U
        (I.mass*(h-t)*(Fintype.card Y*(R-Real.log p₀+Real.log 7) -
          width (withOrders u (finalOrder M m q a)))) := by
  have hj := joint M c m q x a u F old T C ht hr hm hd hc
    (fun e i => (Nat.mul_le_mul_left 2 (hq e i)).trans hb) (h0.trans hh) hH hx prev
  have he := row β old (signal M c x a) T C (live u F (finalOrder M m q a))
    (branch v u) (window F hr.pos) (grade (finalOrder M m q a)) hu hr₁ hb
    (fun i _ => supply_bound M m q a hq i) (within u F _ hr.pos hm hw)
    (slots_apart M m q a u F hr.pos hd) h0 hh hH hp hcop hR
    (signal_typed M c x a ht) hsize hz hlow hrem hj
  rw [recover u F _ hr.pos hm] at he
  exact he

end Goldbach.Arithmetic.Terminal
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal
open OAI.NumberTheory.Beal ProbeCalculus Cone Finset
open scoped Classical BigOperators

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {X Y E : Type} [Finite X] [Nonempty X] {A : Env X}
  (base : Read L (fun _ => A)) (top : E → Read L (fun _ => A))
  (rank : E → ℤ) (fee : E → ℝ)

theorem read_all [Fintype E]
    (step : ∀ (old : Read L (fun _ => A)), base ≤ old →
      ∀ i, (∀ j, rank i < rank j → top j ≤ old) →
        (old ⊔ top i).cost ≤ old.cost + Asymptotic.const u (fee i)) :
    (base ⊔ univ.sup top).cost ≤ base.cost + Asymptotic.const u (∑ i, fee i) := by
  classical
  suffices go : ∀ (s : Finset E) (old : Read L (fun _ => A)), base ≤ old →
      (∀ i, i ∉ s → top i ≤ old) →
      (old ⊔ s.sup top).cost ≤ old.cost + Asymptotic.const u (∑ i ∈ s, fee i) from
    go univ base le_rfl (by simp)
  intro s
  induction s using Finset.strongInductionOn
  rename_i s ih
  intro old ho he
  rcases s.eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨i,hi,hm⟩ := s.exists_max_image rank h
  have hl := step old ho i (fun j hj => he j (fun hh => (hm j hh).not_gt hj))
  have hu := ih (s.erase i) (erase_ssubset hi) (old ⊔ top i) (ho.trans le_sup_left)
    (fun j hj => by
      by_cases hj' : j = i
      · subst j
        exact le_sup_right
      · exact (he j fun hm => hj (mem_erase.mpr ⟨hj',hm⟩)).trans le_sup_left)
  rw [← insert_erase hi,sup_insert,← sup_assoc,sum_insert (notMem_erase _ _),
    map_add,← add_assoc]
  exact hu.trans (add_le_add hl le_rfl)

theorem lower_tap {R : Read L (fun _ => A)} {x : X → Y} {t h : ℝ}
    (he : t ≤ h) (hh : Read.tap (up h) (fun _ => x) ≤ R) :
    Read.tap (up t) (fun _ => x) ≤ R := by
  refine Read.le_iff.mpr fun W z hz => ?_
  exact World.sees_tap.mpr ⟨hz.assigns,(World.sees_tap.mp (hz.mono hh)).2.cool
    (fun _ => by simpa using he)⟩

theorem coordinate {R : Read L (fun _ => A)} {x : X → E → Y} {h : ℝ}
    (hh : Read.tap (up h) (fun _ => x) ≤ R) (i : E) :
    Read.tap (up h) (fun _ y => x y i) ≤ R := by
  refine Read.le_iff.mpr fun W z hz => ?_
  exact World.sees_tap.mpr ⟨hz.assigns,(World.sees_tap.mp (hz.mono hh)).2.map
    (fun _ y => y i)⟩

theorem vector_read [Finite E] {R : Read L (fun _ => A)} {x : X → E → Y} {h : ℝ}
    (hh : ∀ i, Read.tap (up h) (fun _ y => x y i) ≤ R) :
    Read.tap (up h) (fun _ => x) ≤ R := by
  refine Read.le_iff.mpr fun W z hz => ?_
  exact World.sees_tap.mpr ⟨hz.assigns,World.at_pi.mpr
    (fun i => (World.sees_tap.mp (hz.mono (hh i))).2)⟩

end Goldbach.Arithmetic.Terminal
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal
open Goldbach.Cubic Goldbach.Cubic.Period.Family OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone Jets
open NumberField Finset Board
open scoped Classical BigOperators
open Real (log exp)

variable {B E J X Y K : Type} [Field K] [NumberField K] [Fintype B] [Fintype J]
  [DecidableEq J] [Fintype E] [Fintype Y] [Finite X] [Nonempty X]
  {k r P : ℕ} (M : Mixer B) (c : J → ℕ) (m : J → Bool) (q : J × E → B → ℕ)
  (x : (J → Row B) → X → Fin k → 𝓞 K) {A : Env X} {I : Sector}
  (u : J × E → Period.Band Gal(K/ℚ)) (β : Module.Basis Y ℤ (𝓞 K))
  (H t : ℝ) (h R : (J → Row B) → ℝ)

def transformed (a : J → Row B) (z : X) (i : Fin k) :=
  signal M c (fun j y => x j y i) a z

def quote (P : ℕ) (e : ℝ) (a : J → Row B) :=
  (h a - t)*(e*(R a - log P + log 7) - width (withOrders u (finalOrder M m q a)))

variable {ι : Type} {w : Ultrafilter ι} {L : Series w} (base : Read L (fun _ => A))

def tops (base : Read L (fun _ => A)) :=
  base ⊔ univ.sup (fun a => Read.tap (up (h a)) (fun _ => transformed M c x a))

theorem floor_signal (a : J → Row B)
    (lo : ∀ j, Read.tap (up t) (fun _ => x j) ≤ base) (i : Fin k) :
    Read.tap (up t) (fun _ z => transformed M c x a z i) ≤ base := by
  refine Read.le_iff.mpr fun W z hz => ?_
  have h₁ : W.At (up t) (fun d v j => x j (z d v) i) :=
    World.at_pi.mpr fun j => (World.sees_tap.mp (hz.mono (coordinate (lo j) i))).2
  exact World.sees_tap.mpr ⟨hz.assigns,h₁.map (fun _ y => M.tensor c y a)⟩

theorem residue_signal (a : J → Row B)
    (hi : ∀ j, Read.tap (up H) (fun _ y i => modO P (x j y i)) ≤ base) (i : Fin k) :
    Read.tap (up H) (fun _ z => modO P (transformed M c x a z i)) ≤ base := by
  refine Read.le_iff.mpr fun W z hz => ?_
  have h₁ : W.At (up H) (fun d v j => modO P (x j (z d v) i)) :=
    World.at_pi.mpr fun j => (World.sees_tap.mp (hz.mono (coordinate (hi j) i))).2
  refine World.sees_tap.mpr ⟨hz.assigns,(h₁.map (fun _ y => M.tensor c y a)).congr ?_⟩
  exact .of_forall fun d => funext fun v =>
    (M.tensor_map c (modO P).toAddMonoidHom (fun j => x j (z d v) i) a).symm

variable [IsGalois ℚ K] {v : FinPlace K} {κ : ℝ}
  (Mdl : ScaledModel v κ) (R₀ : Read Mdl.series (fun _ => A))

set_option maxHeartbeats 1650000 in
theorem sweep (H₀ : ℝ) (U : Band) (hk : 0 < κ) (ht : ∀ j, A.Typed I (x j))
    (hd : Period.Arch.DisjointTags u)
    (hu : ‖(discr K : ℂ_[v.resPrime])‖ = 1)
    (hw : ∀ i, Set.Ico (u i).lo (u i).hi ⊆ (U : Set ℝ))
    (hs : U.hi ≤ v.resPrime.val * U.lo)
    (hc : ∀ j, m j = false → (c j).Coprime v.resPrime.val)
    (hr : 1 ≤ r) (hq : ∀ e i, q e i ≤ r)
    (h0 : 0 ≤ t) (hh : ∀ a, t ≤ h a) (hH : ∀ a, h a ≤ H)
    (hT : 0 ≤ H) (hpaid : ∀ a, h a ≤ H₀)
    (ho : ∀ a k j, M.before (m k) (a k) j → h a ≤ h (Function.update a k j))
    (hp : 0 < P) (hcop : P.Coprime v.resPrime.val) (hR : ∀ a, log P ≤ R a)
    (hsize : ∀ a z i j, |coord β j (transformed M c x a z i)| ≤ exp (R a))
    (hz : ∀ a, ((v.resPrime.val^r:ℕ):ℝ) ≤ exp (R a-log P))
    (hlow : ∀ a, Read.tap (up t) (fun _ => x a) ≤ R₀)
    (hrem : ∀ a, Read.tap (up H₀) (fun _ y i => modO P (x a y i)) ≤ R₀)
    (hx : ∀ (W : World Mdl.series) (z : W.Val (fun _ => X)), W.Sees R₀ z →
      ∀ a i, markedOn u (initial q a) Mdl W (.full I) hk H (fun d w => x a (z d w) i)) :
    (tops M c x h R₀).cost ≤ R₀.cost + Asymptotic.const Mdl.U
      (k*I.mass * ∑ a, quote M m q u t h R P (Fintype.card Y) a) := by
  obtain ⟨N,D,inst,F,hm⟩ := Mesh.exists_mesh v.resPrime (fun i => (u i).lo)
    (fun i => (u i).hi) (fun i => (u i).pos)
  let _ : Fintype D := inst
  obtain ⟨l,av⟩ := Jets.all_places K
  obtain ⟨b,T,hT',he,_,hb⟩ := Jets.available (av v) Mdl hk (need κ (U.scale κ hk) H) 0 (2*r)
  have hf : (U.scale κ hk).hi ≤ v.resPrime.val * (U.scale κ hk).lo := by
    rw [Band.hi_scale,Band.lo_scale,mul_left_comm (v.resPrime.val:ℝ)]
    exact mul_le_mul_of_nonneg_left hs hk.le
  let C : Chart b κ (U.scale κ hk) H := ⟨hk,hf,hT,he⟩
  have hw' (i) (y) (hy : y ∈ Set.Ico (u i).lo (u i).hi) : κ*y ∈ U.scale κ hk :=
    (Band.mul_mem_scale _ _ hk).mpr (hw i hy)
  let Q := (J → Row B) × Fin k
  let out (s : Q) : Read Mdl.series (fun _ => A) :=
    Read.tap (up (h s.1)) (fun _ z => transformed M c x s.1 z s.2)
  let fee (s : Q) := I.mass*(h s.1-t)*((Fintype.card Y:ℝ)*(R s.1-log P+log 7) -
    width (withOrders u (finalOrder M m q s.1)))
  have step (old : Read Mdl.series (fun _ => A)) (hl : R₀ ≤ old) (s : Q)
      (prev : ∀ r' : Q, M.senior m s.1 < M.senior m r'.1 → out r' ≤ old) :
      (old ⊔ out s).cost ≤ old.cost + Asymptotic.const Mdl.U (fee s) := by
    have hlo : Read.tap (up t) (fun _ z => transformed M c x s.1 z s.2) ≤ old :=
      (floor_signal M c x t R₀ s.1 hlow s.2).trans hl
    have hhi : Read.tap (up (h s.1)) (fun _ z => modO P (transformed M c x s.1 z s.2)) ≤ old :=
      lower_tap (x := fun z => modO P (transformed M c x s.1 z s.2)) (hpaid s.1)
        ((residue_signal M c x H₀ R₀ s.1 hrem s.2).trans hl)
    refine spend (r := r) (p₀ := P) (I := I) (L := Mdl) (A := A)
      (R := R s.1) (t := t) (h := h s.1) (H := H)
      M c m q (fun i y => x i y s.2) s.1 u F old T C β
      (fun i => (ht i).post (fun y => y s.2)) hT' hm hd hu hw' hc hr hb hq h0
      (hh s.1) (hH s.1) hp hcop (hR s.1) (fun z => hsize s.1 z s.2) (hz s.1)
      hlo hhi (fun W z h' i => hx W z (h'.mono hl) i s.2) ?_
    intro j a ha
    exact lower_tap (x := fun z => transformed M c x (Function.update s.1 j a) z s.2)
      (ho s.1 j a ha)
      (prev (Function.update s.1 j a,s.2) (M.earlier_in_word m s.1 j ha))
  have hle : tops M c x h R₀ ≤ R₀ ⊔ univ.sup out := by
    refine sup_le le_sup_left (Finset.sup_le fun a _ => vector_read fun i => ?_)
    exact (Finset.le_sup (f := out) (mem_univ (a,i))).trans le_sup_right
  refine (Read.cost_mono hle).trans ((read_all R₀ out (fun s => M.senior m s.1) fee step).trans_eq ?_)
  refine congrArg (fun t => R₀.cost + Asymptotic.const Mdl.U t) ?_
  change (∑ s : (J → Row B) × Fin k, fee s) = _
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [fee,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,quote]
  ring

end Goldbach.Arithmetic.Terminal
end
end FileGBLength
