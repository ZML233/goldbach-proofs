import Mathlib
import Conjectures.AbelianCayleyHamilton.ElementaryAbelianBasisPlusOne.Lifting

namespace LiftOdd
noncomputable section
open Finset Function CaySq
open scoped Classical
variable {p n m i j k l r : ℕ} [Fact p.Prime]
variable {z a b c s t u v : ZMod p}

/- Choose signs for the basis so that the extra vector is in the
   lower half of each coordinate, then put the larger entries first. -/
abbrev Vec (p r : ℕ) := Fin r → ZMod p

def axis (p : ℕ) (i : Fin r) : Vec p r := Pi.single i 1
def axes (p r : ℕ) : Finset (Vec p r) := univ.image (axis p)

structure Normal (v : Vec p r) : Prop where
  nz : v ≠ 0
  new : v ∉ axes p r
  small : ∀ i, 2*(v i).val < p
  sorted : Antitone fun i => (v i).val

def cut (v : Vec p (r+1)) : Vec p r := fun i => v i.castSucc

lemma axis_mem (i : Fin r) : axis p i ∈ axes p r := mem_image_of_mem _ (mem_univ _)

lemma axis_on (i : Fin r) : axis p i i = 1 := Pi.single_eq_same i _
lemma axis_off {i j : Fin r} (h : i≠j) : axis p j i = 0 := Pi.single_eq_of_ne h _

lemma axis_inj : Injective (axis p : Fin r → Vec p r) := by
  intro i j he
  by_contra hn
  have hh := congrFun he i
  rw [axis_on,axis_off hn] at hh
  exact one_ne_zero hh

lemma Normal.zero_last {v : Vec p (r+1)} (h : Normal v) {i : Fin r} (hi : cut v i = 0) :
    v (Fin.last r)=0 := by
  have ht := h.sorted (Fin.castSucc_lt_last i).le
  change (v (Fin.last r)).val ≤ (cut v i).val at ht
  rw [hi,ZMod.val_zero] at ht
  exact (ZMod.val_eq_zero _).mp (Nat.eq_zero_of_le_zero ht)

set_option maxHeartbeats 1000000 in
lemma Normal.shorten {v : Vec p (r+1)} (h : Normal v) (hr : 2≤r) :
    Normal (cut v) := by
  refine ⟨?_,?_,fun i => h.small _,fun i j hij => h.sorted (Fin.castSucc_le_castSucc_iff.mpr hij)⟩
  · intro he
    have hh := h.zero_last (i:=⟨0,by omega⟩) (by rw [he];rfl)
    apply h.nz
    funext i
    refine Fin.lastCases hh ?_ i
    intro j;exact congrFun he j
  intro he
  obtain ⟨i,_,hi⟩ := mem_image.mp he
  obtain ⟨j,hj⟩ : ∃ j : Fin r, j ≠ i := by
    by_cases ht : i.val=0
    · exact ⟨⟨1,by omega⟩,by intro h';have := congrArg Fin.val h';simp at this;omega⟩
    exact ⟨⟨0,by omega⟩,by intro h';exact ht (congrArg Fin.val h'.symm)⟩
  have hl := h.zero_last (i:=j) (by rw [← hi,axis_off hj])
  apply h.new
  refine mem_image.mpr ⟨i.castSucc,mem_univ _,?_⟩
  funext l
  refine Fin.lastCases ?_ ?_ l
  · rw [hl,axis_off (Fin.castSucc_lt_last i).ne']
  intro a
  have he := congrFun hi a
  simpa [axis,Pi.single_apply,cut] using he

variable {A : Type} [AddCommGroup A] {S T : Finset A}
variable {u₀ v₀ : Vec p r}
variable {w₁ v₁ : Vec p (r+1)}

def signedSet (T : Finset A) := T ∪ T.image Neg.neg

lemma mem_signed {x : A} : x ∈ signedSet T ↔ x ∈ T ∨ -x ∈ T := by
  rw [signedSet,mem_union,mem_image]
  exact or_congr_right ⟨fun ⟨a,ha,he⟩ => by rw [← he,neg_neg];exact ha,
    fun hh => ⟨_,hh,neg_neg x⟩⟩

lemma signed_size (ht : Oriented T) : (signedSet T).card = 2*T.card := by
  rw [signedSet,card_union_of_disjoint,card_image_of_injective _ neg_injective,two_mul]
  rw [disjoint_left]
  intro x hx hy
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
  exact ht _ ha hx

def spokes (v : Vec p r) := insert v (axes p r)
def rays (v : Vec p r) := signedSet (spokes v)
def grid (v : Vec p r) := cay (rays v)

lemma short_neg (ha : a ≠ 0) (hs : 2*a.val < p) : p < 2*(-a).val := by
  haveI : NeZero a := ⟨ha⟩
  rw [ZMod.val_neg_of_ne_zero]
  omega

set_option maxHeartbeats 1000000 in
lemma Normal.orient (h : Normal v₀) (hp : 2<p) : Oriented (spokes v₀) := by
  have hh (x) (hx : x ∈ spokes v₀) : x ≠ 0 ∧ ∀ i, 2*(x i).val < p := by
    rcases mem_insert.mp hx with rfl|he
    · exact ⟨h.nz,h.small⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    constructor
    · intro he
      have hh := congrFun he i
      rw [axis_on] at hh
      exact one_ne_zero hh
    intro j
    by_cases h' : j=i
    · haveI : Fact (1 < p) := ⟨by omega⟩
      rw [h',axis_on,ZMod.val_one]
      omega
    rw [axis_off h',ZMod.val_zero]
    omega
  intro x hx hy
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (hh _ hx).1
  exact (not_lt_of_ge (short_neg hi ((hh _ hx).2 i)).le) ((hh _ hy).2 i)

lemma Normal.count (h : Normal v₀) : (spokes v₀).card=r+1 := by
  rw [spokes,card_insert_of_notMem h.new,axes,card_image_of_injective _ axis_inj,
    card_univ,Fintype.card_fin]

lemma mem_rays : u₀ ∈ rays v₀ ↔ u₀=v₀ ∨ u₀= -v₀ ∨
    ∃ i, u₀=axis p i ∨ u₀= -axis p i := by
  simp only [rays,mem_signed,spokes,mem_insert,axes,mem_image,mem_univ,true_and,neg_eq_iff_eq_neg]
  constructor
  · rintro ((rfl|⟨i,h⟩)|h|⟨i,h⟩)
    · exact .inl rfl
    · exact .inr (.inr ⟨i,.inl h.symm⟩)
    · exact .inr (.inl h)
    exact .inr (.inr ⟨i,.inr (neg_eq_iff_eq_neg.mp h.symm)⟩)
  rintro (rfl|h|⟨i,h|h⟩)
  · exact .inl (.inl rfl)
  · exact .inr (.inl h)
  · exact .inl (.inr ⟨i,h.symm⟩)
  exact .inr (.inr ⟨i,(neg_eq_iff_eq_neg.mpr h).symm⟩)

lemma vec_size (p r : ℕ) [Fact p.Prime] : Fintype.card (Vec p r) = p^r := by
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]

set_option maxHeartbeats 1000000 in
lemma Normal.valid (h : Normal v₀) (hp : 2<p) : Valid (rays v₀) (r+1) := by
  have ht := h.orient hp
  refine ⟨by omega,?_,?_,(signed_size ht).trans (by rw [h.count]),?_⟩
  · intro hz
    have : (0:Vec p r) ∈ spokes v₀ := by simpa [rays,mem_signed] using hz
    exact ht.nz this rfl
  · intro x hx
    simpa only [rays,mem_signed,neg_neg,or_comm] using hx
  apply top_unique
  intro x _
  have he : x = ∑ i, (x i).val • axis p i := by
    funext j
    change x j = (∑ i, (x i).val • (axis p i : Fin r → ZMod p)) j
    rw [Finset.sum_apply,sum_eq_single_of_mem j (mem_univ _)]
    · rw [Pi.smul_apply,axis_on,nsmul_eq_mul,ZMod.natCast_zmod_val,mul_one]
    intro i _ hi
    rw [Pi.smul_apply,axis_off hi.symm,smul_zero]
  rw [he]
  apply AddSubgroup.sum_mem
  intro i _
  apply AddSubgroup.nsmul_mem
  exact AddSubgroup.subset_closure (mem_rays.mpr (.inr (.inr ⟨i,.inl rfl⟩)))

lemma Normal.rows (h : Normal v₀) (hp : 2<p) (x) :
    row (adjNet (grid v₀)) x = 2*((r:ℤ)+1) := by
  simpa only [grid,Nat.cast_add,Nat.cast_one] using (h.valid hp).rows x

lemma Normal.dirs (h : Normal v₀) (hp : 2<p) : adjNet (grid v₀) = fabric (spokes v₀) :=
  (h.valid hp).directions (fun _ hx => mem_signed.mpr (.inl hx)) (h.orient hp)
    (fun _ hx => mem_signed.mp hx)

set_option maxHeartbeats 1000000 in
lemma on_line {x : Vec p 1} (hx : x ≠ 0) : Round (strand x) := by
  have hw (a : Vec p 1) : 0 ≤ (1:Vec p 1 → ℤ) a := zero_le_one
  refine ⟨step_nn _ hw,step_sym _ _,?_,?_⟩
  · intro a
    rw [strand,row_step,bump,Pi.one_apply,Pi.one_apply];decide
  intro F hf a b
  have hz : x 0 ≠ 0 := fun h => hx (funext fun i => by rw [Subsingleton.elim i 0]; exact h)
  let L := fun z : ZMod p => F (fun _ => z)
  have hh (z) : L z = L (z+x 0) := by
    have he : (fun _ : Fin 1 => z) + x = (fun _ => z+x 0) :=
      funext fun i => by simp [Subsingleton.elim i 0]
    unfold L
    rw [← he]
    exact hf (step_pos _ hw zero_lt_one)
  have ha (a : Vec p 1) : F a = L (a 0) :=
    congrArg F (funext fun i => congrArg a (Subsingleton.elim i 0))
  exact (ha a).trans ((by_shift hz hh (a 0) (b 0)).trans (ha b).symm)

lemma Normal.line {v : Vec p 1} (h : Normal v) (hp : 2<p) : Packed (adjNet (grid v)) := by
  rw [h.dirs hp,fabric]
  exact pack_sum (fun _ hx => (on_line ((h.orient hp).nz hx)).pack)

lemma Normal.plane {v : Vec p 2} (h : Normal v) (hp : 2<p) (ho : p % 2=1) :
    Packed (adjNet (grid v)) := by
  rw [h.dirs hp]
  have hs : Small p (spokes v) := by
    intro x _
    funext i
    simp [Pi.smul_apply,nsmul_eq_mul]
  exact plane_pack (vec_size p 2) hp ho (h.orient hp) hs
    ((h.valid hp).wide (vec_size p 2) hs (fun _ hx => mem_signed.mp hx))

def joinLast (p r : ℕ) : (Vec p r × ZMod p) ≃ Vec p (r+1) :=
  (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ : Fin (r+1) => ZMod p))

lemma join_final (x : Vec p r) (a : ZMod p) :
    joinLast p r (x,a) (Fin.last r) = a := Fin.snoc_last (α:=fun _ : Fin (r+1) => ZMod p) a x
lemma join_earlier (x : Vec p r) (a : ZMod p) (i : Fin r) :
    joinLast p r (x,a) i.castSucc = x i := Fin.snoc_castSucc (α:=fun _ : Fin (r+1) => ZMod p) a x i

def voltage (v : Vec p (r+1)) (x : Vec p r) : ZMod p :=
  (if x=cut v then v (Fin.last r) else 0) - (if -x=cut v then v (Fin.last r) else 0)

lemma voltage_neg (v : Vec p (r+1)) (x : Vec p r) : voltage v (-x) = -voltage v x := by
  simp only [voltage,neg_neg,neg_sub]

set_option maxHeartbeats 1000000 in
lemma Normal.wire (h : Normal (cut v₁)) (hp : 2<p) (hw : w₁ ∈ spokes v₁) :
    (cut w₁=0 ∧ w₁ (Fin.last r)=1) ∨
    (cut w₁ ∈ spokes (cut v₁) ∧ w₁ (Fin.last r) = voltage v₁ (cut w₁)) := by
  have hv : cut v₁ ∈ spokes (cut v₁) := mem_insert_self _ _
  rcases mem_insert.mp hw with rfl|hw
  · have hn := ne_of_mem_of_not_mem hv ((h.orient hp) _ hv)
    exact .inr ⟨hv,by rw [voltage,ite_eq_left rfl,ite_eq_right hn.symm,sub_zero]⟩
  obtain ⟨i,_,rfl⟩ := mem_image.mp hw
  refine Fin.lastCases ?_ ?_ i
  · left
    exact ⟨funext fun j => axis_off (Fin.castSucc_lt_last j).ne,axis_on _⟩
  intro j
  have he : cut (axis p j.castSucc)=axis p j := by
    funext l;simp [cut,axis,Pi.single_apply]
  have ht : axis p j ∈ spokes (cut v₁) := mem_insert_of_mem (axis_mem _)
  have hn := ne_of_mem_of_not_mem hv ((h.orient hp) _ ht)
  have hy := ne_of_mem_of_not_mem (axis_mem (p:=p) j) h.new
  right
  rw [he,axis_off (Fin.castSucc_lt_last j).ne',voltage,ite_eq_right hn.symm,ite_eq_right hy,sub_zero]
  exact ⟨ht,rfl⟩

lemma Normal.signed_wire (h : Normal (cut v₁)) (hp : 2<p) (hw : w₁ ∈ rays v₁) :
    (cut w₁=0 ∧ (w₁ (Fin.last r)=1 ∨ w₁ (Fin.last r)= -1)) ∨
    (cut w₁ ∈ rays (cut v₁) ∧ w₁ (Fin.last r) = voltage v₁ (cut w₁)) := by
  rcases mem_signed.mp hw with hh|hh
  · rcases h.wire hp hh with ⟨he,hy⟩|⟨he,hy⟩
    · exact .inl ⟨he,.inl hy⟩
    exact .inr ⟨mem_signed.mpr (.inl he),hy⟩
  have ht := h.wire hp hh
  rw [show cut (-w₁) = -cut w₁ from rfl,Pi.neg_apply,voltage_neg,neg_inj,neg_eq_zero] at ht
  rcases ht with ⟨he,hy⟩|⟨he,hy⟩
  · exact .inl ⟨he,.inr (neg_eq_iff_eq_neg.mp hy)⟩
  exact .inr ⟨mem_signed.mpr (.inr he),hy⟩

set_option maxHeartbeats 1000000 in
lemma Normal.extension (h : Normal v₁) (hp : 2<p) (hr : 2≤r) :
    Extension (grid (cut v₁)) ((grid v₁).comap (joinLast p r))
      (fun x y => voltage v₁ (y-x)) := by
  constructor
  · intro x y
    rw [← neg_sub y x,voltage_neg]
  intro x y a b he
  have hc := h.shorten hr
  have hh := hc.signed_wire hp (((h.valid hp).adj _ _).mp he)
  have hl : cut (joinLast p r (y,b)-joinLast p r (x,a)) = y-x := by
    funext i
    simp only [cut,Pi.sub_apply,join_earlier]
  rw [hl,Pi.sub_apply,join_final,join_final] at hh
  rcases hh with ⟨h₁,h₂|h₂⟩|⟨h₁,h₂⟩
  · exact .inl ⟨(sub_eq_zero.mp h₁).symm,.inl (sub_eq_iff_eq_add'.mp h₂)⟩
  · have ht : a-b=1 := by rw [← neg_sub b a,h₂,neg_neg]
    exact .inl ⟨(sub_eq_zero.mp h₁).symm,.inr (sub_eq_iff_eq_add'.mp ht)⟩
  exact .inr ⟨((hc.valid hp).adj _ _).mpr h₁,sub_eq_iff_eq_add'.mp h₂⟩

lemma Normal.raise (h : Normal v₁) (hp : 2<p) (ho : p % 2=1) (hr : 2≤r)
    (hu : Ready (grid (cut v₁)) p (p^r) (r+1)) : Packed (adjNet (grid v₁)) := by
  let G := (grid v₁).comap (joinLast p r)
  have hs (x) : row (adjNet G) x = 2*((↑(r+1 : ℕ):ℤ)+1) :=
    (pull_row (joinLast p r) (adjNet (grid v₁)) x).trans (h.rows hp _)
  have hn : p ≤ p^r := Nat.le_self_pow (by omega) p
  have hh := hu.lift hp ho hn (by omega) (h.extension hp hr) hs
  apply via_equiv (joinLast p r).symm _ hh
  intro x y
  simp [G,SimpleGraph.comap_adj]

lemma Normal.recur (h : Normal v₁) (hp : 2<p) (ho : p % 2=1) (hr : 2≤r)
    (h₃ : p=3 → 4≤r) (h₅ : p=5 → 3≤r) (hq : Packed (adjNet (grid (cut v₁)))) :
    Packed (adjNet (grid v₁)) := by
  apply h.raise hp ho hr
  have hrow := ((h.shorten hr).valid hp).rows
  exact prepare (tours _ hq hrow) (vec_size p r) (by omega)
    (Nat.odd_iff.mp ((Nat.odd_iff.mpr ho).pow)) (roomy hp ho hr h₃ h₅)

end
end LiftOdd

namespace LiftOdd
noncomputable section
open Finset Function CaySq
open scoped Classical
variable {p n m i j k l r : ℕ} [Fact p.Prime]
variable {z a b c s t u v : ZMod p}
variable {v₀ : Vec p r} {q : ℕ → ℕ → Vec p r} {loc : ℕ → Vec p r → ℕ}
variable {M : ℕ → Finset ℕ} {pos : ℕ → ℕ → ℕ}
variable {w : ℕ → ℕ → ℕ × ℕ}

/- Verification interface for the two small quotient sizes. A directed
   generator edge comes with a witness giving its circuit and position.
   The witness may use that circuit in either direction. -/
def dir (v : Vec p r) (d : Fin (r+1)) :=
  if h : d.val < r then axis p ⟨d.val,h⟩ else v

lemma direction {x : Vec p r} (hx : x ∈ spokes v₀) : ∃ d, dir v₀ d = x := by
  rcases mem_insert.mp hx with rfl|hx
  · exact ⟨Fin.last r,by simp [dir]⟩
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact ⟨i.castSucc,by simp [dir]⟩

def Locate (n k : ℕ) (q : ℕ → ℕ → Vec p r) (loc : ℕ → Vec p r → ℕ) :=
  ∀ i : Fin k, ∀ j : Fin n, loc i (q i j)=j.val

def spot (q : ℕ → ℕ → Vec p r) (loc : ℕ → Vec p r → ℕ) (i j : ℕ) := loc 0 (q i j)

lemma Locate.all (h : Locate n k q loc) (hn : p^r=n) (hi : i<k) (x : Vec p r) :
    ∃ j < n, q i j=x := by
  let f := fun j : Fin n => q i j
  have he : Injective f := by
    intro a b ht
    apply Fin.ext
    rw [← h ⟨i,hi⟩ a,← h ⟨i,hi⟩ b]
    exact congrArg (loc i) ht
  have hb := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨he,by rw [Fintype.card_fin,vec_size,hn]⟩
  obtain ⟨j,hj⟩ := hb.2 x
  exact ⟨j,j.isLt,hj⟩

lemma Locate.match (h : Locate n k q loc) (hn : p^r=n)
    (hi : i<k) (j : ℕ) : q 0 (spot q loc i j)=q i j := by
  obtain ⟨l,hl,he⟩ := h.all hn (by omega : 0<k) (q i j)
  have ht : loc 0 (q 0 l) = l := h ⟨0,by omega⟩ ⟨l,hl⟩
  rw [spot,← he,ht]

def Occurs (q : ℕ → ℕ → Vec p r) (x y : Vec p r) (i j : ℕ) :=
  (q i j=x ∧ q i (j+1)=y) ∨ (q i j=y ∧ q i (j+1)=x)

def Witness (n : ℕ) (v : Vec p r) (q : ℕ → ℕ → Vec p r) (w : ℕ → ℕ → ℕ × ℕ) :=
  ∀ t : Fin n, ∀ d : Fin (r+1),
    let y := q 0 t + dir v d
    let u := w t d
    u.1 < r+1 ∧ u.2 < n ∧ Occurs q (q 0 t) y u.1 u.2

set_option maxHeartbeats 1000000 in
lemma witnessed (h : Normal v₀) (hp : 2<p) (hn : p^r=n)
    (hw : Witness n v₀ q w) (hl : Locate n (r+1) q loc)
    (hc : ∀ i : Fin (r+1), q i n=q i 0) : Lists (grid v₀) n (r+1) q := by
  refine ⟨fun _ hi => hl.all hn hi,?_,fun i hi => hc ⟨i,hi⟩,?_⟩
  · intro i hi j hj l hl' he
    have h₁ : loc i (q i j)=j := hl ⟨i,hi⟩ ⟨j,hj⟩
    have h₂ : loc i (q i l)=l := hl ⟨i,hi⟩ ⟨l,hl'⟩
    rw [he,h₂] at h₁
    exact h₁.symm
  have he (x y) (hy : y-x ∈ spokes v₀) :
      ∃ i < r+1, ∃ j < n, Occurs q x y i j := by
    obtain ⟨d,hd⟩ := direction hy
    obtain ⟨t,ht,ht'⟩ := hl.all hn (by omega : 0<r+1) x
    obtain ⟨h₁,h₂,h₃⟩ := hw ⟨t,ht⟩ d
    simp only [ht',hd,add_sub_cancel] at h₃
    exact ⟨_,h₁,_,h₂,h₃⟩
  intro x y ha
  rcases mem_signed.mp (((h.valid hp).adj _ _).mp ha) with hh|hh
  · exact he x y hh
  rw [neg_sub] at hh
  obtain ⟨i,hi,j,hj,he'⟩ := he y x hh
  exact ⟨i,hi,j,hj,Or.symm he'⟩

def Fits (p n k : ℕ) (pos : ℕ → ℕ → ℕ) (M : ℕ → Finset ℕ) :=
  (∀ i : Fin k, 0 < i.val → (M i).card=p-1) ∧
  (∀ i : Fin k, ∀ j ∈ M i, j+1<n ∧ lo pos i j < hi pos i j ∧ hi pos i j+p<n) ∧
  (∀ i : Fin k, ∀ j ∈ M i, ∀ a : Fin k, ∀ b ∈ M a,
    (lo pos i j = lo pos a b → i.val=a.val ∧ j=b) ∧
    (hi pos i j = hi pos a b → i.val=a.val ∧ j=b) ∧
    hi pos i j ≠ lo pos a b ∧ (p=3 → hi pos i j+1 ≠ hi pos a b))

lemma Fits.reserve (h : Fits p n k pos M) : Reserve p n k pos M :=
  ⟨fun i hi hk => h.1 ⟨i,hk⟩ hi,
    fun i j hh => h.2.1 ⟨i,hh.2.1⟩ j hh.2.2,
    fun i j hh a b hg => h.2.2 ⟨i,hh.2.1⟩ j hh.2.2 ⟨a,hg.2.1⟩ b hg.2.2⟩

lemma certify (h : Normal v₀) (hp : 2<p) (hn : p^r=n)
    (hw : Witness n v₀ q w) (hl : Locate n (r+1) q loc)
    (hc : ∀ i : Fin (r+1), q i n=q i 0) (hf : Fits p n (r+1) (spot q loc) M) :
    Ready (grid v₀) p n (r+1) :=
  ⟨q,_,M,witnessed h hp hn hw hl hc,hf.reserve,fun _ hi j _ => hl.match hn hi j⟩

end
end LiftOdd
