import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Group.Abs

theorem Conjectures.Goldbach.Hpz78aReports : (by
  classical
  exact
    ∀ (n : ℕ) (s : Fin n → Fin n) (b : Fin n → ℕ) (c : Fin n → Fin n → ℕ),
      Function.Involutive s → (∀ i, s i ≠ i ∧ b (s i) = b i ∧ c i (s i) ≤ 2*b i) →
      (∀ i j, c i j = c j i ∧ c (s i) (s j) = c i j) →
      let ok := fun x : Fin n → ℕ => ∀ i, x i + x (s i) = b i
      let agree := fun x y : Fin n → ℕ => ∀ i j, ∃ u v : ℕ, u ≤ c i j ∧ v ≤ c i j ∧
        x i + y j + u = y i + x j + v
      ∃ d : Fin n → Fin n → ℕ,
        IsGreatest {f : Fin n → Fin n → ℕ | (∀ i, f i i = 0) ∧
          (∀ i j, f i j = f j i ∧ f i j ≤ c i j) ∧ (∀ i j k, f i k ≤ f i j + f j k)} d ∧
        ∀ i j, IsGreatest {v : ℤ | ∃ x y, ok x ∧ ok y ∧ agree x y ∧
          v = (x i:ℤ) + x j - y i - y j}
          ((min (d i (s j)) (d i (s i)/2 + d j (s j)/2) : ℕ) : ℤ)) := by
  classical
  have capacity :
    ∀ (n : ℕ) (s : Fin n → Fin n) (d : Fin n → Fin n → ℕ),
      Function.Involutive s →
      (∀ i, d i i = 0) → (∀ i j, d i j = d j i) →
      (∀ i j k, d i k ≤ d i j + d j k) → (∀ i j, d (s i) (s j) = d i j) →
      ∀ i j, IsGreatest {v : ℤ | ∃ x : Fin n → ℤ,
        (∀ a, x (s a) = -x a) ∧ (∀ a b, |x a-x b| ≤ (d a b : ℤ)) ∧ v = x i+x j}
        ((min (d i (s j)) (d i (s i)/2 + d j (s j)/2) : ℕ) : ℤ) := by
    intro n s d inv diag sym tri iso
    have cone (A : Finset (Fin n)) (x : Fin n → ℤ)
        (b : ∀ i ∈ A, ∀ j ∈ A, x i + x j ≤ (d i (s j):ℤ)) :
        ∃ y : Fin n → ℤ, (∀ i, y (s i) = -y i) ∧
          (∀ i j, |y i - y j| ≤ (d i j:ℤ)) ∧ ∀ i ∈ A, x i ≤ y i := by
      let g := fun i => insert 0 (A.image (fun a => x a - (d a i:ℤ)))
      have ne (i) : (g i).Nonempty := ⟨0,Finset.mem_insert_self _ _⟩
      let f := fun i => (g i).max' (ne i)
      have pos (i) : 0 ≤ f i := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
      have lb (i a) (ha : a ∈ A) : x a - (d a i:ℤ) ≤ f i :=
        Finset.le_max' (g i) _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem (fun a => x a - (d a i:ℤ)) ha))
      have cases' (i) : f i = 0 ∨ ∃ a ∈ A, x a - (d a i:ℤ) = f i :=
        Finset.mem_insert.mp (Finset.max'_mem _ (ne i)) |>.imp_right Finset.mem_image.mp
      have lip (i j) : f i - f j ≤ (d i j:ℤ) := by
        rcases cases' i with u|⟨a,m,e⟩
        · have := pos j;omega
        have := lb j a m
        have := tri a i j
        omega
      have both (i j) (a : 0 < f i) (c : 0 < f (s j)) : f i + f (s j) ≤ (d i j:ℤ) := by
        obtain ⟨l,ml,u⟩ := (cases' i).resolve_left a.ne'
        obtain ⟨r,mr,v⟩ := (cases' (s j)).resolve_left c.ne'
        have w := b l ml r mr
        have z := tri l i (s r)
        have t := tri i j (s r)
        have e : d j (s r) = d r (s j) := by rw [← iso j (s r),inv,sym]
        omega
      let y := fun i => f i - f (s i)
      have upper (i j) : y i - y j ≤ (d i j:ℤ) := by
        unfold y
        have a := lip i j
        have c := lip (s j) (s i)
        rw [iso,sym j i] at c
        have u := pos j
        have v := pos (s i)
        by_cases l : 0 < f i
        · by_cases m : 0 < f (s j)
          · have := both i j l m;omega
          omega
        omega
      refine ⟨y,fun i => by unfold y;rw [inv,neg_sub],?_,?_⟩
      · intro i j
        have := upper i j
        have l := upper j i
        rw [sym j i] at l
        rw [abs_le]
        omega
      intro i hi
      unfold y
      have t := lb i i hi
      rw [diag] at t
      rcases cases' (s i) with u|⟨a,m,e⟩
      · omega
      have := b a m i hi
      have := pos i
      omega
    intro i j
    let m := min (d i (s j)) (d i (s i)/2+d j (s j)/2)
    have upper (y : Fin n → ℤ) (a : ∀ u, y (s u) = - y u)
        (l : ∀ u v, |y u-y v| ≤ (d u v:ℤ)) : y i+y j ≤ m := by
      have e (u v) : y u+y v ≤ (d u (s v):ℤ) := by
        have t := (abs_le.mp (l u (s v))).2
        rwa [a,sub_neg_eq_add] at t
      have := e i i
      have := e j j
      have := e i j
      unfold m
      omega
    constructor
    · let u := min (d i (s i)/2) m
      let v := m-u
      let x := fun k : Fin n => if k=i then (u:ℤ) else v
      have xi : x i = u := by simp [x]
      have xj : x j = v := by
        by_cases t : j=i
        · subst j
          rw [xi]
          unfold v u m
          omega
        simp [x,t]
      have symm : d j (s i) = d i (s j) := by rw [← iso j (s i),inv,sym]
      have e (a) (ha : a ∈ ({i,j}:Finset (Fin n))) (b) (hb : b ∈ ({i,j}:Finset (Fin n))) :
          x a + x b ≤ (d a (s b):ℤ) := by
        simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
        rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> unfold v u m at * <;> omega
      obtain ⟨y,a,l,t⟩ := cone _ x e
      refine ⟨y,a,l,le_antisymm ?_ (upper y a l)⟩
      have p := t i (by simp)
      have q := t j (by simp)
      rw [xi] at p
      rw [xj] at q
      change (m:ℤ) ≤ _
      unfold v u at *
      omega
    · rintro _ ⟨y,a,l,rfl⟩
      exact upper y a l
  intro n s b c inv bound sym ok agree
  let P := fun f : Fin n → Fin n → ℕ => (∀ i, f i i = 0) ∧
      (∀ i j, f i j = f j i ∧ f i j ≤ c i j) ∧ (∀ i j k, f i k ≤ f i j + f j k)
  let B := fun i j => (Finset.range (c i j+1)).filter fun a => ∃ f, P f ∧ f i j = a
  have ne (i j) : (B i j).Nonempty :=
    ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),fun _ _ => 0,by simp [P]⟩⟩
  let d := fun i j => (B i j).max' (ne i j)
  have witness (i j) : ∃ f, P f ∧ f i j = d i j :=
    (Finset.mem_filter.mp (Finset.max'_mem _ (ne i j))).2
  have top (f) (hf : P f) (i j) : f i j ≤ d i j :=
    Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (hf.2.1 i j).2),f,hf,rfl⟩)
  have dg (i) : d i i = 0 := by
    obtain ⟨f,h,e⟩ := witness i i
    exact e.symm.trans (h.1 _)
  have sl (i j) : d i j ≤ d j i := by
    obtain ⟨f,h,e⟩ := witness i j
    rw [← e,(h.2.1 i j).1]
    exact top f h _ _
  have ds (i j) := le_antisymm (sl i j) (sl j i)
  have le (i j) : d i j ≤ c i j := by
    obtain ⟨f,h,e⟩ := witness i j
    exact e ▸ (h.2.1 i j).2
  have tri (i j k) : d i k ≤ d i j + d j k := by
    obtain ⟨f,h,e⟩ := witness i k
    rw [← e]
    exact (h.2.2 i j k).trans (Nat.add_le_add (top f h _ _) (top f h _ _))
  have u (i j) : d (s i) (s j) ≤ d i j :=
    top (fun i j => d (s i) (s j)) ⟨fun _ => dg _,fun a t => ⟨ds _ _,(le _ _).trans_eq
      (sym a t).2⟩,fun _ _ _ => tri _ _ _⟩ i j
  have iso (i j) := le_antisymm (u i j) (by simpa only [inv i,inv j] using u (s i) (s j))
  refine ⟨d,⟨⟨dg,fun i j => ⟨ds i j,le i j⟩,tri⟩,fun f h => top f h⟩,?_⟩
  intro i j
  obtain ⟨⟨z,a,l,m⟩,up⟩ := capacity n s d inv dg ds tri iso i j
  constructor
  · have bd (i) : |z i| ≤ (b i:ℤ) := by
      have t := abs_le.mp (l i (s i))
      rw [a] at t
      have := (le i (s i)).trans (bound i).2.2
      rw [abs_le]
      omega
    let x := fun i => if i < s i then (z i).toNat else b i - (-z i).toNat
    let y := fun i => if i < s i then (-z i).toNat else b i - (z i).toNat
    have vals (i) : x i+x (s i) = b i ∧ y i+y (s i) = b i ∧ (x i:ℤ)-y i=z i := by
      obtain ⟨t,r,_⟩ := bound i
      have := abs_le.mp (bd i)
      unfold x y
      rw [inv,a,r]
      split_ifs <;> omega
    refine ⟨x,y,fun i => (vals i).1,fun i => (vals i).2.1,?_,?_⟩
    · intro p q
      have := abs_le.mp ((l p q).trans (show (d p q:ℤ) ≤ c p q by exact_mod_cast le p q))
      have := (vals p).2.2
      have := (vals q).2.2
      exact ⟨(z q-z p).toNat,(z p-z q).toNat,by omega⟩
    rw [m,← (vals i).2.2,← (vals j).2.2]
    omega
  · rintro _ ⟨x,y,hx,hy,eq,rfl⟩
    let v := fun i => (x i:ℤ)-y i
    let f := fun i j => |v i-v j|.toNat
    have lip (p q) : f p q ≤ c p q := by
      obtain ⟨a,b,u,r,e⟩ := eq p q
      unfold f v
      apply Int.toNat_le.mpr
      rw [abs_le]
      omega
    have hf : P f := by
      refine ⟨fun i => by simp [f],fun i j => ⟨by unfold f;rw [abs_sub_comm],lip i j⟩,?_⟩
      intro i j k
      have := abs_sub_le (v i) (v j) (v k)
      unfold f
      omega
    apply up
    refine ⟨v,fun i => ?_,fun i j => ?_,by unfold v;omega⟩
    · have := hx i
      have := hy i
      unfold v
      omega
    have := top f hf i j
    unfold f at this
    omega
