import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Group.Abs

theorem Conjectures.Goldbach.Hpz78aCapacity : (by
  classical
  exact
    ∀ (n : ℕ) (s : Fin n → Fin n) (d : Fin n → Fin n → ℕ),
      Function.Involutive s →
      (∀ i, d i i = 0) → (∀ i j, d i j = d j i) →
      (∀ i j k, d i k ≤ d i j + d j k) → (∀ i j, d (s i) (s j) = d i j) →
      ∀ i j, IsGreatest {v : ℤ | ∃ x : Fin n → ℤ,
        (∀ a, x (s a) = -x a) ∧ (∀ a b, |x a-x b| ≤ (d a b : ℤ)) ∧ v = x i+x j}
        ((min (d i (s j)) (d i (s i)/2 + d j (s j)/2) : ℕ) : ℤ)) := by
  classical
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
