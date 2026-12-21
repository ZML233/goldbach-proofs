import Conjectures.ArxivProblems.KendallPerfect.Profile
open Equiv Function Finset
namespace Kendall.Profile
noncomputable section
variable {n : ℕ}

open Weights

def serial : W → ℕ
  | [] => 0
  | u::w => (u.val+1)+3*serial w

def reader : ℕ → ℕ → W
  | 0,_ => []
  | n+1,x => ⟨(x-1) % 3,Nat.mod_lt _ (by decide)⟩ :: reader n ((x-1)/3)

lemma reader_ok (w : W) : reader w.length (serial w) = w := by
  induction w with
  | nil => rfl
  | cons u w ih =>
    rw [List.length_cons,serial,reader]
    congr 1
    · apply Fin.ext
      simp
    rw [show (u.val+1+3*serial w-1)/3 = serial w by omega]
    exact ih

def boost (t : Table) (V : ℕ → ℕ → ℕ) (w : W) :=
  (t.look (serial w)).getD (coarse V w)

def localTest (m : ℕ) (t : Table) (V : ℕ → ℕ → ℕ) (x : ℕ) :=
  let w := reader m x
  decide (((nb w).map (boost t V)).sum < (m-(nb w).length)*boost t V w)

lemma improve {r H : ℕ} {V : ℕ → ℕ → ℕ} {t : Table}
    (X : W → ℤ) (hr : 0 < r) (hx : ∀ v, 0 ≤ X v)
    (he : ∀ w ∈ orbit (base r), action (2*r+1) w X = H)
    (hok : ∀ k s, 0 < s → s < 2*r+2 → okBound r H V k s)
    (ht : t.good (localTest (2*r+2) t V) = true)
    (w : W) (hw : w ∈ orbit (base r)) :
    signed (2*r+2) H X w ≤ boost t V w := by
  have hl (v : W) (hv : v ∈ orbit (base r)) : v.length = 2*r+2 := by
    have e := ((orbit_iff _ _).mp hv).length_eq
    simp [base] at e
    omega
  refine barrier _ _ (2*r+2) ?_ ?_ ?_ w hw
  · intro u hu v hv
    exact (orbit_iff _ _).mpr ((nb_perm _ _ hv).trans ((orbit_iff _ _).mp hu))
  · intro v hv
    have e := conservation v H X (hl v hv) (he v hv)
    push_cast at e ⊢
    convert e using 2; ring
  intro v hv
  cases eq : t.look (serial v) with
  | none =>
    left
    rw [boost,eq]
    exact upper X hr hx he hok v hv
  | some u =>
    right
    have h := Table.every ht _ (Table.in_keys (x:=serial v) (by simp only [eq];rfl))
    have h' := reader_ok v
    rw [hl v hv] at h'
    simp only [localTest,decide_eq_true_eq,h',nb_len] at h
    exact h

lemma glue {f : ℕ → Bool} {u v : Table} {k z : ℕ}
    (h : u.good f = true) (h' : v.good f = true) (g : f k = true) :
    (Table.node k z u v).good f = true := by
  rw [Table.good,g,h,h']
  rfl

lemma words_data {r : ℕ} {C : Finset (G (2*r+1))} (hc : Cover C) (hr : 2 ≤ r)
    (hi : initial r = true) :
    ∃ X : W → ℤ, (∀ v, 0 ≤ X v) ∧
      (∀ w ∈ orbit (base r), action (2*r+1) w X = ↑(r.factorial^2*2:ℕ)) ∧
      (↑(r.factorial^2*2:ℕ):ℤ) ≤ (↑(2*r+2:ℕ):ℤ)*X (base r) := by
  classical
  let t := tag (n:=2*r+1) (r+1)
  have hv : base r ∈ orbit (metal r) := by
    rw [orbit,rows_mem]
    simpa only [initial,decide_eq_true_eq] using hi
  have hh : vol t ∣ r.factorial^2*2 :=
    tag_factor (p:=r+1) (by omega) (by omega)
  obtain ⟨m,hm⟩ := hh
  obtain ⟨σ,hσ⟩ := perm_has ((orbit_iff _ _).mp hv).symm t [] ⟨1,rfl⟩
  change encode t σ = base r at hσ
  obtain ⟨a,ha⟩ := big_center hc t σ
  let Z := atWord (rot C a) t
  refine ⟨fun w => Z w*m,?_,?_,?_⟩
  · intro w
    apply mul_nonneg _ (by omega)
    unfold Z atWord
    split
    · unfold centers
      apply sum_nonneg
      intro g _
      unfold flag
      split <;> simp
    exact le_rfl
  · intro w hw
    have e : w ∈ orbit (List.ofFn t) :=
      (orbit_iff _ _).mpr (((orbit_iff _ _).mp hw).trans ((orbit_iff _ _).mp hv))
    have h : action (2*r+1) w Z = vol t := row_value (rotate hc a) t w e
    rw [action,←Finset.sum_mul,←add_mul,hm,Nat.cast_mul]
    exact congrArg (· * (m:ℤ)) h
  · have hh : (vol t:ℤ) ≤ (↑(2*r+2:ℕ):ℤ)*Z (base r) := by
      unfold Z
      rw [←hσ,at_encode]
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,add_assoc,
        show (1:ℤ)+1=2 by decide] using ha
    rw [hm,Nat.cast_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_right hh (by omega)

theorem close_layer (r K : ℕ) (V : ℕ → ℕ) (t : Table)
    (hr : 2 ≤ r) (hi : initial r = true)
    (h0 : invs (base r) = 0)
    (hg : GridOK r (r.factorial^2*2) (grid (2*r+2) (r.factorial^2*2) K V) 0 K)
    (ht : t.good (localTest (2*r+2) t (grid (2*r+2) (r.factorial^2*2) K V)) = true)
    (h1 : boost t (grid (2*r+2) (r.factorial^2*2) K V) (base r) < 2*r)
    (h2 : (r.factorial^2*2) % (2*r+2) = 2)
    {C : Finset (G (2*r+1))} (hc : Cover C) : False := by
  obtain ⟨X,hx,he,h⟩ := words_data hc hr hi
  have hbase : base r ∈ orbit (base r) := (orbit_iff _ _).mpr (List.Perm.refl _)
  have f := improve X (by omega) hx he (GridOK.whole hg) ht _ hbase
  rw [signed,h0,ite_eq_left (by decide)] at f
  let H := r.factorial^2*2
  let m := 2*r+2
  have hh : (H:ℤ) = (m:ℤ)*(H/m:ℕ) + 2 := by
    have e : H = m*(H/m)+2 := (Nat.div_add_mod H m).symm.trans (by rw [show H % m = 2 from h2])
    exact_mod_cast e
  have big : (↑(H/m):ℤ) < X (base r) := by
    by_contra! q
    have hh' := mul_le_mul_of_nonneg_left q (show (0:ℤ) ≤ m by omega)
    change (H:ℤ) ≤ (m:ℤ)*X (base r) at h
    omega
  have a := mul_le_mul_of_nonneg_left (show (↑(H/m):ℤ)+1 ≤ X (base r) by omega)
    (show (0:ℤ) ≤ m by omega)
  rw [mul_add,mul_one] at a
  change (↑m:ℤ)*X (base r) - H ≤ _ at f
  have hm : (m:ℤ) = 2*(r:ℤ)+2 := by unfold m; push_cast; rfl
  omega

end
end Kendall.Profile
