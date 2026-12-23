import Mathlib
import Conjectures.ListEdgeColouring.PfaffianCrossingBridgeAndTwinObstruction

open Finset LecCross
open scoped Classical
noncomputable section
namespace RotateMatch
variable {V E : Type} {g : E → Sym2 V} {S M N : Finset E}
  {m n k : ℕ} {o : Fin n ↪ V} {dir : E → V × V}

abbrev Orient (g : E → Sym2 V) (S : Finset E) (d : E → V × V) :=
  ∀ e ∈ S, g e = s((d e).1, (d e).2)
def OS (o : Fin n ↪ V) (d : E → V × V) (e : E) : ℤ :=
  if ∃ i j, i < j ∧ o i = (d e).1 ∧ o j = (d e).2 then 1 else -1
def Wt (g : E → Sym2 V) (o : Fin n ↪ V) (d : E → V × V) (M : Finset E) :=
  MS g o M * ∏ e ∈ M, OS o d e
abbrev Uniform (g : E → Sym2 V) (o : Fin n ↪ V) (d : E → V × V) (S : Finset E) :=
  Orient g S d ∧ ∀ M N, PM g S M → PM g S N → Wt g o d M = Wt g o d N
lemma os_at {e : E} {i j : Fin n} (h : dir e = (o i, o j)) :
    OS o dir e = if i < j then 1 else -1 := by
  simp only [OS, h, o.injective.eq_iff]
  simp
lemma sq_os (o : Fin n ↪ V) (d : E → V × V) (M : Finset E) :
    (∏ e ∈ M, OS o d e) * (∏ e ∈ M, OS o d e) = 1 := by
  rw [← prod_mul_distrib]
  apply prod_eq_one
  intro e _
  unfold OS
  split <;> decide
lemma sq_wt (g : E → Sym2 V) (o : Fin n ↪ V) (d : E → V × V) (M : Finset E) :
    Wt g o d M * Wt g o d M = 1 := by
  unfold Wt
  rw [mul_mul_mul_comm, square_ms, sq_os, mul_one]
lemma os_reindex (hg : Loop g) (ho : univ.map o = Act g S) (hd : Orient g S dir)
    (π : Equiv.Perm (Fin n)) {e : E} (he : e ∈ S) :
    (if LecCross.Inv g o π e then (-1 : ℤ) else 1) *
      OS (π⁻¹.toEmbedding.trans o) dir e = OS o dir e := by
  obtain ⟨i,j,hij,heq⟩ := bd hg ho he
  have hiff : LecCross.Inv g o π e ↔ π j < π i := by
    constructor
    · rintro ⟨a,b,hab,hflip,h'⟩
      obtain ⟨rfl,rfl⟩ := ord_inj hij hab (heq.symm.trans h')
      exact hflip
    · exact fun h => ⟨i,j,hij,h,heq⟩
  let p := π⁻¹.toEmbedding.trans o
  have hp (a : Fin n) : p (π a) = o a := by simp [p]
  have hn := π.injective.ne hij.ne
  have hr : dir e = (o i,o j) ∨ dir e = (o j,o i) := by
    rcases Sym2.eq_iff.mp ((hd e he).symm.trans heq) with h|h
    · exact .inl (Prod.ext h.1 h.2)
    · exact .inr (Prod.ext h.1 h.2)
  simp only [hiff]
  rcases hr with h|h
  · have h' : dir e = (p (π i),p (π j)) := by rw [hp,hp,h]
    rw [os_at h, os_at h', if_pos hij]
    rcases lt_or_gt_of_ne hn with x|x <;> simp [x, x.not_gt]
  · have h' : dir e = (p (π j),p (π i)) := by rw [hp,hp,h]
    rw [os_at h, os_at h', if_neg hij.not_gt]
    split <;> decide
lemma wt_reindex (hg : Loop g) (ho : univ.map o = Act g S) (hd : Orient g S dir)
    (π : Equiv.Perm (Fin n)) (hm : PM g S M) :
    Wt g (π⁻¹.toEmbedding.trans o) dir M =
      (Equiv.Perm.sign π : ℤ) * Wt g o dir M := by
  have he : σ g o π M * (∏ e ∈ M, OS (π⁻¹.toEmbedding.trans o) dir e) =
      ∏ e ∈ M, OS o dir e := by
    rw [σ_prod, ← prod_mul_distrib]
    exact prod_congr rfl (fun _ h => os_reindex hg ho hd π (hm.1 h))
  unfold Wt
  rw [ms_move hg ho π hm, ← he]
  ring
end RotateMatch
end

open Finset LecCross
open scoped Classical
noncomputable section
namespace RotateMatch
variable {V E : Type} {g : E → Sym2 V} {S M N : Finset E}
  {m n k : ℕ} {o : Fin n ↪ V} {dir : E → V × V}

variable {p : Fin n ↪ V} {ρ : Equiv.Perm V} {f : Equiv.Perm E}
lemma pm_relabel (ho : univ.map o = Act g S) (hp : ∀ i, ρ (p i) = o i)
    (hactive : ∀ i, p i ∈ Act g S) (hm : PM g S M)
    (hsub : ∀ e ∈ M, f e ∈ S)
    (hr : ∀ e ∈ M, g (f e) = Sym2.map ρ (g e)) :
    PM g S (M.map f.toEmbedding) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    obtain ⟨a,ha,rfl⟩ := mem_map.mp he
    exact hsub a ha
  · intro e he e' he' hadj
    obtain ⟨a,ha,rfl⟩ := mem_map.mp he
    obtain ⟨b,hb,rfl⟩ := mem_map.mp he'
    obtain ⟨hne,v,hv,hw⟩ := hadj
    change v ∈ g (f a) at hv
    change v ∈ g (f b) at hw
    rw [hr _ ha, Sym2.mem_map] at hv
    rw [hr _ hb, Sym2.mem_map] at hw
    obtain ⟨x,hx,rfl⟩ := hv
    obtain ⟨y,hy,hyx⟩ := hw
    obtain rfl := ρ.injective hyx
    exact hne (congrArg f (pm_one hm ha hb hx hy))
  · intro v hv
    obtain ⟨i,rfl⟩ := valid ho hv
    obtain ⟨e,he,hv⟩ := hm.2.2 _ (hactive i)
    refine ⟨f e, mem_map.mpr ⟨e,he,rfl⟩, ?_⟩
    rw [hr _ he]
    exact Sym2.mem_map.mpr ⟨p i,hv,hp i⟩
lemma ms_relabel (hp : ∀ i, ρ (p i) = o i)
    (hr : ∀ e ∈ M, g (f e) = Sym2.map ρ (g e)) :
    MS g o (M.map f.toEmbedding) = MS g p M := by
  have hh {e : E} (he : e ∈ M) (a b : Fin n) :
      g (f e) = s(o a,o b) ↔ g e = s(p a,p b) := by
    rw [← (Sym2.map.injective ρ.injective).eq_iff (a := g e), Sym2.map_mk,
      hp, hp, hr _ he]
  unfold MS
  rw [powersetCard_map, filter_map, card_map]
  congr 2
  apply filter_congr
  intro P hP
  have h := (mem_powersetCard.mp hP).1
  change Cross g o (P.map f.toEmbedding) ↔ Cross g p P
  constructor
  · rintro ⟨a,b,c,d,ab,bc,cd,e,he,z,hz,u,w⟩
    obtain ⟨e',he',rfl⟩ := mem_map.mp he
    obtain ⟨z',hz',rfl⟩ := mem_map.mp hz
    exact ⟨a,b,c,d,ab,bc,cd,e',he',z',hz',(hh (h he') _ _).mp u,(hh (h hz') _ _).mp w⟩
  · rintro ⟨a,b,c,d,ab,bc,cd,e,he,z,hz,u,w⟩
    exact ⟨a,b,c,d,ab,bc,cd,f e,mem_map.mpr ⟨e,he,rfl⟩,f z,mem_map.mpr ⟨z,hz,rfl⟩,
      (hh (h he) _ _).mpr u,(hh (h hz) _ _).mpr w⟩
end RotateMatch
end

open Finset LecCross
open scoped Classical
noncomputable section
namespace RotateMatch
variable {V E : Type} {g : E → Sym2 V} {S M N : Finset E}
  {m n k : ℕ} {o : Fin n ↪ V} {dir : E → V × V}

def ev (r : Fin m) : Fin (2*m) := ⟨2*r.val, by omega⟩
def od (r : Fin m) : Fin (2*m) := ⟨2*r.val+1, by omega⟩
lemma ev_inj : Function.Injective (ev (m := m)) := by
  intro i j h
  apply Fin.ext
  have h' : 2*i.val = 2*j.val := congrArg Fin.val h
  omega
lemma od_inj : Function.Injective (od (m := m)) := by
  intro i j h
  apply Fin.ext
  have h' : 2*i.val+1 = 2*j.val+1 := congrArg Fin.val h
  omega
lemma index_cases (i : Fin (2*m)) : (∃ r, i = ev r) ∨ (∃ r, i = od r) := by
  let r : Fin m := ⟨i.val/2,by omega⟩
  by_cases h : i.val % 2 = 0
  · left
    exact ⟨r, Fin.ext (show i.val = 2 * (i.val/2) by omega)⟩
  · right
    exact ⟨r, Fin.ext (show i.val = 2 * (i.val/2)+1 by omega)⟩
lemma rot_val (i : Fin n) :
    (finRotate n i).val = if i.val+1 < n then i.val+1 else 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [finRotate_apply, Fin.val_add_one]
    split_ifs with h h h
    · subst i
      simp at h
    · rfl
    · rfl
    · have ne : i.val ≠ n := fun e => ‹i ≠ Fin.last n› (Fin.ext e)
      omega
lemma rot_mod (i : Fin n) :
    (finRotate n i).val = (i.val+1) % n := by
  rw [rot_val]
  split
  · exact (Nat.mod_eq_of_lt (by omega)).symm
  · rw [show i.val+1 = n by omega, Nat.mod_self]
lemma rot_ev (r : Fin m) : finRotate (2*m) (ev r) = od r := by
  apply Fin.ext
  rw [rot_val]
  rw [if_pos (show (ev r).val + 1 < 2*m by change 2*r.val+1 < 2*m; omega)]
  rfl
lemma rot_twice (hm : 2 ≤ m) (i : Fin (2*m)) :
    finRotate _ (finRotate _ i) ≠ i := by
  intro h
  have hu := congrArg Fin.val h
  rw [rot_val, rot_val] at hu
  split_ifs at hu <;> omega
abbrev Frame (g : E → Sym2 V) (S : Finset E) (c : Fin (2*m) ↪ V) (a : Fin (2*m) → E) :=
  ∀ i, a i ∈ S ∧ g (a i) = s(c i,c (finRotate _ i))
def A (a : Fin (2*m) → E) := univ.image fun r => a (ev r)
def B (a : Fin (2*m) → E) := univ.image fun r => a (od r)
def count (c : Fin (2*m) ↪ V) (a : Fin (2*m) → E) (d : E → V × V) :=
  (univ.filter (fun i => d (a i) = (c i,c (finRotate _ i)))).card
abbrev Alt (g : E → Sym2 V) (S : Finset E) (d : E → V × V) :=
  Orient g S d ∧ ∀ (m : ℕ), 2 ≤ m → ∀ (c : Fin (2*m) ↪ V) (a : Fin (2*m) → E),
    Frame g S c a → (∃ M, PM g S M ∧ ∀ r, a (ev r) ∈ M) → Odd (count c a d)
variable {c : Fin (2*m) ↪ V} {a : Fin (2*m) → E}
lemma a_inj (hm : 2 ≤ m) (hc : Frame g S c a) : Function.Injective a := by
  intro i j hij
  have h := (hc i).2.symm.trans ((congrArg g hij).trans (hc j).2)
  rcases Sym2.eq_iff.mp h with h|h
  · exact c.injective h.1
  · have e := c.injective h.2
    rw [← e] at h
    exact (rot_twice hm i (c.injective h.1.symm)).elim
end RotateMatch
end

open Finset LecCross
open scoped Classical
noncomputable section
namespace RotateMatch
variable {V E : Type} {g : E → Sym2 V} {S M N : Finset E}
  {m n k : ℕ} {o : Fin n ↪ V} {dir : E → V × V}
variable {c : Fin (2*m) ↪ V} {a : Fin (2*m) → E}
  {p : Fin n ↪ V} {ρ : Equiv.Perm V} {f : Equiv.Perm E}

lemma forward_os {e : E} {i j : Fin n} (he : g e = s(o i,o j))
    (hd : g e = s((dir e).1,(dir e).2)) (hg : Loop g) :
    (if dir e = (o i,o j) then (-1:ℤ) else 1) * OS o dir e =
      if i < j then -1 else 1 := by
  have hij : i ≠ j := by
    rintro rfl
    apply hg e
    rw [he]
    simp
  rcases Sym2.eq_iff.mp (hd.symm.trans he) with hu|hu
  · have h : dir e = (o i,o j) := Prod.ext hu.1 hu.2
    rw [if_pos h, os_at h]
    split <;> decide
  · have h : dir e = (o j,o i) := Prod.ext hu.1 hu.2
    have h' : dir e ≠ (o i,o j) := by simp [h,o.injective.eq_iff,hij.symm]
    rw [if_neg h', os_at h]
    rcases lt_or_gt_of_ne hij with z|z <;> simp [z,z.not_gt]
def face (c : Fin (2*m) ↪ V) (a : Fin (2*m) → E) (d : E → V × V) (i : Fin (2*m)) : ℤ :=
  if d (a i) = (c i,c (finRotate _ i)) then -1 else 1
lemma slide (hg : Loop g) (hc : Frame g S c a) (hd : Orient g S dir)
    (hcover : univ.map p = Act g S) (hp : ∀ i, ρ (p i) = o i)
    (hv : ∀ i, ρ (c i) = c (finRotate _ i))
    (i : Fin (2*m)) :
    OS p dir (a i) = face c a dir i * face c a dir (finRotate _ i) *
      OS o dir (a (finRotate _ i)) := by
  have cover (j : Fin (2*m)) := valid hcover (v := c j)
    (vertex.mpr ⟨a j,(hc j).1,by rw [(hc j).2]; simp⟩)
  obtain ⟨x,hx⟩ := cover i
  obtain ⟨y,hy⟩ := cover (finRotate _ i)
  have hx' := (hp x).symm.trans ((congrArg ρ hx).trans (hv i))
  have hy' := (hp y).symm.trans ((congrArg ρ hy).trans (hv _))
  have left := forward_os ((hc i).2.trans (show s(c i,c (finRotate _ i)) =
    s(p x,p y) by rw [hx,hy])) (hd _ (hc i).1) hg
  have right := forward_os (show g (a (finRotate _ i)) = s(o x,o y) by rw [(hc _).2,hx',hy'])
    (hd _ (hc _).1) hg
  rw [hx,hy] at left
  rw [hx',hy'] at right
  have h : face c a dir i * OS p dir (a i) =
      face c a dir (finRotate _ i) * OS o dir (a (finRotate _ i)) := left.trans right.symm
  have sq : face c a dir i * face c a dir i = 1 := by unfold face; split <;> decide
  rw [mul_assoc, ← h, ← mul_assoc, sq, one_mul]
lemma face_prod (c : Fin (2*m) ↪ V) (a : Fin (2*m) → E) (d : E → V × V) :
    ∏ r : Fin m, (face c a d (ev r) * face c a d (od r)) = (-1:ℤ) ^ count c a d := by
  have hu : univ.image (ev (m := m)) ∪ univ.image (od (m := m)) = univ := by
    ext i
    simp only [mem_union,mem_image,mem_univ,true_and,iff_true]
    simpa only [eq_comm] using index_cases i
  have hd : Disjoint (univ.image (ev (m := m))) (univ.image (od (m := m))) := by
    rw [disjoint_left]
    intro i hi hj
    obtain ⟨r,_,rfl⟩ := mem_image.mp hi
    obtain ⟨s,_,h⟩ := mem_image.mp hj
    have : 2*s.val+1 = 2*r.val := congrArg Fin.val h
    omega
  have hw : ∏ i, face c a d i = (-1:ℤ)^count c a d := by
    unfold face count
    rw [← prod_filter, prod_const]
  rw [← hw, prod_mul_distrib]
  conv_rhs => rw [← hu, prod_union hd, prod_image ev_inj.injOn, prod_image od_inj.injOn]
end RotateMatch
end

open Finset LecCross
open scoped Classical
noncomputable section
namespace RotateMatch
variable {V E : Type} {g : E → Sym2 V} {S M N : Finset E}
  {m n k : ℕ} {o : Fin n ↪ V} {dir : E → V × V}
variable {c : Fin (2*m) ↪ V} {a : Fin (2*m) → E}
  {p : Fin n ↪ V} {ρ : Equiv.Perm V} {f : Equiv.Perm E}

lemma rotate_order (hm : 2 ≤ m) (hc : Frame g S c a)
    (ho : univ.map o = Act g S) (hv : ∀ i, ρ (c i) = c (finRotate _ i))
    (hz : ∀ v, v ∉ Set.range c → ρ v = v) :
    ∃ π : Equiv.Perm (Fin n), (Equiv.Perm.sign π : ℤ) = -1 ∧
      ∀ i, ρ ((π⁻¹.toEmbedding.trans o) i) = o i := by
  have h (i : Fin (2*m)) := valid ho (v := c i)
    (vertex.mpr ⟨a i,(hc i).1,by rw [(hc i).2]; simp⟩)
  choose l hl using h
  let b : Fin (2*m) ↪ Fin n :=
    ⟨l,fun i j hij => c.injective ((hl i).symm.trans ((congrArg o hij).trans (hl j)))⟩
  let π := (finRotate (2*m)).viaEmbedding b
  refine ⟨π,?_,?_⟩
  · have hodd : Odd (2*m-1) := ⟨m-1, by omega⟩
    unfold π Equiv.Perm.viaEmbedding
    rw [Equiv.Perm.sign_extendDomain, sign_finRotate, hodd.neg_one_pow]
    rfl
  · have he (i : Fin n) : ρ (o i) = o (π i) := by
      by_cases hi : i ∈ Set.range b
      · obtain ⟨j,rfl⟩ := hi
        unfold π
        rw [Equiv.Perm.viaEmbedding_apply, show o (b j) = c j from hl j,hv]
        exact (hl _).symm
      · have hz' : o i ∉ Set.range c := by
          rintro ⟨j,hj⟩
          exact hi ⟨j,o.injective ((hl j).trans hj)⟩
        unfold π
        rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hi,hz _ hz']
    intro i
    change ρ (o (π⁻¹ i)) = o i
    rw [he]
    simp
lemma edge_perm (hm : 2 ≤ m) (hc : Frame g S c a) (hM : PM g S M)
    (ha : ∀ r, a (ev r) ∈ M)
    (hz : ∀ v, v ∉ Set.range c → ρ v = v) :
    ∃ f : Equiv.Perm E, (∀ r, f (a (ev r)) = a (od r)) ∧
      ∀ e ∈ M \ A a, f e = e ∧ ∀ v ∈ g e, ρ v = v := by
  let b : Fin (2*m) ↪ E := ⟨a,a_inj hm hc⟩
  refine ⟨(finRotate _).viaEmbedding b,?_,?_⟩
  · intro r
    change (finRotate _).viaEmbedding b (b (ev r)) = b (od r)
    rw [Equiv.Perm.viaEmbedding_apply,rot_ev]
  · intro e he
    obtain ⟨he,hne⟩ := mem_sdiff.mp he
    have hdis (i : Fin (2*m)) : c i ∉ g e := by
      intro hi
      apply hne
      rcases index_cases i with ⟨r,rfl⟩|⟨r,rfl⟩
      · exact mem_image.mpr ⟨r,mem_univ _,pm_one hM (ha r) he (by rw [(hc _).2]; simp) hi⟩
      · exact mem_image.mpr ⟨r,mem_univ _,pm_one hM (ha r) he (by rw [(hc _).2,rot_ev]; simp) hi⟩
    refine ⟨Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ ?_,?_⟩
    · rintro ⟨i,rfl⟩
      apply hdis i
      change c i ∈ g (a i)
      rw [(hc i).2]
      simp
    · intro v hv
      apply hz
      rintro ⟨i,rfl⟩
      exact hdis i hv
lemma moved_set (ha : ∀ r, a (ev r) ∈ M)
    (hf : ∀ r, f (a (ev r)) = a (od r))
    (hz : ∀ e ∈ M \ A a, f e = e) :
    M.map f.toEmbedding = (M \ A a) ∪ B a := by
  ext e
  rw [mem_map,mem_union]
  constructor
  · rintro ⟨x,hx,rfl⟩
    by_cases h : x ∈ A a
    · obtain ⟨r,_,rfl⟩ := mem_image.mp h
      exact .inr (mem_image.mpr ⟨r,mem_univ _,(hf r).symm⟩)
    · have ht := mem_sdiff.mpr ⟨hx,h⟩
      left
      change f x ∈ _
      rwa [hz _ ht]
  · rintro (h|h)
    · exact ⟨e,(mem_sdiff.mp h).1,hz _ h⟩
    · obtain ⟨r,_,rfl⟩ := mem_image.mp h
      exact ⟨a (ev r),ha r,hf r⟩
end RotateMatch
end

open Finset LecCross
open scoped Classical
noncomputable section
namespace RotateMatch
variable {V E : Type} {g : E → Sym2 V} {S M N : Finset E}
  {m n k : ℕ} {o : Fin n ↪ V} {dir : E → V × V}
variable {c : Fin (2*m) ↪ V} {a : Fin (2*m) → E}
  {p : Fin n ↪ V} {ρ : Equiv.Perm V} {f : Equiv.Perm E}

lemma change_prod (hm : 2 ≤ m) (hg : Loop g) (hc : Frame g S c a) (hd : Orient g S dir)
    (hM : PM g S M) (ha : ∀ r, a (ev r) ∈ M)
    (hcover : univ.map p = Act g S) (hp : ∀ i, ρ (p i) = o i)
    (hv : ∀ i, ρ (c i) = c (finRotate _ i))
    (hf : ∀ r, f (a (ev r)) = a (od r))
    (hz : ∀ e ∈ M \ A a, f e = e ∧ ∀ v ∈ g e, ρ v = v) :
    (∏ e ∈ M, OS p dir e) = (-1:ℤ)^count c a dir *
      ∏ e ∈ M.map f.toEmbedding, OS o dir e := by
  have sub : A a ⊆ M := by
    intro e he
    obtain ⟨r,_,rfl⟩ := mem_image.mp he
    exact ha r
  have rest : (∏ e ∈ M \ A a, OS p dir e) = ∏ e ∈ M \ A a, OS o dir (f e) := by
    refine prod_congr rfl ?_
    intro e he
    obtain ⟨h0,h1⟩ := hz _ he
    rw [h0]
    have he' := hd e (hM.1 (mem_sdiff.mp he).1)
    have hL := h1 (dir e).1 (by rw [he']; simp)
    have hR := h1 (dir e).2 (by rw [he']; simp)
    have h (i : Fin n) (x : V) (hx : ρ x = x) : p i = x ↔ o i = x := by
      rw [← ρ.injective.eq_iff (a := p i), hp,hx]
    simp only [OS,h _ _ hL,h _ _ hR]
  have he : (∏ e ∈ A a, OS p dir e) = (-1:ℤ)^count c a dir *
      ∏ e ∈ A a, OS o dir (f e) := by
    have hin : Function.Injective (fun r => a (ev r)) := (a_inj hm hc).comp ev_inj
    rw [A, prod_image hin.injOn, prod_image hin.injOn, ← face_prod, ← prod_mul_distrib]
    refine prod_congr rfl ?_
    intro r _
    rw [hf]
    simpa only [rot_ev] using slide hg hc hd hcover hp hv (ev r)
  rw [prod_map]
  change _ = _ * ∏ e ∈ M, OS o dir (f e)
  rw [← prod_sdiff sub, ← prod_sdiff (f := fun e => OS o dir (f e)) sub, rest,he]
  ring
lemma flip (hg : Loop g) (ho : univ.map o = Act g S) (hd : Orient g S dir)
    (hm : 2 ≤ m) (hc : Frame g S c a) (hM : PM g S M)
    (ha : ∀ r, a (ev r) ∈ M) :
    PM g S ((M \ A a) ∪ B a) ∧
      Wt g o dir M * Wt g o dir ((M \ A a) ∪ B a) = (-1:ℤ)^(count c a dir + 1) := by
  let ρ := (finRotate _).viaEmbedding c
  have hv (i) : ρ (c i) = c (finRotate _ i) := Equiv.Perm.viaEmbedding_apply _ _ _
  have hz (v) : v ∉ Set.range c → ρ v = v := Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _
  obtain ⟨π,hs,hp⟩ := rotate_order hm hc ho hv hz
  let p := π⁻¹.toEmbedding.trans o
  have hcover : univ.map p = Act g S := by
    unfold p
    rw [← map_map,map_univ_equiv,ho]
  obtain ⟨f,hf,hfix⟩ := edge_perm hm hc hM ha hz
  have rel (e) (he : e ∈ M) : f e ∈ S ∧ g (f e) = Sym2.map ρ (g e) := by
    by_cases hx : e ∈ A a
    · obtain ⟨r,_,rfl⟩ := mem_image.mp hx
      rw [hf]
      exact ⟨(hc _).1,by rw [(hc _).2,(hc _).2,Sym2.map_mk,hv,hv,rot_ev]⟩
    · obtain ⟨h1,h2⟩ := hfix _ (mem_sdiff.mpr ⟨he,hx⟩)
      rw [h1]
      have hd' := hd _ (hM.1 he)
      refine ⟨hM.1 he,?_⟩
      rw [hd',Sym2.map_mk,h2 _ (by rw [hd']; simp),h2 _ (by rw [hd']; simp)]
  rw [← moved_set ha hf (fun e h => (hfix e h).1)]
  have hr e he := (rel e he).2
  refine ⟨pm_relabel ho hp (fun i => hcover ▸ mem_map.mpr ⟨i,mem_univ _,rfl⟩)
    hM (fun e he => (rel e he).1) hr,?_⟩
  have hi := wt_reindex hg ho hd π hM
  rw [hs] at hi
  have hw : Wt g p dir M = (-1:ℤ)^count c a dir * Wt g o dir (M.map f.toEmbedding) := by
    unfold Wt
    rw [ms_relabel hp hr, change_prod hm hg hc hd hM ha hcover hp hv hf hfix]
    ring
  have h : Wt g o dir M = -((-1:ℤ)^count c a dir * Wt g o dir (M.map f.toEmbedding)) := by
    rw [← hw, hi]
    ring
  rw [h, neg_mul, mul_assoc, sq_wt, pow_succ]
  ring
end RotateMatch
end

open Finset LecCross
open scoped Classical
noncomputable section
namespace RotateMatch
variable {V E : Type} {g : E → Sym2 V} {S M N : Finset E}
  {m n k : ℕ} {o : Fin n ↪ V} {dir : E → V × V}

abbrev Free (g : E → Sym2 V) (S M N : Finset E) (v : V) :=
  v ∈ Act g S ∧ ∀ e ∈ M, e ∈ N → v ∉ g e
lemma free_swap {v : V} (h : Free g S M N v) : Free g S N M v :=
  ⟨h.1,fun e he he' => h.2 e he' he⟩
lemma vertex_of (p : Sym2 V) : ∃ v, v ∈ p := by
  induction p using Sym2.inductionOn with
  | _ x y => exact ⟨x,by simp⟩
lemma diff_free (hM : PM g S M) {e : E} (he : e ∈ M) (hn : e ∉ N)
    {v : V} (hv : v ∈ g e) : Free g S M N v := by
  refine ⟨vertex.mpr ⟨e,hM.1 he,hv⟩,?_⟩
  intro f hf hf' hv'
  exact hn ((pm_one hM hf he hv' hv) ▸ hf')
lemma has_diff (hM : PM g S M) (hN : PM g S N) (hne : M ≠ N) :
    ∃ e ∈ M, e ∉ N := by
  apply not_subset.mp
  intro hs
  apply hne
  apply Subset.antisymm hs
  intro e he
  obtain ⟨v,hv⟩ := vertex_of (g e)
  obtain ⟨f,hf,hv'⟩ := hM.2.2 _ (vertex.mpr ⟨e,hN.1 he,hv⟩)
  rwa [pm_one hN he (hs hf) hv hv']
lemma step_out (hM : PM g S M) {v : V} (hv : Free g S M N v) :
    ∃ w e, Free g S M N w ∧ e ∈ M \ N ∧ g e = s(v,w) := by
  obtain ⟨e,he,h⟩ := hM.2.2 _ hv.1
  have hn : e ∉ N := fun hn => hv.2 e he hn h
  exact ⟨_,e,diff_free hM he hn (Sym2.other_mem h),mem_sdiff.mpr ⟨he,hn⟩,
    (Sym2.other_spec h).symm⟩
def band (M N : Finset E) (i : ℕ) := if i % 2 = 0 then M \ N else N \ M
abbrev Walk (g : E → Sym2 V) (M N : Finset E) (v : ℕ → V) (b : ℕ → E) :=
  ∀ i, b i ∈ band M N i ∧ g (b i) = s(v i,v (i+1))
lemma walk_exists (hM : PM g S M) (hN : PM g S N) (hne : M ≠ N) :
    ∃ v b, Walk g M N v b ∧ ∀ i, v i ∈ Act g S := by
  obtain ⟨e,he,hn⟩ := has_diff hM hN hne
  obtain ⟨x,hx⟩ := vertex_of (g e)
  let D := {v // Free g S M N v}
  have h (i : ℕ) (u : D) : ∃ (w : D) (f : E), f ∈ band M N i ∧ g f = s(u.val,w.val) := by
    unfold band
    split
    · obtain ⟨y,f,hy,hf,hg⟩ := step_out hM u.property
      exact ⟨⟨y,hy⟩,f,hf,hg⟩
    · obtain ⟨y,f,hy,hf,hg⟩ := step_out hN (free_swap u.property)
      exact ⟨⟨y,free_swap hy⟩,f,hf,hg⟩
  choose nextV tag htag using h
  let w : ℕ → D := Nat.rec ⟨x,diff_free hM he hn hx⟩ nextV
  exact ⟨fun i => (w i).val, fun i => tag i (w i),fun i => htag i (w i),
    fun i => (w i).property.1⟩
end RotateMatch
end

open Finset LecCross
open scoped Classical
noncomputable section
namespace RotateMatch
variable {V E : Type} {g : E → Sym2 V} {S M N : Finset E}
  {m n k : ℕ} {o : Fin n ↪ V} {dir : E → V × V}
variable {v : ℕ → V} {b : ℕ → E}

lemma shortest (hv : ∀ i, v i ∈ Act g S) :
    ∃ d t : ℕ, 0 < d ∧ v t = v (t+d) ∧
      ∀ i j, i < j → v i = v j → d ≤ j-i := by
  let P (d : ℕ) := 0 < d ∧ ∃ t, v t = v (t+d)
  have h : ∃ d, P d := by
    obtain ⟨a,b,hne,hab⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun i : ℕ => (⟨v i,hv i⟩ : ↥(Act g S)))
    have he : v a = v b := congrArg Subtype.val hab
    rcases lt_or_gt_of_ne hne with hl|hl
    · exact ⟨b-a, by omega,a,by rwa [Nat.add_sub_of_le hl.le]⟩
    · exact ⟨a-b, by omega,b,by rw [Nat.add_sub_of_le hl.le,he]⟩
  obtain ⟨hd,t,ht⟩ := Nat.find_spec h
  refine ⟨_,t,hd,ht,?_⟩
  intro i j hij h'
  exact Nat.find_min' h ⟨by omega,i,by rwa [Nat.add_sub_of_le hij.le]⟩
lemma same_end (hM : PM g S M) (hN : PM g S N) {i j : ℕ} {e f : E}
    {x y z : V} (hi : e ∈ band M N i) (hj : f ∈ band M N j) (hij : i % 2 = j % 2)
    (he : g e = s(x,y)) (hf : g f = s(x,z)) : y = z := by
  have hx : x ∈ g e := by rw [he]; simp
  have hx' : x ∈ g f := by rw [hf]; simp
  have h : e = f := by
    unfold band at hi hj
    rw [hij] at hi
    by_cases hb : j % 2 = 0
    · rw [if_pos hb] at hi hj
      exact pm_one hM (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1 hx hx'
    · rw [if_neg hb] at hi hj
      exact pm_one hN (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1 hx hx'
  subst f
  rcases Sym2.eq_iff.mp (he.symm.trans hf) with h|h
  · exact h.2
  · exact h.2.trans h.1
lemma period (hg : Loop g) (hr : Reg g S k) (hM : PM g S M) (hN : PM g S N)
    (hw : Walk g M N v b) (hv : ∀ i, v i ∈ Act g S) :
    ∃ m t : ℕ, 2 ≤ m ∧ t % 2 = 0 ∧ v t = v (t+2*m) ∧
      ∀ i j, i < j → v i = v j → 2*m ≤ j-i := by
  obtain ⟨d,t,hd,ht,hmin⟩ := shortest hv
  have h1 : 1 < d := by
    by_contra! hh
    have hd' : d = 1 := by omega
    subst d
    apply hg (b t)
    rw [(hw t).2,← ht]
    simp
  have he : d % 2 = 0 := by
    by_contra hn
    have hlast : g (b (t+d-1)) = s(v t,v (t+d-1)) := by
      rw [(hw _).2,show t+d-1+1 = t+d by omega, ← ht, Sym2.eq_swap]
    have hy := same_end hM hN (hw t).1 (hw (t+d-1)).1 (by omega) (hw t).2 hlast
    have hl := hmin _ _ (by omega) hy
    omega
  obtain ⟨u,hu,heq⟩ : ∃ u, u % 2 = 0 ∧ v u = v (u+d) := by
    by_cases hu : t % 2 = 0
    · exact ⟨t,hu,ht⟩
    · have hh : g (b (t+d)) = s(v t,v (t+d+1)) := by rw [(hw _).2,← ht]
      refine ⟨t+1,by omega,?_⟩
      rw [show t+1+d = t+d+1 by omega]
      exact same_end hM hN (hw t).1 (hw (t+d)).1 (by omega) (hw t).2 hh
  have h2 : d ≠ 2 := by
    rintro rfl
    have hx := (hw u).1
    have hy := (hw (u+1)).1
    rw [band,if_pos hu] at hx
    rw [band,if_neg (show (u+1) % 2 ≠ 0 by omega)] at hy
    have hab : g (b u) = g (b (u+1)) := by
      rw [(hw _).2,(hw _).2,show u+1+1 = u+2 by omega,← heq,Sym2.eq_swap]
    have hb := simple hr (hM.1 (mem_sdiff.mp hx).1) (hN.1 (mem_sdiff.mp hy).1) hab
    exact (mem_sdiff.mp hx).2 (hb.symm ▸ (mem_sdiff.mp hy).1)
  refine ⟨d/2,u,by omega,hu,?_,?_⟩
  · rwa [show 2*(d/2) = d by omega]
  · rwa [show 2*(d/2) = d by omega]
end RotateMatch
end

open Finset LecCross
open scoped Classical
noncomputable section
namespace RotateMatch
variable {V E : Type} {g : E → Sym2 V} {S M N : Finset E}
  {m n k : ℕ} {o : Fin n ↪ V} {dir : E → V × V}
variable {c : Fin (2*m) ↪ V} {a : Fin (2*m) → E}
  {p : Fin n ↪ V} {ρ : Equiv.Perm V} {f : Equiv.Perm E}

lemma extraction (hg : Loop g) (hr : Reg g S k) (hM : PM g S M) (hN : PM g S N)
    (hne : M ≠ N) :
    ∃ (m : ℕ) (c : Fin (2*m) ↪ V) (a : Fin (2*m) → E), 2 ≤ m ∧ Frame g S c a ∧
      (∀ r, a (ev r) ∈ M \ N) ∧ (∀ r, a (od r) ∈ N \ M) := by
  obtain ⟨v,b,hw,hv⟩ := walk_exists hM hN hne
  obtain ⟨m,u,hm,hu,heq,hmin⟩ := period hg hr hM hN hw hv
  let c : Fin (2*m) ↪ V := ⟨fun i => v (u+i.val),by
    intro i j h
    change v (u+i.val) = v (u+j.val) at h
    rcases lt_trichotomy i.val j.val with z|z|z
    · have := hmin _ _ (by omega) h
      omega
    · exact Fin.ext z
    · have := hmin _ _ (by omega) h.symm
      omega⟩
  let a := fun i : Fin (2*m) => b (u+i.val)
  refine ⟨m,c,a,hm,?_,?_,?_⟩
  · intro i
    have hi := (hw (u+i.val)).1
    refine ⟨?_,?_⟩
    · unfold band at hi
      split at hi
      · exact hM.1 (mem_sdiff.mp hi).1
      · exact hN.1 (mem_sdiff.mp hi).1
    · change g (b (u+i.val)) = s(v (u+i.val),v (u+(finRotate _ i).val))
      rw [(hw _).2,rot_val]
      split
      · rw [Nat.add_assoc]
      · rw [show u+i.val+1 = u+2*m by omega,← heq,Nat.add_zero]
  · intro r
    have h := (hw (u+2*r.val)).1
    rwa [band,if_pos (show (u+2*r.val) % 2 = 0 by omega)] at h
  · intro r
    have h := (hw (u+(2*r.val+1))).1
    rwa [band,if_neg (show (u+(2*r.val+1)) % 2 ≠ 0 by omega)] at h
lemma closer (hm : 2 ≤ m)
    (ha : ∀ r, a (ev r) ∈ M \ N) (hb : ∀ r, a (od r) ∈ N \ M) :
    (((M \ A a) ∪ B a) \ N).card < (M \ N).card := by
  have sub : ((M \ A a) ∪ B a) \ N ⊆ M \ N := by
    intro e he
    obtain ⟨h,hn⟩ := mem_sdiff.mp he
    rcases mem_union.mp h with h|h
    · exact mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,hn⟩
    · obtain ⟨r,_,rfl⟩ := mem_image.mp h
      exact (hn (mem_sdiff.mp (hb r)).1).elim
  apply card_lt_card
  apply (ssubset_iff_of_subset sub).mpr
  let r : Fin m := ⟨0,by omega⟩
  refine ⟨_,ha r,?_⟩
  intro h
  rcases mem_union.mp (mem_sdiff.mp h).1 with h|h
  · exact (mem_sdiff.mp h).2 (mem_image.mpr ⟨r,mem_univ _,rfl⟩)
  · obtain ⟨t,_,ht⟩ := mem_image.mp h
    exact (mem_sdiff.mp (ha r)).2 (ht ▸ (mem_sdiff.mp (hb t)).1)
lemma constant (hg : Loop g) (hr : Reg g S k) (ho : univ.map o = Act g S)
    (hd : Alt g S dir) {M : Finset E} (hM : PM g S M) (hN : PM g S N) :
    Wt g o dir M = Wt g o dir N := by
  by_cases h : M = N
  · rw [h]
  obtain ⟨m,c,a,hm,hc,ha,hb⟩ := extraction hg hr hM hN h
  have he r := (mem_sdiff.mp (ha r)).1
  obtain ⟨hp,hq⟩ := flip hg ho hd.1 hm hc hM he
  have hodd := hd.2 m hm c a hc ⟨M,hM,he⟩
  rw [pow_succ,hodd.neg_one_pow,neg_mul_neg,one_mul] at hq
  calc
    Wt g o dir M = Wt g o dir M * (Wt g o dir ((M \ A a) ∪ B a) *
      Wt g o dir ((M \ A a) ∪ B a)) := by rw [sq_wt,mul_one]
    _ = Wt g o dir ((M \ A a) ∪ B a) := by rw [← mul_assoc,hq,one_mul]
    _ = Wt g o dir N := constant hg hr ho hd hp hN
termination_by (M \ N).card
decreasing_by exact closer hm ha hb
lemma criterion (hg : Loop g) (hr : Reg g S k) (ho : univ.map o = Act g S) :
    Uniform g o dir S ↔ Alt g S dir := by
  constructor
  · rintro ⟨hd,hw⟩
    refine ⟨hd,?_⟩
    rintro m hm c a hc ⟨M,hM,ha⟩
    obtain ⟨hp,hq⟩ := flip hg ho hd hm hc hM ha
    rw [hw _ _ hM hp,sq_wt] at hq
    have hev := (neg_one_pow_eq_one_iff_even (show (-1:ℤ) ≠ 1 by decide)).mp hq.symm
    rw [Nat.even_iff] at hev
    rw [Nat.odd_iff]
    omega
  · exact fun ha => ⟨ha.1,fun _ _ => constant hg hr ho ha⟩
end RotateMatch
end

open Finset LecCross
open scoped Classical
noncomputable section
namespace RotateMatch
variable {V E : Type} {g : E → Sym2 V} {S M N : Finset E}
  {m n k : ℕ} {o : Fin n ↪ V} {dir : E → V × V}

variable [Fintype E]
lemma products {s : ℤ} (h : ∀ M, PM g S M → Wt g o dir M = s) :
    (∀ F ∈ Facts g S k, (∏ M ∈ F, MS g o M) = s^k * ∏ e ∈ S, OS o dir e) ∧
    PF g o S k = s^k * (∏ e ∈ S, OS o dir e) * ((Facts g S k).card : ℤ) := by
  have hc (F) (hF : F ∈ Facts g S k) : (∏ M ∈ F, MS g o M) = s^k * ∏ e ∈ S, OS o dir e := by
    obtain ⟨hk,hu,hM,hd⟩ := facts_iff.mp hF
    have hd' : (F : Set (Finset E)).PairwiseDisjoint id := by
      intro M hm N hn hne
      exact hd M hm N hn hne
    calc
      _ = ∏ M ∈ F, (s * ∏ e ∈ M, OS o dir e) := by
        refine prod_congr rfl ?_
        intro M hm
        rw [← h M (hM M hm),Wt,mul_assoc,sq_os,mul_one]
      _ = _ := by
        rw [prod_mul_distrib,prod_const,hk,← hu,prod_biUnion hd']
        rfl
  refine ⟨hc,?_⟩
  unfold PF factorizationSign
  rw [sum_congr rfl hc, sum_const, nsmul_eq_mul, mul_comm]
lemma abs_total (k : ℕ) (h : Uniform g o dir S) :
    (PF g o S k).natAbs = (Facts g S k).card := by
  obtain ⟨s,h1,hc⟩ : ∃ s : ℤ, s.natAbs = 1 ∧ ∀ M, PM g S M → Wt g o dir M = s := by
    by_cases ha : ∃ M, PM g S M
    · obtain ⟨M,hm⟩ := ha
      refine ⟨Wt g o dir M,?_,fun N hn => h.2 N M hn hm⟩
      have hos (e) : (OS o dir e).natAbs = 1 := by unfold OS; split <;> decide
      simp [Wt,MS,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_prod,hos]
    · exact ⟨1,rfl,fun M hm => (ha ⟨M,hm⟩).elim⟩
  have hos (e) : (OS o dir e).natAbs = 1 := by unfold OS; split <;> decide
  rw [(products (k := k) hc).2]
  simp [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_prod,hos,h1]
lemma factors_exist (hs : S.Nonempty) (hr : Reg g S k) {C : E → ℕ}
    (hc : ∀ e ∈ S, ∀ f ∈ S, Adj g e f → C e ≠ C f) (hk : (S.image C).card ≤ k) :
    (Facts g S k).Nonempty := by
  obtain ⟨j⟩ : Nonempty (↥(S.image C) ↪ Fin k) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hk)
  let paint : ↥S → Fin k := fun e => j ⟨C e.val,mem_image_of_mem C e.property⟩
  have hp : Good g paint := by
    intro v e he f hf hef
    apply Subtype.ext
    by_contra h
    have eq : C e.val = C f.val := congrArg Subtype.val (j.injective hef)
    exact hc e.val e.property f.val f.property
      ⟨h,v,(mem_filter.mp he).2,(mem_filter.mp hf).2⟩ eq
  obtain ⟨e,he⟩ := hs
  obtain ⟨v,hv⟩ := vertex_of (g e)
  exact ⟨_,groups hr hp ⟨v,vertex.mpr ⟨e,he,hv⟩⟩⟩
end RotateMatch
end

open Finset LecCross
open scoped Classical
noncomputable section
namespace RotateMatch
variable {V E : Type} {g : E → Sym2 V} {S M N : Finset E}
  {m n k : ℕ} {o : Fin n ↪ V} {dir : E → V × V}
variable {c : Fin (2*m) ↪ V} {a : Fin (2*m) → E}
  {p : Fin n ↪ V} {ρ : Equiv.Perm V} {f : Equiv.Perm E}

def next (hm : 2 ≤ m) (i : Fin (2*m)) : Fin (2*m) :=
  ⟨(i.val + 1) % (2 * m),
    Nat.mod_lt _ (Nat.mul_pos Nat.zero_lt_two (Nat.lt_of_lt_of_le Nat.zero_lt_two hm))⟩
lemma next_eq (hm : 2 ≤ m) (i : Fin (2*m)) : next hm i = finRotate _ i :=
  Fin.ext (rot_mod i).symm
abbrev AltOriginal (g : E → Sym2 V) (S : Finset E) (d : E → V × V) :=
  Orient g S d ∧ ∀ (m : ℕ) (hm : 2 ≤ m) (c : Fin (2*m) ↪ V) (a : Fin (2*m) → E),
    (∀ i, a i ∈ S ∧ g (a i) = s(c i,c (next hm i))) →
    (∃ M, PM g S M ∧ ∀ r, a (ev r) ∈ M) →
    Odd (univ.filter (fun i => d (a i) = (c i,c (next hm i)))).card
lemma equiv_alt : AltOriginal g S dir ↔ Alt g S dir := by
  simp only [AltOriginal, next_eq, Alt, Frame, count]
lemma flip_original (hg : Loop g) (ho : univ.map o = Act g S) (hd : Orient g S dir)
    (hm : 2 ≤ m) (hc : ∀ i, a i ∈ S ∧ g (a i) = s(c i,c (next hm i)))
    (hM : PM g S M) (ha : ∀ r, a (ev r) ∈ M) :
    PM g S ((M \ A a) ∪ B a) ∧
      Wt g o dir M * Wt g o dir ((M \ A a) ∪ B a) =
      (-1:ℤ)^((univ.filter (fun i => dir (a i) = (c i,c (next hm i)))).card + 1) := by
  simp only [next_eq] at hc ⊢
  exact flip hg ho hd hm hc hM ha
end RotateMatch
end

open Finset LecCross RotateMatch
theorem Conjectures.ListEdgeColouring.PfaffianOrientationConstantSignFactorizations : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Lists : Type := E → Finset ℕ
    let Color : Type := E → ℕ
    let Loop : Prop := ∀ e, ¬ (ends e).IsDiag
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Fits : SetE → Lists → Color → Prop := fun S L c => Proper S c ∧ ∀ e ∈ S, c e ∈ L e
    let Sol : SetE → Lists → Prop := fun S L => ∃ c, Fits S L c
    let Plain : SetE → ℕ → Prop := fun S k => ∃ c, Proper S c ∧ (S.image c).card ≤ k
    let Exact : SetE → ℕ → Lists → Prop := fun S k L => ∀ e ∈ S, (L e).card = k
    let Star : SetE → V → SetE := fun S v => S.filter (fun e => v ∈ ends e)
    let Par : SetE → E → SetE := fun S e => S.filter (fun f => ends f = ends e)
    let Full : SetE → ℕ → E → Prop := fun S k e => (Par S e).card = 1 ∧ ∀ v ∈ ends e, (Star S v).card = k
    let Reg : SetE → ℕ → Prop := fun S k => ∀ e ∈ S, Full S k e
    let ActV : SetE → Finset V := fun S => S.biUnion (fun e => (ends e).toFinset)
    let IsPM : SetE → SetE → Prop := fun S M =>
      M ⊆ S ∧ (∀ e ∈ M, ∀ f ∈ M, ¬ Adj e f) ∧ ∀ v ∈ ActV S, ∃ e ∈ M, v ∈ ends e
    let OneFacts : SetE → ℕ → Finset (Finset SetE) := fun S k =>
      Finset.univ.filter (fun F : Finset SetE =>
        F.card = k ∧ F.biUnion id = S ∧ (∀ M ∈ F, IsPM S M) ∧
        ∀ M ∈ F, ∀ N ∈ F, M ≠ N → Disjoint M N)
    let CrossPair {n : ℕ} (ord : Fin n ↪ V) (P : Finset E) : Prop :=
      ∃ a b c d : Fin n, a < b ∧ b < c ∧ c < d ∧
        ∃ e ∈ P, ∃ f ∈ P, ends e = s(ord a, ord c) ∧ ends f = s(ord b, ord d)
    let MatchSgn {n : ℕ} (ord : Fin n ↪ V) (M : SetE) : ℤ :=
      (-1 : ℤ) ^ ((M.powersetCard 2).filter (CrossPair ord)).card
    let PfaffSum {n : ℕ} (ord : Fin n ↪ V) (S : SetE) (k : ℕ) : ℤ :=
      ∑ F ∈ OneFacts S k, ∏ M ∈ F, MatchSgn ord M
    let IsOrient : SetE → (E → V × V) → Prop := fun S dir =>
      ∀ e ∈ S, ends e = s((dir e).1, (dir e).2)
    let OrdSgn {n : ℕ} (ord : Fin n ↪ V) (dir : E → V × V) (e : E) : ℤ :=
      if ∃ i j : Fin n, i < j ∧ ord i = (dir e).1 ∧ ord j = (dir e).2 then 1 else -1
    let MatchWt {n : ℕ} (ord : Fin n ↪ V) (dir : E → V × V) (M : SetE) : ℤ :=
      MatchSgn ord M * ∏ e ∈ M, OrdSgn ord dir e
    let PfaffOrient {n : ℕ} (ord : Fin n ↪ V) (S : SetE) (dir : E → V × V) : Prop :=
      IsOrient S dir ∧ ∀ M₁ M₂ : SetE, IsPM S M₁ → IsPM S M₂ →
        MatchWt ord dir M₁ = MatchWt ord dir M₂
    let AltOdd : SetE → (E → V × V) → Prop := fun S dir =>
      IsOrient S dir ∧
      ∀ (m : ℕ) (hm : 2 ≤ m) (cyc : Fin (2 * m) ↪ V) (ec : Fin (2 * m) → E),
        (∀ i : Fin (2 * m), ec i ∈ S ∧
          ends (ec i) = s(cyc i, cyc ⟨(i.val + 1) % (2 * m),
            Nat.mod_lt _ (Nat.mul_pos Nat.zero_lt_two (Nat.lt_of_lt_of_le Nat.zero_lt_two hm))⟩)) →
        (∃ M : SetE, IsPM S M ∧
          ∀ r : Fin m, ec ⟨2 * r.val, Nat.mul_lt_mul_of_pos_left r.isLt Nat.zero_lt_two⟩ ∈ M) →
        Odd (Finset.univ.filter (fun i : Fin (2 * m) =>
          dir (ec i) = (cyc i, cyc ⟨(i.val + 1) % (2 * m),
            Nat.mod_lt _ (Nat.mul_pos Nat.zero_lt_two (Nat.lt_of_lt_of_le Nat.zero_lt_two hm))⟩))).card
    (Loop →
      ((∀ (S : SetE) (k n : ℕ) (ord : Fin n ↪ V) (dir : E → V × V),
        Reg S k → Even n → Finset.univ.map ord = ActV S → IsOrient S dir →
        ((∀ (m : ℕ) (hm : 2 ≤ m) (cyc : Fin (2 * m) ↪ V) (ec : Fin (2 * m) → E) (M : SetE),
          (∀ i : Fin (2 * m), ec i ∈ S ∧
            ends (ec i) = s(cyc i, cyc ⟨(i.val + 1) % (2 * m),
              Nat.mod_lt _ (Nat.mul_pos Nat.zero_lt_two (Nat.lt_of_lt_of_le Nat.zero_lt_two hm))⟩)) →
          IsPM S M →
          (∀ r : Fin m, ec ⟨2 * r.val, Nat.mul_lt_mul_of_pos_left r.isLt Nat.zero_lt_two⟩ ∈ M) →
          let evenE : SetE :=
            Finset.univ.image (fun r : Fin m =>
              ec ⟨2 * r.val, Nat.mul_lt_mul_of_pos_left r.isLt Nat.zero_lt_two⟩)
          let oddE : SetE :=
            Finset.univ.image (fun r : Fin m =>
              ec ⟨2 * r.val + 1,
                Nat.lt_of_lt_of_le (Nat.lt_succ_self (2 * r.val + 1)) (Nat.mul_le_mul_left 2 r.isLt)⟩)
          let M₂ : SetE := (M \ evenE) ∪ oddE
          let fwd : ℕ := (Finset.univ.filter (fun i : Fin (2 * m) =>
            dir (ec i) = (cyc i, cyc ⟨(i.val + 1) % (2 * m),
              Nat.mod_lt _ (Nat.mul_pos Nat.zero_lt_two (Nat.lt_of_lt_of_le Nat.zero_lt_two hm))⟩))).card
          IsPM S M₂ ∧ MatchWt ord dir M * MatchWt ord dir M₂ = (-1 : ℤ) ^ (fwd + 1)) ∧
         (PfaffOrient ord S dir ↔ AltOdd S dir))) ∧
       (∀ (S : SetE) (k n : ℕ) (ord : Fin n ↪ V) (dir : E → V × V),
        Reg S k → Even n → Finset.univ.map ord = ActV S → PfaffOrient ord S dir →
        (PfaffSum ord S k).natAbs = (OneFacts S k).card ∧
        ∀ s₀ : ℤ, (∀ M : SetE, IsPM S M → MatchWt ord dir M = s₀) →
          (∀ F ∈ OneFacts S k,
            ∏ M ∈ F, MatchSgn ord M = s₀ ^ k * ∏ e ∈ S, OrdSgn ord dir e) ∧
          PfaffSum ord S k =
            s₀ ^ k * (∏ e ∈ S, OrdSgn ord dir e) * ((OneFacts S k).card : ℤ)) ∧
       (∀ (S : SetE) (k n : ℕ) (ord : Fin n ↪ V) (dir : E → V × V),
        S.Nonempty → Reg S k → Even n → Finset.univ.map ord = ActV S →
        Plain S k → (PfaffOrient ord S dir ∨ AltOdd S dir) →
        PfaffSum ord S k ≠ 0 ∧ ∀ L : Lists, Exact S k L → Sol S L)))) := by
  classical
  intro V E inst g
  dsimp only
  intro hg
  refine ⟨?_,?_,?_⟩
  · intro S k n o dir hr _ ho hd
    refine ⟨?_,?_⟩
    · intro m hm c a M hc hM ha
      exact flip_original (c := c) (a := a) (M := M) (dir := dir) hg ho hd hm hc hM ha
    · exact (criterion (dir := dir) hg hr ho).trans equiv_alt.symm
  · intro S k n o dir _ _ _ h
    exact ⟨abs_total (dir := dir) (o := o) (g := g) (S := S) k h,
      fun s hs => products (dir := dir) (o := o) (g := g) (S := S) (k := k) (s := s) hs⟩
  · intro S k n o dir hs hr _ ho plain hp
    obtain ⟨C,hc,hk⟩ := plain
    have h : Uniform g o dir S := by
      rcases hp with h|h
      · exact h
      · exact (criterion hg hr ho).mpr (equiv_alt.mp h)
    have hn : PF g o S k ≠ 0 := by
      intro hzero
      have hn' := card_ne_zero.mpr (factors_exist (g := g) (C := C) hs hr hc hk)
      rw [← abs_total k h,hzero] at hn'
      exact hn' rfl
    exact ⟨hn,paint_lists hg ho hr hn⟩
