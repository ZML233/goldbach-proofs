import Conjectures.Cuts.Refutec8d516a337fe1c53232ac2a3.Spines

/- SPDX-License-Identifier: Apache-2.0

Label changes and the standard copy of the tree. Change labels at zero
and just after ordinary letters. All arrivals along limits keep the
distinguished zero label, including arrivals at a limit ray index.
-/

open Set Filter Function Ordinal Cardinal Topology
open scoped Classical Ordinal Cardinal
noncomputable section
namespace BranchSpace

namespace K

variable {x y z u v : K} {i j : O} {d : D}

def Mobile (x : K) (i : O) :=
  i = 0 ∨ ∃ j, i = j+1 ∧ ∃ n, (x.w j).2 = .inl n

theorem Mobile.short (h : x.Mobile i) : ¬Long i := by
  rcases h with rfl|⟨j,rfl,_⟩
  · exact not_long_zero
  exact not_long_succ j

theorem mobile_iff (h : ∀ j < i, (x.w j).2 = (y.w j).2) :
    x.Mobile i ↔ y.Mobile i := by
  refine or_congr Iff.rfl (exists_congr fun j => and_congr_right fun e => ?_)
  have hj : j < i := e.symm ▸ Order.lt_succ j
  rw [h j hj]

theorem Through.mobile (h : Through u x) (l : i ≤ u.len) :
    x.Mobile i ↔ u.Mobile i :=
  mobile_iff (fun _ hj => congrArg Prod.snd (h.2 _ (hj.trans_le l)))

theorem Mobile.open_level (h : u.Mobile u.len) : IsClopen u.Level := by
  rcases h with e|⟨j,e,n,hn⟩
  · have a : u.Level = Set.univ := eq_univ_of_forall fun z =>
      ⟨by rw [e]; exact bot_le,fun _ g => (not_lt_zero (e ▸ g)).elim⟩
    rw [a]
    exact isClopen_univ
  have hj : j < u.len := e.symm ▸ Order.lt_succ j
  have b : u.Level = Exact (u.headAt j hj.le) (.inl n) := by
    rw [← hn,← tracks_exact _ hj]
    ext z
    exact ⟨fun g => ⟨hj.trans_le g.1,fun _ l => g.2 _ (l.trans_lt hj)⟩,
      fun g => ⟨e.trans_le (Order.succ_le_iff.mpr g.1),
        fun _ l => g.2 _ (Order.lt_succ_iff.mp (l.trans_eq e))⟩⟩
  rw [b]
  exact clopen_ord _ _

def moved (e : C ≃ₜ C) (x : K) (i : O) : C :=
  if x.Mobile i then e (x.w i).1 else (x.w i).1

theorem moved_long (e : C ≃ₜ C) (x : K) (h : Long i) : moved e x i = 0 :=
  (ite_eq_right (fun g => g.short h)).trans (x.ok i h).1

def twist (e : C ≃ₜ C) (x : K) : K :=
  pack x.len (fun i => (moved e x i,(x.w i).2)) (moved e x x.len)
    (fun i _ h => ⟨moved_long e x h,(x.ok i h).2⟩) (moved_long e x)
    x.valid

theorem twist_len (e : C ≃ₜ C) (x : K) : (twist e x).len = x.len := rfl

theorem twist_end (e : C ≃ₜ C) (x : K) :
    (twist e x).endLab = moved e x x.len := by simp [twist,pack,endLab]

theorem twist_w (e : C ≃ₜ C) (h : i ≤ x.len) :
    (twist e x).w i = (moved e x i,(x.w i).2) := by
  rcases h.eq_or_lt with rfl|h
  · rw [← twist_len e x,end_eq,twist_end,twist_len,x.last]
  exact ite_eq_left h

theorem twist_snd (e : C ≃ₜ C) (x : K) (i : O) : ((twist e x).w i).2 = (x.w i).2 := by
  rcases le_or_gt i x.len with hi|hi
  · rw [twist_w e hi]
  rw [x.pad _ hi,(twist e x).pad _ hi]

theorem twist_mobile (e : C ≃ₜ C) (x : K) (i : O) :
    (twist e x).Mobile i ↔ x.Mobile i :=
  mobile_iff (fun _ _ => twist_snd e x _)

theorem twist_free (e : C ≃ₜ C) : (twist e x).free ↔ x.free := by
  have hn : nums (twist e x).w = nums x.w := funext fun i => congrArg num (twist_snd e x i)
  rw [free,hn]
  rfl

theorem twist_first (e : C ≃ₜ C) (x : K) : (twist e x).first = e x.first := by
  rw [first,twist_w e (show 0 ≤ x.len from bot_le)]
  exact ite_eq_left (Or.inl rfl)

theorem twist_comp (e f : C ≃ₜ C) (x : K) :
    twist f (twist e x) = twist (e.trans f) x := by
  refine ext rfl fun i hi => ?_
  change i ≤ x.len at hi
  rw [twist_w (x := twist e x) f hi,twist_w e hi,twist_w _ hi]
  simp only [moved,twist_mobile,twist_w e hi,Homeomorph.trans_apply]
  split <;> rfl

theorem twist_id (x : K) : twist (Homeomorph.refl C) x = x := by
  refine ext rfl fun i hi => ?_
  change i ≤ x.len at hi
  rw [twist_w _ hi]
  simp [moved]

theorem twist_cancel (e : C ≃ₜ C) (x : K) : twist e.symm (twist e x) = x := by
  rw [twist_comp,show e.trans e.symm = Homeomorph.refl C from
    Homeomorph.ext fun _ => e.symm_apply_apply _,twist_id]

theorem twist_through (e : C ≃ₜ C) (g : Through u x) : Through (twist e u) (twist e x) := by
  refine ⟨g.1,fun i hi => ?_⟩
  change i < u.len at hi
  rw [twist_w e (hi.le.trans g.1),twist_w e hi.le]
  simp only [moved,g.mobile hi.le,g.2 _ hi]

theorem twist_through_iff (e : C ≃ₜ C) : Through (twist e u) (twist e x) ↔ Through u x :=
  ⟨fun g => by simpa only [twist_cancel] using twist_through e.symm g,twist_through e⟩

theorem twist_fst_iff (e : C ≃ₜ C) (h : Through u x) :
    ((twist e x).w u.len).1 = (twist e u).endLab ↔ (x.w u.len).1 = u.endLab := by
  rw [twist_w e h.1,twist_end]
  simp only [moved,h.mobile le_rfl,endLab]
  split
  · exact e.injective.eq_iff
  exact Iff.rfl

theorem twist_cap (e : C ≃ₜ C) (u : K) (d : D) :
    (twist e) ⁻¹' Cap (twist e u) d = Cap u d := by
  ext x
  simp only [mem_preimage,mem_cap,twist_through_iff,twist_len,twist_snd]
  exact and_congr_right fun h => and_congr_right fun _ =>
    and_congr (twist_fst_iff e h) Iff.rfl


theorem twist_read (e : C ≃ₜ C) (u : K) :
    Continuous fun x => read (twist e u) (twist e x) := by
  by_cases hu : Mobile u u.len
  · have eq : (fun x => read (twist e u) (twist e x)) =
        u.Level.indicator (e ∘ read u) := by
      funext x
      by_cases h : Through u x
      · rw [read_at (twist_through e h),twist_len,twist_w e h.1,
          indicator_of_mem (show x ∈ Level u from h),comp_apply,read_at h]
        exact ite_eq_left ((h.mobile le_rfl).mpr hu)
      · rw [read_none (mt (twist_through_iff e).mp h),indicator_of_notMem
          (show x ∉ Level u from h)]
    rw [eq]
    exact hu.open_level.continuous_indicator (e.continuous.comp (read_cont _))
  have eq : (fun x => read (twist e u) (twist e x)) = read u := by
    funext x
    by_cases h : Through u x
    · rw [read_at (twist_through e h),twist_len,twist_w e h.1,read_at h]
      exact ite_eq_right (mt (h.mobile le_rfl).mp hu)
    rw [read_none (mt (twist_through_iff e).mp h),read_none h]
  rw [eq]
  exact read_cont _

theorem twist_cont (e : C ≃ₜ C) : Continuous (twist e) := by
  have sur : Surjective (twist e) := fun x => ⟨twist e.symm x, twist_cancel e.symm x⟩
  apply cont_tests
  · intro v
    obtain ⟨u,rfl⟩ := sur v
    exact twist_read _ _
  · intro v d
    obtain ⟨u,rfl⟩ := sur v
    rw [twist_cap]
    exact clopen_cap _ _

def changeLabel (e : C ≃ₜ C) : K ≃ₜ K where
  toFun := twist e
  invFun := twist e.symm
  left_inv := twist_cancel e
  right_inv := twist_cancel e.symm
  continuous_toFun := twist_cont e
  continuous_invFun := twist_cont e.symm

def T (p : C) : K ≃ₜ K := changeLabel (Homeomorph.addRight p)

theorem T_add (p q : C) (x : K) : T q (T p x) = T (p+q) x := by
  have e : (Homeomorph.addRight p).trans (Homeomorph.addRight q) =
      Homeomorph.addRight (p+q) := Homeomorph.ext fun z => add_assoc z p q
  exact (twist_comp _ _ x).trans (congrArg (fun t => twist t x) e)

theorem T_zero (x : K) : T 0 x = x := by
  have e : Homeomorph.addRight (0 : C) = Homeomorph.refl C :=
    Homeomorph.ext fun z => add_zero z
  exact (congrArg (fun t => twist t x) e).trans (twist_id x)

theorem T_neg (p : C) (x : K) : T (-p) (T p x) = x := by
  rw [T_add,add_neg_cancel,T_zero]

theorem T_neg' (p : C) (x : K) : T p (T (-p) x) = x := by
  rw [T_add,neg_add_cancel,T_zero]

theorem T_first (p : C) (x : K) : (T p x).first = x.first+p :=
  twist_first _ _

theorem T_free (p : C) : (T p x).free ↔ x.free := twist_free _


theorem wing_len {h : u.free} {n : ℕ} (x : K) :
    (u.wing h n x).len = u.len+1+x.len := rfl

theorem wing_head {h : u.free} {n : ℕ} (x : K) :
    u.wing h n x ∈ Wings u n := Chart.mem _ x

theorem wing_w {h : u.free} {n : ℕ} (x : K) (i : O) :
    (u.wing h n x).w (u.len+1+i) = x.w i :=
  graft_w (u := u.child _ (u.legal_ord h n)) (not_long_succ _) x i

theorem wing_mobile {h : u.free} {n : ℕ} (x : K) (i : O) :
    (u.wing h n x).Mobile (u.len+1+i) ↔ x.Mobile i := by
  let a := u.len+1
  have e : 0 < a := (show (0 : O) ≤ u.len from bot_le).trans_lt (Order.lt_succ _)
  by_cases hi : i = 0
  · subst i
    refine iff_of_true (Or.inr ⟨u.len,add_zero _,n,?_⟩) (Or.inl rfl)
    rw [(wing_head (h := h) (n := n) x).2.2]
  constructor
  · rintro (g|⟨j,hj,m,hm⟩)
    · exact ((e.trans_le le_self_add).ne' g).elim
    have l : a ≤ j := by
      have hj' : a < j+1 := (lt_add_of_pos_right _ (pos_of_ne_zero hi)).trans_eq hj
      exact Order.lt_succ_iff.mp hj'
    obtain ⟨k,rfl⟩ : ∃ k, j = a+k := ⟨_,(Ordinal.add_sub_cancel_of_le l).symm⟩
    have eq : i = k+1 := add_left_cancel (hj.trans (add_assoc a k 1))
    refine Or.inr ⟨k,eq,m,?_⟩
    rw [← wing_w (u := u) (h := h) (n := n)]
    exact hm
  · rintro (g|⟨j,rfl,m,hm⟩)
    · exact (hi g).elim
    refine Or.inr ⟨u.len+1+j,(add_assoc _ _ _).symm,m,?_⟩
    rw [wing_w,hm]

theorem twist_wing (e : C ≃ₜ C) (h : u.free) (n : ℕ) (x : K) :
    twist e (u.wing h n x) = (twist e u).wing ((twist_free e).mpr h) n (twist e x) := by
  have hv : twist e (u.wing h n x) ∈ Exact (twist e u) (.inl n) := by
    rw [← cap_ord,← mem_preimage,twist_cap,cap_ord]
    exact wing_head x
  have hw := wing_head (h := (twist_free e).mpr h) (n := n) (twist e x)
  refine ext rfl fun i hi => ?_
  rcases lt_or_ge i (u.len+1) with g|g
  · exact (exact_to_tracks hv hw).2 _ (Order.lt_succ_iff.mp g)
  obtain ⟨j,rfl⟩ : ∃ j, i = u.len+1+j := ⟨_,(Ordinal.add_sub_cancel_of_le g).symm⟩
  have hj : j ≤ x.len := (add_le_add_iff_left (u.len+1)).mp hi
  have k : u.len+1+j ≤ (u.wing h n x).len := hi
  have e2 := wing_w (h := (twist_free e).mpr h) (n := n) (twist e x) j
  rw [twist_len] at e2
  rw [twist_w e k,wing_w x,e2,twist_w e hj]
  simp only [moved,wing_mobile,wing_w]

theorem T_wing (p : C) (h : u.free) (n : ℕ) (x : K) :
    T p (u.wing h n x) = (T p u).wing ((T_free p).mpr h) n (T p x) :=
  twist_wing _ _ _ _


theorem wing_free {h : u.free} {n : ℕ} (x : K) : (u.wing h n x).free ↔ x.free := by
  by_cases e : x.len = 0
  · exact iff_of_true (free_of_short (by rw [wing_len,e,add_zero];exact not_long_succ _))
      (free_of_short (by rw [e];exact not_long_zero))
  apply not_congr
  rw [wing_len]
  exact stop_shift e (fun j _ _ => by rw [nums,wing_w];rfl)

theorem wing_wing {h : u.free} {n : ℕ} (g : x.free) (m : ℕ) (y : K) :
    wing u h n (wing x g m y) = wing (wing u h n x) ((wing_free x).mpr g) m y := by
  let z := u.child (.inl n) (u.legal_ord h n)
  let a := x.child (.inl m) (x.legal_ord g m)
  have hz : ¬Long z.len := not_long_succ _
  have ha : ¬Long a.len := not_long_succ _
  have gg : (z.graft hz x).free := (wing_free (u := u) (h := h) (n := n) x).mpr g
  have he : z.graft hz a = (z.graft hz x).child _ (legal_ord _ gg m) :=
    graft_child hz (x.legal_ord g m) _
  have hs : ¬Long (z.graft hz a).len := by rw [he,child_len];exact not_long_succ _
  change z.graft hz (a.graft ha y) = ((z.graft hz x).child _ (legal_ord _ gg m)).graft (not_long_succ (z.graft hz x).len) y
  rw [graft_assoc hz ha hs]
  congr 1

theorem wing_first_step {h : u.free} {n : ℕ} (x : K) : (u.wing h n x).first = u.first := by
  have e := wing_head (u := u) (h := h) (n := n) x
  rcases (show (0 : O) ≤ u.len from bot_le).eq_or_lt with g|g
  · rw [first,g,e.2.2,first,g]
    rfl
  rw [first,e.1.2 _ g]
  rfl


def encD : D → D
  | .inl k => .inl (code 0 k)
  | .inr j => .inr j

def decD : D → D
  | .inl k => .inl (decode k)
  | .inr j => .inr j

theorem dec_enc (d : D) : decD (encD d) = d := by
  cases d <;> simp [decD,encD,decode_code]

theorem enc_inj : Injective encD := (show LeftInverse decD encD from dec_enc).injective

theorem enc_fits (d e : D) : Fits (encD d) (encD e) ↔ Fits d e := by
  have hi : Injective (code 0) := (show LeftInverse decode (code 0) from decode_code _).injective
  cases d <;> cases e <;> simp [encD,Fits,hi.eq_iff]

def encode (w : Seq) : Seq := fun i => ((w i).1,encD (w i).2)
def unpack (w : Seq) : Seq := fun i => ((w i).1,decD (w i).2)

theorem encode_ok (x : K) (i : O) : Allowed i (encode x.w i) := by
  intro h
  refine ⟨(x.ok i h).1,?_⟩
  obtain ⟨k,hk⟩ := (x.ok i h).2
  exact ⟨code 0 k,by simp [encode,hk,encD]⟩

theorem unpack_ok (x : K) (i : O) : Allowed i (unpack x.w i) := by
  intro h
  refine ⟨(x.ok i h).1,?_⟩
  obtain ⟨k,hk⟩ := (x.ok i h).2
  exact ⟨decode k,by simp [unpack,hk,decD]⟩

theorem encode_valid (x : K) (i : O) (hi : i ≤ x.len) : ¬Stop (nums (encode x.w)) i := by
  by_cases e : i = 0
  · exact fun h => not_long_zero (e ▸ h.is_long)
  have h (j : O) (_ : j < i) (g : Long j) :
      ∃ k, nums (encode x.w) (0+j) = code k (nums x.w j) := by
    obtain ⟨n,hn⟩ := (x.ok j g).2
    exact ⟨0,by simp [nums,encode,encD,num,hn]⟩
  simpa only [zero_add] using stop_code e (a := 0) h
    (fun j hj => x.valid _ (hj.trans_le hi))

def core (x : K) : K :=
  pack x.len (encode x.w) x.endLab (fun i _ => encode_ok x i) x.lab_long
    (fun i hi => encode_valid x i hi.le)

theorem core_len (x : K) : x.core.len = x.len := rfl
theorem core_end (x : K) : x.core.endLab = x.endLab := by simp [endLab,core,pack]
theorem core_w (h : i < x.len) :
    x.core.w i = ((x.w i).1,encD (x.w i).2) := ite_eq_left h

theorem core_lab (h : i ≤ x.len) : (x.core.w i).1 = (x.w i).1 := by
  rcases h.eq_or_lt with rfl|h
  · exact core_end _
  rw [core_w h]

theorem core_first (x : K) : x.core.first = x.first :=
  core_lab (show 0 ≤ x.len from bot_le)

theorem core_free (x : K) : x.core.free := by
  apply mt _ (encode_valid x x.len le_rfl)
  exact (stop_congr (fun j hj _ => by rw [nums,core_w (x := x) hj];rfl)).mp

theorem core_through : Through u.core x.core ↔ Through u x := by
  constructor
  · intro h
    refine ⟨h.1,fun j hj => ?_⟩
    have g := h.2 j hj
    rw [core_w hj,core_w (hj.trans_le (show u.len ≤ x.len from h.1))] at g
    exact Prod.ext (Prod.mk.inj g).1 (enc_inj (Prod.mk.inj g).2)
  · intro h
    refine ⟨h.1,fun j hj => ?_⟩
    change j < u.len at hj
    rw [core_w hj,core_w (hj.trans_le h.1),h.2 _ hj]

theorem core_inj : Injective core := by
  intro x y h
  have e : Through x y := core_through.mp (h ▸ self x.core)
  exact (e.same (show x.core.len = y.core.len from congrArg len h) (by rw [← core_end y,← core_end x,h])).symm

theorem core_read (x u : K) : read u.core x.core = read u x := by
  by_cases h : Through u x
  · rw [read_at (core_through.mpr h),read_at h]
    exact core_lab h.1
  rw [read_none (mt core_through.mp h),read_none h]

theorem core_cap (x u : K) (d : D) : x.core ∈ Cap u.core (encD d) ↔ x ∈ Cap u d := by
  rw [mem_cap,mem_cap,core_through,core_len,core_len,core_end]
  refine and_congr_right fun _ => and_congr_right fun h => ?_
  rw [core_w h]
  exact and_congr Iff.rfl (enc_fits _ _)


theorem core_mobile (h : i ≤ x.len) : x.core.Mobile i ↔ x.Mobile i := by
  refine or_congr Iff.rfl (exists_congr fun j => and_congr_right fun e => ?_)
  have hj : j < x.len := Order.succ_le_iff.mp (e.symm.trans_le h)
  rw [core_w hj]
  cases hh : (x.w j).2 <;> simp [encD]

theorem twist_core (e : C ≃ₜ C) (x : K) : twist e x.core = (twist e x).core := by
  refine ext rfl fun i hi => ?_
  change i ≤ x.len at hi
  have hh : (twist e x.core).w i = (moved e x i,(x.core.w i).2) := by
    rw [twist_w e (show i ≤ x.core.len from hi)]
    simp only [moved,core_mobile hi,core_lab hi]
  rw [hh]
  rcases hi.eq_or_lt with rfl|hi
  · rw [← core_len x,x.core.last,core_len,← twist_len e x,← core_len (twist e x),
      end_eq,core_end,twist_end,core_len,twist_len]
  rw [core_w (show i < (twist e x).len from hi),core_w hi,twist_w e hi.le]

theorem T_core (p : C) (x : K) : T p x.core = (T p x).core := twist_core _ _


def Reserved (P : Prop) (n : ℕ) := P → ∀ k, n ≠ code 0 k

def orderReserved (P : Prop) : ℕ ≃ {n : ℕ // Reserved P n} := by
  have g (i : ℕ) : Reserved P (2*i) := by
    intro _ k e
    have := code_odd 0 k
    omega
  let f : ℕ → {n : ℕ // Reserved P n} := fun i => ⟨2*i,g i⟩
  have hi : Injective f := by
    intro i j h
    have e : 2*i = 2*j := congrArg Subtype.val h
    omega
  let := Infinite.of_injective f hi
  exact nonempty_equiv_of_countable.some

def slot (u : K) (j : ℕ) := (orderReserved u.free j).val

theorem reserved (u : K) (j : ℕ) : Reserved u.free (u.slot j) :=
  (orderReserved u.free j).property

theorem slot_inj (u : K) : Injective u.slot :=
  Subtype.val_injective.comp (orderReserved u.free).injective

theorem slot_surj {n : ℕ} (h : Reserved u.free n) : ∃ j, u.slot j = n :=
  ⟨_,congrArg Subtype.val ((orderReserved u.free).apply_symm_apply ⟨n,h⟩)⟩

theorem T_slot (p : C) (u : K) (j : ℕ) : slot (T p u) j = slot u j :=
  congrArg (fun P => (orderReserved P j).val) (propext (T_free p))

def Qset (u : K) (j : ℕ) := Wings u.core (u.slot j)

def Q (u : K) (j : ℕ) : Chart K (Qset u j) :=
  wing u.core (core_free u) (slot u j)

theorem Q_clopen (u : K) (j : ℕ) : IsClopen (u.Qset j) := clopen_ord _ _

theorem T_Q (p : C) (u : K) (j : ℕ) (x : K) : T p (Q u j x) = Q (T p u) j (T p x) := by
  change T p (wing u.core (core_free u) (slot u j) x) = wing (T p u).core (core_free _) (slot (T p u) j) (T p x)
  rw [T_wing,T_slot]
  have a {u v : K} (e : u = v) (h : u.free) (g : v.free) (n : ℕ) :
      wing u h n (T p x) = wing v g n (T p x) := by subst v; rfl
  exact a (T_core p u) _ _ _

theorem Q_first (u : K) (j : ℕ) (x : K) : first (Q u j x) = u.first :=
  (wing_first_step x).trans (core_first u)

theorem Q_low {j : ℕ} (h : z ∈ Qset u j) (g : Through v.core z) :
    v.len ≤ u.len := by
  by_contra! e
  have a := h.1.earlier g e.le
  have f := through_free (core_through.mp a) e
  have w := (g.2 _ e).symm.trans h.2.2
  change v.core.w u.len = _ at w
  rw [core_w e] at w
  have k := (Prod.mk.inj w).2
  cases ht : (v.w u.len).2 with
  | inl n =>
    rw [ht] at k
    exact reserved u j f n (Sum.inl.inj k).symm
  | inr i => simp [ht,encD] at k

theorem Q_exclude {j : ℕ} (h : z ∈ Qset u j) : z ≠ v.core := by
  rintro rfl
  exact (Q_low h (self _)).not_gt h.2.1

theorem Q_sep {j k : ℕ} (h : z ∈ Qset u j) (g : z ∈ Qset v k) :
    u = v ∧ j = k := by
  have l := le_antisymm (Q_low g h.1) (Q_low h g.1)
  obtain ⟨e,a⟩ := wing_disjoint h g l
  have g := core_inj e
  subst v
  exact ⟨rfl,slot_inj _ (Sum.inl.inj a)⟩

def Accept (z : K) (i : O) : Prop :=
  encD (decD (z.w i).2) = (z.w i).2 ∧ ¬Stop (nums (unpack z.w)) i

def parse (z : K) (i : O) (_l : i ≤ z.len) (h : ∀ j < i, z.Accept j) : K :=
  pack i (unpack z.w) (z.w i).1 (fun j _ => unpack_ok z j) (fun g => (z.ok _ g).1)
    (fun j hj => (h j hj).2)

theorem parse_end (l : i ≤ z.len) (h : ∀ j < i, z.Accept j) :
    (parse z i l h).endLab = (z.w i).1 := by simp [parse,pack,endLab]

theorem parse_through (l : i ≤ z.len) (h : ∀ j < i, z.Accept j) :
    Through (parse z i l h).core z := by
  let a := parse z i l h
  refine ⟨l,fun j hj => ?_⟩
  have g : j < i := hj
  have e : a.w j = unpack z.w j := ite_eq_left g
  change _ = a.core.w j
  rw [core_w (show j < a.len from g),e]
  exact Prod.ext rfl (h j g).1.symm

theorem parse_free (l : i ≤ z.len) (h : ∀ j < i, z.Accept j) :
    (parse z i l h).free ↔ ¬Stop (nums (unpack z.w)) i := by
  apply not_congr
  exact stop_congr fun j hj _ => by
    have e : (parse z i l h).w j = unpack z.w j := ite_eq_left hj
    rw [nums,e]
    rfl

theorem parse_bad (l : i < z.len) (h : ∀ j < i, z.Accept j) (no : ¬z.Accept i) :
    ∃ j, z ∈ Qset (parse z i l.le h) j := by
  let u := parse z i l.le h
  have hn : ∃ n, (z.w i).2 = .inl n := by
    by_cases g : Long i
    · exact (z.ok i g).2
    cases e : (z.w i).2 with
    | inl n => exact ⟨n,rfl⟩
    | inr j =>
      exact (no ⟨by rw [e];rfl,fun s => g s.is_long⟩).elim
  obtain ⟨n,hn⟩ := hn
  have r : Reserved u.free n := by
    intro g k e
    exact no ⟨by rw [hn,e];simp [encD,decD,decode_code],(parse_free l.le h).mp g⟩
  obtain ⟨j,hj⟩ := slot_surj r
  refine ⟨j,parse_through _ _,l,?_⟩
  change z.w i = (u.core.endLab,u.slot j |> Sum.inl)
  rw [core_end,hj,parse_end]
  exact Prod.ext rfl hn

theorem parse_total (z : K) : (∃ u, z = core u) ∨ ∃ u j, z ∈ Qset u j := by
  by_cases h : ∀ i < z.len, z.Accept i
  · refine Or.inl ⟨_,(parse_through le_rfl h).same rfl ?_⟩
    rw [core_end,parse_end]
    rfl
  push Not at h
  let s := {i | i < z.len ∧ ¬z.Accept i}
  let i := wellFounded_lt.min s h
  obtain ⟨l,no⟩ := wellFounded_lt.min_mem s h
  have g : ∀ j < i, z.Accept j := fun j hj =>
    by_contra fun n => wellFounded_lt.not_lt_min (s := s) (x := j) ⟨hj.trans l,n⟩ hj
  exact Or.inr ⟨_,parse_bad l g no⟩


def Places (u z : K) := z = u.core ∨ ∃ j, z ∈ u.Qset j

theorem places_total (z : K) : ∃ u, Places u z := by
  rcases parse_total z with ⟨u,e⟩|⟨u,j,h⟩
  · exact ⟨u,Or.inl e⟩
  exact ⟨u,Or.inr ⟨j,h⟩⟩

theorem Places.unique (h : Places u z) (g : Places v z) : u = v := by
  rcases h with rfl|⟨i,hi⟩ <;> rcases g with e|⟨j,hj⟩
  · exact core_inj e
  · exact (Q_exclude hj rfl).elim
  · exact (Q_exclude hi e).elim
  exact (Q_sep hi hj).1

def anchor (z : K) := (places_total z).choose

theorem placed (z : K) : Places z.anchor z := (places_total z).choose_spec
theorem anchor_core (u : K) : anchor (core u) = u :=
  (placed _).unique (Or.inl rfl)
theorem anchor_Q {j : ℕ} (hz : z ∈ u.Qset j) : anchor z = u :=
  (placed _).unique (Or.inr ⟨j,hz⟩)

theorem cases_Q (z : K) : (∃ u, z = core u) ∨ ∃ u j x, z = Q u j x := by
  rcases parse_total z with h|⟨u,j,h⟩
  · exact Or.inl h
  obtain ⟨x,rfl⟩ := (u.Q j).obtain_mem h
  exact Or.inr ⟨_,_,_,rfl⟩

theorem anchor_q (u : K) (j : ℕ) (x : K) : anchor (u.Q j x) = u :=
  anchor_Q (Chart.mem _ _)

theorem anchor_T (p : C) (x : K) : anchor (T p x) = T p x.anchor := by
  rcases cases_Q x with ⟨u,rfl⟩|⟨u,j,y,rfl⟩
  · rw [T_core,anchor_core,anchor_core]
  rw [T_Q,anchor_q,anchor_q]

theorem anchor_first (x : K) : x.anchor.first = x.first := by
  rcases cases_Q x with ⟨u,rfl⟩|⟨u,j,y,rfl⟩
  · rw [anchor_core,core_first]
  rw [anchor_q,Q_first]

theorem through_anchor (x : K) : Through (x.anchor.core) x := by
  rcases placed x with h|⟨_,h⟩
  · conv_rhs => rw [h]
    exact self _
  exact h.1

theorem anchor_deep (h : Through u.core x) : u.len ≤ x.anchor.len := by
  rcases placed x with e|⟨_,g⟩
  · exact h.1.trans_eq (show x.len = x.anchor.core.len from congrArg len e)
  exact Q_low g h

theorem anchor_through : Through u.core x ↔ Through u x.anchor :=
  ⟨fun h => core_through.mp (h.earlier (through_anchor x) (anchor_deep (u := u) h)),
    fun h => (core_through.mpr h).trans (through_anchor x)⟩

theorem anchor_lab (x : K) : (x.w x.anchor.len).1 = x.anchor.endLab := by
  rcases cases_Q x with ⟨u,rfl⟩|⟨u,j,y,rfl⟩
  · rw [anchor_core]
    exact core_end _
  rw [anchor_q]
  have h := (u.Q j).mem y
  change ((Q u j).val y |>.w u.core.len).1 = u.endLab
  rw [h.2.2,core_end]

theorem anchor_read (x u : K) : read u (anchor x) = read u.core x := by
  by_cases h : Through u.core x
  · rw [← core_read,read_at h, read_at (core_through.mpr (anchor_through.mp h))]
    rcases (anchor_deep h).lt_or_eq with g|e
    · rw [core_len,(through_anchor x).2 _ g]
    · rw [core_len,e,anchor_lab]
      exact core_end _
  rw [read_none h, read_none (mt anchor_through.mpr h)]

theorem anchor_cap (hu : u.free) (d : D) :
    anchor ⁻¹' Cap u d = Cap u.core (encD d) := by
  ext x
  rw [mem_preimage,← core_cap,mem_cap,mem_cap]
  have he : Through u.core x.anchor.core ↔ Through u.core x :=
    core_through.trans anchor_through.symm
  rw [he]
  by_cases h : u.len < x.anchor.len
  · rw [core_len,← (through_anchor x).2 _ h]
    exact and_congr_right fun _ => and_congr (iff_of_true h (h.trans_le (through_anchor x).1))
      Iff.rfl
  apply iff_of_false (fun g => h g.2.1)
  rintro ⟨g,hg,hp,hd⟩
  have l := (anchor_deep g).antisymm (le_of_not_gt h)
  rcases placed x with e|⟨j,hj⟩
  · exact hg.ne ((congrArg len e).trans l.symm).symm
  have h' : x.w u.core.len = (x.anchor.core.endLab,Sum.inl (x.anchor.slot j)) := by
    rw [core_len,l]
    exact hj.2.2
  rw [h',core_end,core_end] at hp
  have e := (anchor_through.mp g).same l hp
  rw [h'] at hd
  cases d with
  | inl k => exact reserved _ _ (e.symm ▸ hu) k hd
  | inr i => exact hd

theorem anchor_cont : Continuous anchor := by
  apply cont_tests
  · intro u
    simp only [anchor_read]
    exact read_cont _
  intro u d
  by_cases h : u.free
  · rw [anchor_cap h]
    exact clopen_cap _ _
  have e : Cap u d = ∅ := eq_empty_of_forall_notMem fun _ g => h (legal_cap g).1
  rw [e,preimage_empty]
  exact isClopen_empty


theorem core_range_closed : IsClosed (range core) := by
  have h : range core = (⋃ u, ⋃ j, Qset u j)ᶜ := by
    ext z
    constructor
    · rintro ⟨u,rfl⟩ g
      obtain ⟨_,_,g⟩ := mem_iUnion₂.mp g
      exact Q_exclude g rfl
    intro g
    rcases parse_total z with ⟨u,e⟩|⟨u,j,h⟩
    · exact ⟨u,e.symm⟩
    exact (g (mem_iUnion₂.mpr ⟨u,j,h⟩)).elim
  rw [h]
  exact (isOpen_iUnion fun u => isOpen_iUnion fun j => (Q_clopen u j).2).isClosed_compl

theorem core_cont : Continuous core := by
  apply continuousOn_univ.mp
  refine cont_joint fun x _ F hx _ y hy => ?_
  obtain ⟨v,rfl⟩ := core_range_closed.mem_of_tendsto hy
    (Eventually.of_forall fun z => mem_range_self z)
  have a := (anchor_cont.tendsto _).comp hy
  have e : anchor ∘ core = id := funext anchor_core
  rw [e,anchor_core] at a
  exact congrArg core (tendsto_nhds_unique a (tendsto_id.mono_right hx))

end K
end BranchSpace

