import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Geometry
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.NatCell
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Contract

section
noncomputable section
namespace L2cNat
open WangS1.Split
variable {p q l : Box} {x y z : Axis} {h b : ℕ}

def unit (n : ℕ) : ℝ := (n : ℝ) / 100000
def axis (x : Axis) : L2cAlt.Window := (unit x.1,unit x.2)
def decode (l : Box) : L2cAlt.Box := l.map axis

@[simp] theorem decode_append (p q : Box) : decode (p++q) = decode p ++ decode q := by
  simp [decode]

@[simp] theorem decode_length (p : Box) : (decode p).length = p.length := by
  simp [decode]

theorem axis_ok (h : axisOK x) :
    0.07 ≤ (axis x).1 ∧ (axis x).1 < (axis x).2 ∧ (axis x).2 ≤ 0.3328 := by
  simp only [axisOK,decide_eq_true_eq] at h
  have hr : (7000:ℝ) ≤ x.1 ∧ (x.1:ℝ) < x.2 ∧ (x.2:ℝ) ≤ 33280 := by exact_mod_cast h
  simp only [axis,unit]
  exact ⟨by linarith,by linarith,by linarith⟩

theorem box_ok (h : boxOK l) : L2cAlt.Admissible (decode l) := by
  simp only [boxOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  refine ⟨by simpa only [decode_length] using h.1.1,by simpa only [decode_length] using h.1.2,?_⟩
  intro w hw
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
  exact axis_ok (h.2 _ hx)

theorem floor_sum (p : Box) :
    L2cAlt.floorSum (decode p) = ((left p:ℝ)-p.length)/100000 := by
  induction p with
  | nil => simp [L2cAlt.floorSum,left,decode]
  | cons x p ih =>
    change L2cAlt.low (axis x) + L2cAlt.floorSum (decode p) = _
    rw [ih]
    simp only [L2cAlt.low,axis,unit,left,List.map_cons,List.sum_cons,List.length_cons,
      Nat.cast_add,Nat.cast_succ]
    linarith

theorem ceil_sum (p : Box) : L2cAlt.ceilSum (decode p) = unit (roof p) := by
  induction p with
  | nil => simp [L2cAlt.ceilSum,roof,right,decode,unit]
  | cons x p ih =>
    change L2cAlt.high (axis x) + L2cAlt.ceilSum (decode p) = _
    rw [ih]
    simp only [L2cAlt.high,axis,unit,roof,right,List.map_cons,List.sum_cons,List.length_cons,
      Nat.cast_add,Nat.cast_succ]
    linarith

theorem room_ok (hm : room h b p) :
    Room L2cAlt.high (unit h - unit b) (decode p) := by
  induction p generalizing b with
  | nil => trivial
  | cons x p ih =>
    simp only [room,Bool.and_eq_true,decide_eq_true_eq] at hm
    change Room _ _ (axis x :: decode p)
    rw [Room]
    have hr : (b:ℝ) + 2*((x.2:ℝ)+1) ≤ h := by exact_mod_cast hm.1
    refine ⟨?_,(ih hm.2).mono ?_⟩ <;>
      simp only [L2cAlt.high,axis,unit,Nat.cast_add,Nat.cast_one] <;> linarith

theorem fixed_ok (hl : 52000 ≤ h) (hu : h ≤ 59495)
    (hf : fixed h p q) (hb : L2cAlt.Loose (decode q)) :
    L2cAlt.BBFit (decode (p++q)) (unit h) := by
  simp only [fixed,Bool.and_eq_true,decide_eq_true_eq] at hf
  have h₀ : (52000:ℝ) ≤ h ∧ (h:ℝ) ≤ 59495 := by exact_mod_cast And.intro hl hu
  have h₁ : 2*(h:ℝ)+p.length ≤ 99980+(left p:ℝ) ∧
      2*(roof p:ℝ)+h ≤ 98882 ∧ 2*(roof p:ℝ) ≤ h := by exact_mod_cast hf.1
  rw [decode_append]
  refine @L2cAlt.fixed_rule (decode p) (decode q) (unit h) ?_ ?_ ?_ ?_ ?_ ?_ hb
  · unfold unit; linarith
  · unfold unit; linarith
  · rw [L2cAlt.Radius,floor_sum]; unfold unit; linarith
  · rw [ceil_sum]; unfold unit; linarith
  · rw [ceil_sum]; unfold unit; linarith
  rw [ceil_sum]
  exact room_ok hf.2

theorem rotate_ok (hl : 52000 ≤ h) (hu : h ≤ 59495) (hf : rotate h p q) :
    L2cAlt.BBFit (decode (p++q)) (unit h) := by
  simp only [rotate,decide_eq_true_eq] at hf
  have h₀ : (52000:ℝ) ≤ h ∧ (h:ℝ) ≤ 59495 := by exact_mod_cast And.intro hl hu
  have h₁ : 2*(h:ℝ)+p.length ≤ 99980+(left p:ℝ) ∧ (roof p:ℝ) ≤ 19690 ∧
      (roof p:ℝ)+q.length ≤ left q ∧ 2*(roof p:ℝ)+roof q ≤ h ∧
      3*(roof q:ℝ)+p.length ≤ 49380+(left p:ℝ) := by exact_mod_cast hf
  rw [decode_append]
  refine @L2cAlt.rotation_rule (decode p) (decode q) (unit h) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [L2cAlt.Radius,ceil_sum,floor_sum,unit] <;> linarith

theorem pair_ok (hp : pair h (x.2+1) (y.2+1)) :
    L2cAlt.PairRule (unit h) (L2cAlt.high (axis x)) (L2cAlt.high (axis y)) := by
  simp only [pair,decide_eq_true_eq] at hp
  have hr : (y.2:ℝ)+1 ≤ 33285 ∧ ((x.2:ℝ)+1+((y.2:ℝ)+1) ≤ 33280 ∨
      (2*((x.2:ℝ)+1)+((y.2:ℝ)+1) ≤ h ∧ ((x.2:ℝ)+1+2*h ≤ 124861 ∨
      (3*((x.2:ℝ)+1)+2*((y.2:ℝ)+1) ≤ 99960 ∧ (x.2:ℝ)+1+4*h ≤ 249722)))) := by
    exact_mod_cast hp
  simp only [L2cAlt.PairRule,L2cAlt.high,axis,unit]
  refine ⟨by linarith,?_⟩
  rcases hr.2 with he | ⟨hs,ho|hh⟩
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨by linarith,Or.inl (by linarith)⟩
  exact Or.inr ⟨by linarith,Or.inr ⟨by linarith,by linarith⟩⟩

theorem triple_ok (hp : triple h (x.2+1) (y.2+1) (z.2+1)) :
    L2cAlt.TripleRule (unit h) (L2cAlt.high (axis x)) (L2cAlt.high (axis y))
      (L2cAlt.high (axis z)) := by
  simp only [triple,decide_eq_true_eq] at hp
  have hr : (x.2:ℝ)+1+((y.2:ℝ)+1)+((z.2:ℝ)+1) ≤ 33280 ∨
      ((x.2:ℝ)+1+2*h ≤ 124861 ∧ 2*((x.2:ℝ)+1)+((y.2:ℝ)+1)+((z.2:ℝ)+1) ≤ h ∧
      (((x.2:ℝ)+1+((y.2:ℝ)+1)+4*h ≤ 249722 ∧
        (x.2:ℝ)+1+2*((y.2:ℝ)+1)+((z.2:ℝ)+1) ≤ h ∧
        (x.2:ℝ)+1+3*((y.2:ℝ)+1)+2*((z.2:ℝ)+1) ≤ 99960 ∧ (z.2:ℝ)+1 ≤ 33280) ∨
       ((x.2:ℝ)+1+((z.2:ℝ)+1) ≤ 33280 ∧ (y.2:ℝ)+1+4*h ≤ 249722 ∧
        3*((y.2:ℝ)+1)+2*((z.2:ℝ)+1) ≤ 99960 ∧ 2*((y.2:ℝ)+1)+((z.2:ℝ)+1) ≤ h))) := by
    exact_mod_cast hp
  simp only [L2cAlt.TripleRule,L2cAlt.high,axis,unit]
  rcases hr with hh|⟨hs,ht,ha|hb⟩
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨by linarith,by linarith,Or.inl ⟨by linarith,by linarith,by linarith,by linarith⟩⟩
  exact Or.inr ⟨by linarith,by linarith,Or.inr ⟨by linarith,by linarith,by linarith,by linarith⟩⟩

theorem good_ok (hl : 57000 ≤ h) (hu : h ≤ 57110) (hg : good h l) :
    L2cAlt.GoodFit (decode l) (unit h) := by
  have he : (57000:ℝ) ≤ h ∧ (h:ℝ) ≤ 57110 := by exact_mod_cast And.intro hl hu
  have h₁ : 0.57 ≤ unit h := by unfold unit;linarith
  have h₂ : unit h ≤ 0.5711 := by unfold unit;linarith
  match l with
  | [x] =>
    simp only [good,decide_eq_true_eq] at hg
    have hx : (x.2:ℝ)+1 ≤ 33285 := by exact_mod_cast hg
    apply L2cAlt.short_rule h₁ h₂
    simp [L2cAlt.ceilSum,decode,L2cAlt.high,axis,unit]
    linarith
  | [x,y] => exact @L2cAlt.pair_rule (unit h) (axis x) (axis y) h₁ h₂ (pair_ok (x:=x) (y:=y) hg)
  | [x,y,z] =>
    exact @L2cAlt.triple_rule (unit h) (axis x) (axis y) (axis z)
      h₁ h₂ (triple_ok (x:=x) (y:=y) (z:=z) hg)
  | [] | _::_::_::_::_ => contradiction

end L2cNat
end
end

section
noncomputable section
namespace L2cNat
open ChenMass.Pack.Hybrid
variable {p q l : Box} {x : Axis} {h b k : ℕ}

private theorem stripe_ok {v a b : ℕ} (ht : stripe v a b h x)
    {m : ℝ} (hl : (axis x).1 - 0.00001 ≤ m) (hu : m ≤ (axis x).2 + 0.00001) :
    (a:ℝ)/100000 ≤ m ∧ m ≤ (b:ℝ)/100000 ∧ h = v := by
  simp only [stripe,decide_eq_true_eq] at ht
  have hr : (a:ℝ)+1 ≤ x.1 ∧ (x.2:ℝ)+1 ≤ b := by exact_mod_cast And.intro ht.1 ht.2.1
  simp only [axis,unit] at hl hu
  exact ⟨by linarith,by linarith,ht.2.2⟩

set_option maxHeartbeats 4000000 in
theorem zone_ok (hz : zone h l) : L2cAlt.ZoneFit (decode l) (unit h) := by
  match l with
  | [] | _::_::_ => contradiction
  | [x] =>
    refine ⟨rfl,?_⟩
    intro w hw m hl hu
    have he : w = axis x := List.mem_singleton.mp hw
    subst w
    simp only [zone,Bool.or_eq_true,or_assoc] at hz
    unfold Zone
    rcases hz with ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht
    · obtain ⟨hm,hM,rfl⟩ := stripe_ok ht hl hu
      norm_num at hm hM
      exact Or.inl ⟨by linarith,by linarith,by norm_num [unit]⟩
    · obtain ⟨hm,hM,rfl⟩ := stripe_ok ht hl hu
      norm_num at hm hM
      exact Or.inr (Or.inl ⟨by linarith,by linarith,by norm_num [unit]⟩)
    · obtain ⟨hm,hM,rfl⟩ := stripe_ok ht hl hu
      norm_num at hm hM
      exact Or.inr (Or.inr (Or.inl ⟨by linarith,by linarith,by norm_num [unit]⟩))
    · obtain ⟨hm,hM,rfl⟩ := stripe_ok ht hl hu
      norm_num at hm hM
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith,by linarith,by norm_num [unit]⟩)))
    · obtain ⟨hm,hM,rfl⟩ := stripe_ok ht hl hu
      norm_num at hm hM
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith,by linarith,by norm_num [unit]⟩))))
    · obtain ⟨hm,hM,rfl⟩ := stripe_ok ht hl hu
      norm_num at hm hM
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith,by linarith,by norm_num [unit]⟩)))))
    · obtain ⟨hm,hM,rfl⟩ := stripe_ok ht hl hu
      norm_num at hm hM
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith,by linarith,by norm_num [unit]⟩))))))
    · obtain ⟨hm,hM,rfl⟩ := stripe_ok ht hl hu
      norm_num at hm hM
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith,by linarith,by norm_num [unit]⟩)))))))
    · obtain ⟨hm,hM,rfl⟩ := stripe_ok ht hl hu
      norm_num at hm hM
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith,by linarith,by norm_num [unit]⟩))))))))
    · obtain ⟨hm,hM,rfl⟩ := stripe_ok ht hl hu
      norm_num at hm hM
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith,by linarith,by norm_num [unit]⟩)))))))))
    · obtain ⟨hm,hM,rfl⟩ := stripe_ok ht hl hu
      norm_num at hm hM
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith,by linarith,by norm_num [unit]⟩))))))))))
    · obtain ⟨hm,hM,rfl⟩ := stripe_ok ht hl hu
      norm_num at hm hM
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith,by linarith,by norm_num [unit]⟩)))))))))))
    · obtain ⟨hm,hM,rfl⟩ := stripe_ok ht hl hu
      norm_num at hm hM
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith,by linarith,by norm_num [unit]⟩))))))))))))
    · obtain ⟨hm,hM,rfl⟩ := stripe_ok ht hl hu
      norm_num at hm hM
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith,by linarith,by norm_num [unit]⟩)))))))))))))
    · obtain ⟨hm,hM,rfl⟩ := stripe_ok ht hl hu
      norm_num at hm hM
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith,by linarith,by norm_num [unit]⟩))))))))))))))
    · obtain ⟨hm,hM,rfl⟩ := stripe_ok ht hl hu
      norm_num at hm hM
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith,by linarith,by norm_num [unit]⟩)))))))))))))))
    · obtain ⟨hm,hM,rfl⟩ := stripe_ok ht hl hu
      norm_num at hm hM
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith,by linarith,by norm_num [unit]⟩))))))))))))))))
    · obtain ⟨hm,hM,rfl⟩ := stripe_ok ht hl hu
      norm_num at hm hM
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith,by linarith,by norm_num [unit]⟩)))))))))))))))))
    · obtain ⟨hm,hM,rfl⟩ := stripe_ok ht hl hu
      norm_num at hm hM
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith,by linarith,by norm_num [unit]⟩))))))))))))))))))
    · obtain ⟨hm,hM,rfl⟩ := stripe_ok ht hl hu
      norm_num at hm hM
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith,by linarith,by norm_num [unit]⟩)))))))))))))))))))
    · obtain ⟨hm,hM,rfl⟩ := stripe_ok ht hl hu
      norm_num at hm hM
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith,by linarith,by norm_num [unit]⟩))))))))))))))))))))
    · obtain ⟨hm,hM,rfl⟩ := stripe_ok ht hl hu
      norm_num at hm hM
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith,by linarith,by norm_num [unit]⟩)))))))))))))))))))))
    · obtain ⟨hm,hM,rfl⟩ := stripe_ok ht hl hu
      norm_num at hm hM
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨by linarith,by linarith,by norm_num [unit]⟩))))))))))))))))))))))

theorem from_bb (hl : 52000 ≤ h) (hu : h ≤ 59495)
    (hb : L2cAlt.BBFit (decode l) (unit h)) :
    L2cAlt.Mode (decode l) (unit (h-12)) true := by
  have he : (52000:ℝ) ≤ h ∧ (h:ℝ) ≤ 59495 := by exact_mod_cast And.intro hl hu
  refine .bb (unit h) ?_ ?_ ?_ hb
  · simp only [unit,Nat.cast_sub (show 12 ≤ h by omega)]
    norm_num
    <;> linarith
  · unfold unit; linarith
  unfold unit; linarith

theorem from_fixed (i : ℕ) (ha : L2cAlt.Admissible (decode l))
    (hw : decide (52000 ≤ h ∧ h ≤ 59495) && fixed h (l.take i) (l.drop i)) :
    L2cAlt.Mode (decode l) (unit (h-12)) true := by
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hw
  have hh : L2cAlt.Loose (decode (l.drop i)) := by
    intro w hd
    have hm : w ∈ decode l := by
      rw [← List.take_append_drop i l,decode_append]
      exact List.mem_append_right _ hd
    obtain ⟨hl,_,hu⟩ := ha.2.2 w hm
    unfold L2cAlt.low L2cAlt.high
    exact ⟨by linarith,by linarith⟩
  apply from_bb hw.1.1 hw.1.2
  intro α v marks hn
  have hr := fixed_ok hw.1.1 hw.1.2 hw.2 hh (α:=α)
  rw [List.take_append_drop] at hr
  exact hr v marks hn

theorem from_rotate (i : ℕ)
    (hw : decide (52000 ≤ h ∧ h ≤ 59495) && rotate h (l.take i) (l.drop i)) :
    L2cAlt.Mode (decode l) (unit (h-12)) true := by
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hw
  apply from_bb hw.1.1 hw.1.2
  intro α v marks hn
  have hr := rotate_ok hw.1.1 hw.1.2 hw.2 (α:=α)
  rw [List.take_append_drop] at hr
  exact hr v marks hn

theorem from_law (ha : L2cAlt.Admissible (decode l)) (hw : law k h l) :
    L2cAlt.Mode (decode l)
      (unit (if k = 0 then 49478 else h - (if decide (3 ≤ k) then 12 else 7)))
      (decide (3 ≤ k)) := by
  match k with
  | 0 => exact .low (by norm_num [unit])
  | 1 =>
    simp only [law,Bool.and_eq_true,decide_eq_true_eq] at hw
    have he : (57000:ℝ) ≤ h ∧ (h:ℝ) ≤ 57110 := by exact_mod_cast hw.1
    refine .good (unit h) ?_ ?_ ?_ (good_ok hw.1.1 hw.1.2 hw.2)
    · change unit (h-7) = unit h - 0.00007
      simp only [unit,Nat.cast_sub (show 7 ≤ h by omega)]
      norm_num
      <;> linarith
    · unfold unit;linarith
    unfold unit;linarith
  | 2 =>
    simp only [law,Bool.and_eq_true,decide_eq_true_eq] at hw
    have he : (57000:ℝ) ≤ h ∧ (h:ℝ) ≤ 57800 := by exact_mod_cast hw.1
    refine .zone (unit h) ?_ ?_ ?_ (zone_ok hw.2)
    · change unit (h-7) = unit h - 0.00007
      simp only [unit,Nat.cast_sub (show 7 ≤ h by omega)]
      norm_num
      <;> linarith
    · unfold unit;linarith
    unfold unit;linarith
  | 3 => exact from_fixed 1 ha hw
  | 4 => exact from_fixed 2 ha hw
  | 5 => exact from_rotate 1 hw
  | 6 => exact from_rotate 2 hw
  | _+7 => contradiction

theorem mode_move {l j : L2cAlt.Box} {θ : ℝ} {m : Bool}
    (hp : l.Perm j) (hm : L2cAlt.Mode j θ m) :
    L2cAlt.Mode l θ m := by
  cases hm with
  | low he => exact .low he
  | good H he hl hu h => exact .good H he hl hu (h.perm hp)
  | bb H he hl hu h => exact .bb H he hl hu (h.perm hp)
  | zone H he hl hu h =>
    exact .zone H he hl hu ⟨hp.length_eq.trans h.1,fun w hw => h.2 w (hp.mem_iff.mp hw)⟩

theorem mode_ok (ha : boxOK l) (hw : lawful k l) :
    L2cAlt.Mode (decode l) (unit (level k)) (mix k) := by
  have hp : (decode l).Perm (decode (reorder (k/8) l)) := (reorder_perm _ _).map _
  have hh := box_ok ha
  have hr : L2cAlt.Admissible (decode (reorder (k/8) l)) := by
    refine ⟨?_,?_,fun w h => hh.2.2 w (hp.mem_iff.mpr h)⟩
    · rw [← hp.length_eq];exact hh.1
    rw [← hp.length_eq];exact hh.2.1
  exact mode_move hp (from_law hr hw)

end L2cNat
end
end

section
/- Exact accounting for the axis weights and the two endpoint rates.
   The four analytic premises are discharged in the final link. -/
noncomputable section
namespace L2cNat
open L2cAlt L2cCurve
variable {amp : ℝ} {tm tp : ℝ → ℝ} {up : Bool} {l : Box} {x : Axis} {n : ℕ}

structure Estimates (amp : ℝ) (tm tp : ℝ → ℝ) : Prop where
  slopes : Slopes amp tm tp
  positive : 0 < amp
  lowLog : ∀ {a b : ℝ}, 0 < a → a ≤ b → 2*(b-a)/(a+b) ≤ Real.log (b/a)
  highLog : ∀ {a b : ℝ}, 0 < a → a ≤ b → Real.log (b/a) ≤ (b-a)*(a+b)/(2*a*b)
  hi : ∀ {k : ℕ}, 0 < k → k ≤ 56000 →
    realFee (unit k) amp tm tp true ≤ (rate k true:ℝ)/100000000
  lo : ∀ {k : ℕ}, 14000 ≤ k → k ≤ 56000 →
    (rate k false:ℝ)/100000000 ≤ realFee (unit k) amp tm tp false

theorem along_prod {x y u v : ℝ} (h : Along up x y) (g : Along up u v)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Along up (x*u) (y*v) := by
  cases up
  · exact mul_le_mul h g hv hx
  exact mul_le_mul h g hu hy

theorem floor_le (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (↑(a/b):ℝ) ≤ (a:ℝ)/b := by
  rw [le_div_iff₀ (show (0:ℝ) < b by exact_mod_cast hb)]
  exact_mod_cast Nat.div_mul_le_self a b

theorem ceil_ge (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (a:ℝ)/b ≤ (↑((a+b-1)/b):ℝ) := by
  rw [div_le_iff₀ (show (0:ℝ) < b by exact_mod_cast hb)]
  have hr := (Nat.div_le_iff_le_mul hb).mp (Nat.le_refl ((a+b-1)/b))
  have hh : a ≤ ((a+b-1)/b)*b := by omega
  exact_mod_cast hh

theorem Wpos : (0:ℝ) < W := by norm_num [W]

theorem weight_ok (e : Estimates amp tm tp) (hx : axisOK x) (up : Bool) :
    Along up (Real.log ((axis x).2/(axis x).1)) ((weight up x:ℝ)/W) := by
  simp only [axisOK,decide_eq_true_eq] at hx
  have h₁ : 0 < x.1 := by omega
  have h₂ : 0 < x.2 := by omega
  have ha : (0:ℝ) < x.1 := by exact_mod_cast h₁
  have hb : (0:ℝ) < x.2 := by exact_mod_cast h₂
  have hc : (x.1:ℝ) ≤ x.2 := by exact_mod_cast hx.2.1.le
  have hd : (axis x).2/(axis x).1 = (x.2:ℝ)/x.1 := by
    change (x.2:ℝ)/100000/((x.1:ℝ)/100000) = _
    field_simp
  rw [hd]
  cases up
  · change (↑(2*(x.2-x.1)*W/(x.1+x.2)):ℝ)/W ≤ _
    refine le_trans (div_le_div_of_nonneg_right
      (floor_le _ (by omega : 0 < x.1+x.2)) Wpos.le) ?_
    refine le_trans ?_ (e.lowLog ha hc)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hx.2.1.le,Nat.cast_add]
    have hw := Wpos
    norm_num
    <;> field_simp
    <;> exact le_rfl
  change _ ≤ (↑(((x.2-x.1)*(x.2+x.1)*W+2*x.1*x.2-1)/(2*x.1*x.2)):ℝ)/W
  refine le_trans (e.highLog ha hc) ?_
  have hden : 0 < 2*x.1*x.2 := Nat.mul_pos (Nat.mul_pos (by decide) h₁) h₂
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (ceil_ge ((x.2-x.1)*(x.2+x.1)*W) hden) Wpos.le)
  simp only [Nat.cast_mul,Nat.cast_sub hx.2.1.le,Nat.cast_add]
  have hw := Wpos
  norm_num
  <;> field_simp
  <;> exact le_of_eq (by ring)

theorem axis_vol_nonnegative (h : l.all axisOK) : 0 ≤ vol (decode l) := by
  apply vol_nonneg
  intro w hw
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
  exact axis_ok (List.all_eq_true.mp h _ hx)

theorem volume_aux (e : Estimates amp tm tp) (h : l.all axisOK) (up : Bool) :
    Along up (vol (decode l)) (↑((l.map (weight up)).prod)/(W:ℝ)^l.length) := by
  have hw := Wpos
  induction l with
  | nil => cases up <;> simp [Along,vol,decode]
  | cons x l ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    have hr := axis_ok h.1
    have hx : 0 ≤ Real.log ((axis x).2/(axis x).1) :=
      Real.log_nonneg ((one_le_div (by linarith [hr.1] : 0 < (axis x).1)).mpr hr.2.1.le)
    have hh := along_prod (weight_ok e h.1 up) (ih h.2) hx (by positivity)
      (axis_vol_nonnegative h.2) (by positivity)
    simp only [List.map_cons,List.prod_cons,List.length_cons,Nat.cast_mul,pow_succ]
    rw [mul_comm ((W:ℝ)^l.length),← div_mul_div_comm]
    exact hh

theorem volume_ok (e : Estimates amp tm tp) (h : boxOK l) (up : Bool) :
    Along up (vol (decode l)) ((volume up l:ℝ)/(W:ℝ)^3) := by
  simp only [boxOK,Bool.and_eq_true,decide_eq_true_eq] at h
  have hh := volume_aux e h.2 up
  have hw := Wpos
  have hp : (W:ℝ)^3 = (W:ℝ)^l.length*(W:ℝ)^(3-l.length) := by
    rw [← pow_add,Nat.add_sub_of_le h.1.2]
  rw [volume,Nat.cast_mul,Nat.cast_pow,hp,mul_div_mul_right _ _ (by positivity)]
  exact hh

theorem left_ok (l : Box) : leftEnd (decode l) = unit (left l) := by
  induction l with
  | nil => simp [decode,leftEnd,unit,left]
  | cons x l ih =>
    change unit x.1 + leftEnd (decode l) = unit (x.1+left l)
    rw [ih,unit,unit,unit,Nat.cast_add,add_div]

theorem right_ok (l : Box) : rightEnd (decode l) = unit (right l) := by
  induction l with
  | nil => simp [decode,rightEnd,unit,right]
  | cons x l ih =>
    change unit x.2 + rightEnd (decode l) = unit (x.2+right l)
    rw [ih,unit,unit,unit,Nat.cast_add,add_div]

theorem left_le (h : boxOK l) : left l ≤ right l := by
  have he := (box_ok h).le
  rw [left_ok,right_ok,unit,unit] at he
  have hr : (left l:ℝ) ≤ right l := by linarith
  exact_mod_cast hr

theorem subtract {a b : ℕ} (h : b ≤ a) : unit a - unit b = unit (a-b) := by
  simp only [unit,Nat.cast_sub h,sub_div]

theorem price_ok (e : Estimates amp tm tp)
    (hl : 0 < n) (hu : n ≤ 56000) (hb : up = false → 14000 ≤ n) :
    Along up (realFee (unit n) amp tm tp up) ((L2cFast.fast n up:ℝ)/100000000) := by
  rw [L2cFast.fast_eq hl hu]
  cases up
  · exact e.lo (hb rfl) hu
  exact e.hi hl hu

end L2cNat
end
end

section
noncomputable section
namespace L2cNat
open L2cAlt L2cCurve
variable {amp : ℝ} {tm tp : ℝ → ℝ} {up : Bool} {l : Box} {n k t : ℕ}

def ratePair (amp : ℝ) (tm tp : ℝ → ℝ) (up : Bool) (t : ℕ) (l : Box) : ℝ :=
  edgeMean amp tm tp up (unit t - rightEnd (decode l)) (unit t - leftEnd (decode l))

def mixture (up : Bool) (k : ℕ) (l : Box) : ℕ :=
  let e := edge up (level k) l
  if mix k then 99899 * e + 101 * layer up 49478 l else 100000 * e

def blendRate (amp : ℝ) (tm tp : ℝ → ℝ) (up : Bool) (k : ℕ) (l : Box) : ℝ :=
  blend amp tm tp up (mix k) (useLevel up 49478 l)
    (unit (level k)-rightEnd (decode l)) (unit (level k)-leftEnd (decode l))
    (0.49478-rightEnd (decode l)) (0.49478-leftEnd (decode l))

theorem level_min (h : useLevel up t l) (hu : up = false) : right l + 14000 ≤ t := by
  subst up
  simpa only [useLevel,Bool.false_or,decide_eq_true_eq] using h

theorem rate_nonnegative (e : Estimates amp tm tp)
    (hn : 0 < n) (hb : up = false → 14000 ≤ n) :
    0 ≤ realFee (unit n) amp tm tp up := by
  have ha := e.positive
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  apply mul_nonneg (by positivity)
  cases up
  · have hh : (14000:ℝ) ≤ n := by exact_mod_cast hb rfl
    change 0 ≤ 1 - tm (unit n/(7/100))
    exact sub_nonneg.mpr (e.slopes.bound _ (by unfold unit;linarith))
  change 0 ≤ 1 + upperTail amp tp (unit n/(7/100))
  exact add_nonneg zero_le_one (upper_nonneg e.slopes (by unfold unit; positivity))

theorem pair_bounds (e : Estimates amp tm tp) (hc : boxOK l)
    (hl : right l < t) (hu : t ≤ left l + 56000) (hs : useLevel up t l) :
    Along up (ratePair amp tm tp up t l) ((edge up t l:ℝ)/200000000) ∧
      0 ≤ ratePair amp tm tp up t l := by
  have he := left_le hc
  have hr : 0 < t-right l := by omega
  have hp : 0 < t-left l := by omega
  have hr' : up = false → 14000 ≤ t-right l := fun h => by have := level_min hs h; omega
  have hp' : up = false → 14000 ≤ t-left l := fun h => by have := level_min hs h; omega
  have hh := along_add (price_ok e hr (by omega) hr') (price_ok e hp (by omega) hp')
  rw [ratePair,right_ok,left_ok,subtract hl.le,subtract (he.trans hl.le),edgeMean]
  constructor
  · rw [edge,Nat.cast_add]
    cases up <;> simp only [Along,Bool.false_eq_true,ite_true,ite_false] at hh ⊢ <;>
      linarith only [hh]
  exact div_nonneg (add_nonneg (rate_nonnegative e hr hr') (rate_nonnegative e hp hp'))
    (by norm_num)

theorem low_bounds (e : Estimates amp tm tp) (hc : boxOK l)
    (hl : right l < 49478) (up : Bool) :
    let c := smallMean amp tm tp up (useLevel up 49478 l)
      (0.49478-rightEnd (decode l)) (0.49478-leftEnd (decode l))
    Along up c ((layer up 49478 l:ℝ)/200000000) ∧ 0 ≤ c := by
  dsimp only
  rw [show (0.49478:ℝ) = unit 49478 by norm_num [unit],smallMean,layer]
  split
  · rename_i h
    exact pair_bounds e hc hl (by omega) h
  cases up <;> simp [Along]

theorem blend_bounds (e : Estimates amp tm tp) (hc : boxOK l)
    (hl : right l < level k) (hu : level k ≤ left l + 56000)
    (hb : right l < 49478) (hs : useLevel up (level k) l) :
    Along up (blendRate amp tm tp up k l) ((mixture up k l:ℝ)/20000000000000) ∧
      0 ≤ blendRate amp tm tp up k l := by
  obtain ⟨h₁,h₂⟩ := pair_bounds e hc hl hu hs
  obtain ⟨h₃,h₄⟩ := low_bounds e hc hb up
  unfold blendRate blend mixture
  simp only
  by_cases hm : mix k = true
  · rw [ite_eq_left hm,ite_eq_left hm]
    constructor
    · have h := along_add (along_mul_left h₁ (by norm_num : (0:ℝ) ≤ 0.99899))
        (along_mul_left h₃ (by norm_num : (0:ℝ) ≤ 0.00101))
      unfold ratePair at h
      simp only [Nat.cast_add,Nat.cast_mul]
      convert h using 1
      norm_num
      <;> ring
    exact add_nonneg (mul_nonneg (by norm_num) h₂) (mul_nonneg (by norm_num) h₄)
  rw [ite_eq_right hm,ite_eq_right hm]
  refine ⟨?_,h₂⟩
  rw [Nat.cast_mul]
  unfold ratePair at h₁
  convert h₁ using 1
  norm_num
  <;> ring

theorem low_unit : unit 49478 = 0.49478 := by norm_num [unit]

theorem large_ok (ho : ok k l) (h₁ : l.length = 1 → up = true)
    (hs : useLevel up (level k) l) :
    Large (decode l) (unit (level k)) up (mix k) (useLevel up 49478 l) := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at ho
  have he : (right l:ℝ) < level k ∧ (level k:ℝ) ≤ left l + (56000:ℝ) ∧
      (right l:ℝ) < 49478 := by exact_mod_cast ho.2
  refine ⟨box_ok ho.1.1,?_,?_,?_,?_,⟨?_,?_⟩,?_,mode_ok ho.1.1 ho.1.2⟩
  · rw [right_ok];unfold unit;linarith
  · rw [left_ok];unfold unit;linarith
  · intro hup
    have hr : (right l:ℝ)+14000 ≤ level k := by exact_mod_cast level_min hs hup
    rw [right_ok];unfold unit;linarith
  · rw [right_ok];unfold unit;linarith
  · intro he'
    cases up
    · rfl
    simp [useLevel] at he'
  · intro hk hup
    have hr : (right l:ℝ)+14000 ≤ 49478 := by exact_mod_cast level_min hk hup
    rw [right_ok];unfold unit;linarith
  simpa only [decode_length] using h₁

theorem charge_ok (e : Estimates amp tm tp) (ho : ok k l)
    (hs : useLevel up (level k) l) :
    Along up
      (totalPrice (decode l) amp tm tp (unit (level k)) up (mix k) (useLevel up 49478 l))
      ((charge up k l:ℝ)/D) := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at ho
  obtain ⟨h₁,h₂⟩ := blend_bounds e ho.1.1 ho.2.1 ho.2.2.1 ho.2.2.2 hs
  have hw := Wpos
  have h := along_prod h₁ (volume_ok e ho.1.1 up) h₂ (by positivity)
    (vol_nonneg (box_ok ho.1.1).2.2) (by positivity)
  have hh : charge up k l = mixture up k l * volume up l := by
    rw [charge,ite_eq_left hs]
    rfl
  rw [hh,Nat.cast_mul]
  change Along up (blendRate amp tm tp up k l * vol (decode l)) _
  convert h using 1
  all_goals norm_num [D,W] <;> ring

end L2cNat
end
end

section
noncomputable section
namespace L2cNat
open L2cAlt L2cCurve Filter
variable {amp : ℝ} {tm tp : ℝ → ℝ} {up : Bool} {l x y : Box} {n i t k : ℕ}
  {Q : ℕ → L2cAlt.Box → ℝ}

theorem atom_bound (h : CellInput Q amp tm tp) (e : Estimates amp tm tp)
    (he : leaf up k l = some n) :
    Bound Q (decode l) up ((n:ℝ)/D) := by
  rw [leaf] at he
  split at he
  · rename_i ho
    cases he
    by_cases hs : useLevel up (level k) l
    · exact (large_bound h e.slopes e.positive (large_ok ho.1 ho.2 hs)).weaken
        (charge_ok e ho.1 hs)
    rw [charge,ite_eq_right hs,Nat.cast_zero,zero_div]
    cases up
    · exact Bound.zero h _
    simp [useLevel] at hs
  contradiction

theorem cut_parts (he : cut t i l = some (x,y)) :
    ∃ (p q : Box) (a b : ℕ),
      l = p ++ [(a,b)] ++ q ∧ x = p ++ [(a,t)] ++ q ∧ y = p ++ [(t,b)] ++ q ∧
      a < t ∧ t < b := by
  induction i generalizing l x y with
  | zero =>
    cases l with
    | nil => contradiction
    | cons w l =>
      obtain ⟨a,b⟩ := w
      rw [cut] at he
      split at he
      · rename_i h
        cases he
        exact ⟨[],l,a,b,rfl,rfl,rfl,h⟩
      contradiction
  | succ i ih =>
    cases l with
    | nil => contradiction
    | cons w l =>
      rw [cut] at he
      split at he
      · contradiction
      rename_i a b hc
      cases he
      obtain ⟨p,q,u,v,rfl,rfl,rfl,ht⟩ := ih hc
      exact ⟨w::p,q,u,v,rfl,rfl,rfl,ht⟩

theorem split_join {r s : ℕ} (h : CellInput Q amp tm tp)
    (hp : partition i t l = some (x,y))
    (hx : Bound Q (decode x) up ((r:ℝ)/D))
    (hy : Bound Q (decode y) up ((s:ℝ)/D)) :
    Bound Q (decode l) up ((↑(r+s):ℝ)/D) := by
  rw [partition] at hp
  split at hp
  · rename_i ho
    obtain ⟨p,q,a,b,rfl,rfl,rfl,hat,htb⟩ := cut_parts hp
    have ha := box_ok ho
    have h₁ : unit a < unit t := by
      unfold unit
      exact div_lt_div_of_pos_right (by exact_mod_cast hat) (by norm_num)
    have h₂ : unit t < unit b := by
      unfold unit
      exact div_lt_div_of_pos_right (by exact_mod_cast htb) (by norm_num)
    simp only [decode_append] at ha hx hy ⊢
    rw [Nat.cast_add,add_div,add_comm]
    exact Bound.join (p:=decode p) (q:=decode q) h ha h₁ h₂ hy hx
  contradiction

theorem Cert.bound (h : CellInput Q amp tm tp) (e : Estimates amp tm tp)
    (hcert : Cert up l n) :
    Bound Q (decode l) up ((n:ℝ)/D) := by
  induction hcert with
  | atom _ he => exact atom_bound h e he
  | node _ _ hp _ _ h₁ h₂ => exact split_join h hp h₁ h₂

theorem axis_A : axis A = bandA := by
  norm_num [axis,A,bandA,unit]

theorem axis_B : axis B = bandB := by
  norm_num [axis,B,bandB,unit]

theorem axis_C : axis C = bandC := by
  norm_num [axis,C,bandC,unit]

theorem axis_E : axis E = bandD := by
  norm_num [axis,E,bandD,unit]

end L2cNat
end
end

section
noncomputable section
namespace L2cNat
open L2cAlt L2cCurve Filter
variable {amp : ℝ} {tm tp : ℝ → ℝ} {t : Totals} {Q : ℕ → L2cAlt.Box → ℝ}

set_option maxHeartbeats 3000000 in
theorem balance {r : ℕ}
    (hp : 10000*debits t ≤ 10000*credits t + r*288*D) :
    -(r:ℝ)/10000 ≤ ((-39)*((t.a:ℝ)/D) +
      (-30)*((t.b:ℝ)/D) +
      (-24)*((t.c:ℝ)/D) +
      (-18)*((t.d:ℝ)/D) +
      (15)*((t.aa:ℝ)/D) +
      (21)*((t.ab:ℝ)/D) +
      (15)*((t.ac:ℝ)/D) +
      (9)*((t.ad:ℝ)/D) +
      (6)*((t.bb:ℝ)/D) +
      (6)*((t.bc:ℝ)/D) +
      (-7/2)*((t.aaa:ℝ)/D) +
      (-6)*((t.aab:ℝ)/D) +
      (-4)*((t.aac:ℝ)/D) +
      (-3)*((t.abb:ℝ)/D)) / 48 := by
  have hr : 10000*(debits t:ℝ) ≤ 10000*(credits t:ℝ) + (r:ℝ)*288*(D:ℝ) := by
    exact_mod_cast hp
  norm_num [debits,credits,D,W] at hr ⊢
  linarith only [hr]

set_option maxHeartbeats 6000000 in
theorem Book.bound (ht : Book t) (h : CellInput Q amp tm tp) (e : Estimates amp tm tp)
    {r : ℕ} (hp : 10000*debits t ≤ 10000*credits t + r*288*D)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N → -(r:ℝ)/10000 - ε ≤ signedRows (Q N) := by
  have hε : 0 < ε/5 := by linarith
  have ha := ht.a.bound h e (ε/5) hε
  have hb := ht.b.bound h e (ε/5) hε
  have hc := ht.c.bound h e (ε/5) hε
  have hd := ht.d.bound h e (ε/5) hε
  have haa := ht.aa.bound h e (ε/5) hε
  have hab := ht.ab.bound h e (ε/5) hε
  have hac := ht.ac.bound h e (ε/5) hε
  have had := ht.ad.bound h e (ε/5) hε
  have hbb := ht.bb.bound h e (ε/5) hε
  have hbc := ht.bc.bound h e (ε/5) hε
  have haaa := ht.aaa.bound h e (ε/5) hε
  have haab := ht.aab.bound h e (ε/5) hε
  have haac := ht.aac.bound h e (ε/5) hε
  have habb := ht.abb.bound h e (ε/5) hε
  refine (ha.and (hb.and (hc.and (hd.and (haa.and (hab.and (hac.and (had.and (hbb.and (hbc.and (haaa.and (haab.and (haac.and habb))))))))))))).mono ?_
  rintro N ⟨ha,hb,hc,hd,haa,hab,hac,had,hbb,hbc,haaa,haab,haac,habb⟩ hN
  specialize ha hN
  specialize hb hN
  specialize hc hN
  specialize hd hN
  specialize haa hN
  specialize hab hN
  specialize hac hN
  specialize had hN
  specialize hbb hN
  specialize hbc hN
  specialize haaa hN
  specialize haab hN
  specialize haac hN
  specialize habb hN
  simp only [decode,List.map_cons,List.map_nil,axis_A,axis_B,axis_C,axis_E,
    Along,changed,Bool.false_eq_true,ite_true,ite_false] at ha hb hc hd haa hab hac had hbb hbc haaa haab haac habb
  unfold signedRows
  linarith only [he,balance hp,ha,hb,hc,hd,haa,hab,hac,had,hbb,hbc,haaa,haab,haac,habb]

end L2cNat
end
end
