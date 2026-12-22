import Conjectures.TriangleLogSaving.J05.Layers

namespace JFive
open Finset

/- Initial rows of the first five streams and their continuations
have the same projection modulo the growth direction. A repeated
projection is tested by subtracting the two actual columns. -/
def baseMatch (k : ℕ) :=
  let j := buddy k
  if k=j then true else
    (if k < 895 then decide (179 ≤ k ∧ 895 ≤ j) else decide (179 ≤ j ∧ j < 895)) &&
    (List.range 4).all (fun i =>
      let v := Fin.ofNat 4 i
      if k < 895 then decide (base k v = base j v + direction v)
      else decide (base j v = base k v + direction v))

set_option maxRecDepth 50000 in
theorem check_match : check 915 baseMatch = true := by decide +kernel

lemma related {k j : ℕ} (hk : k < 915) (eq : j = buddy k) (ne : k ≠ j) :
    (179 ≤ k ∧ k < 895 ∧ 895 ≤ j ∧ base k = base j + direction) ∨
    (179 ≤ j ∧ j < 895 ∧ 895 ≤ k ∧ base j = base k + direction) := by
  have e := checked check_match hk
  unfold baseMatch at e
  subst j
  simp only [ite_eq_right ne,Bool.and_eq_true] at e
  by_cases h : k < 895
  · rw [ite_eq_left h,decide_eq_true_eq] at e
    refine Or.inl ⟨e.1.1,h,e.1.2,?_⟩
    funext i
    have p := List.all_eq_true.mp e.2 i.val (List.mem_range.mpr i.isLt)
    have q : Fin.ofNat 4 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    simpa only [ite_eq_left h,decide_eq_true_eq,q,Pi.add_apply] using p
  · rw [ite_eq_right h,decide_eq_true_eq] at e
    refine Or.inr ⟨e.1.1,e.1.2,by omega,?_⟩
    funext i
    have p := List.all_eq_true.mp e.2 i.val (List.mem_range.mpr i.isLt)
    have q : Fin.ofNat 4 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    simpa only [ite_eq_right h,decide_eq_true_eq,q,Pi.add_apply] using p

lemma amp_not_one {i : ℕ} (h : 895 ≤ i) : amp i ≠ 1 := by
  have he : (2:ℤ) ∣ amp i := by
    unfold amp
    apply dvd_mul_of_dvd_left
    rw [scale,ite_eq_right ((new_kind _).mpr h).not_gt]
    exact dvd_pow (by decide : (2:ℤ) ∣ (-2:ℤ)) (by omega)
  omega

lemma amp_old {i : ℕ} (h : i < 895) : amp i = 0 := by
  simp only [amp,scale,kind_self (show i < 915 by omega),ite_eq_left h,zero_mul]

lemma new_distinct {i f : ℕ} (he : kind f = kind i) (ne : f ≠ i) :
    895 ≤ i ∧ 895 ≤ f ∧ amp f ≠ amp i := by
  have hi : 895 ≤ i := by unfold kind at he;split_ifs at he <;> omega
  have hf : 895 ≤ f := (new_kind _).mp (he.symm ▸ (new_kind _).mpr hi)
  refine ⟨hi,hf,?_⟩
  intro q
  unfold amp at q
  rw [he] at q
  have eq := mul_left_cancel₀ (scale_ne hi) q
  exact ne (same_kind he ((pow_right_strictMono₀ (by decide : (1:ℤ) < 16)).injective eq))

lemma matched_mu {i f : ℕ} (ne : f ≠ i) (h : kind f = kind i ∨ kind f = buddy (kind i)) :
    topMark i = 0 ∧ topMark f = 0 ∧ ∃ w : ℤ, w ≠ 0 ∧ mu f = mu i + w • direction := by
  by_cases same : kind f = kind i
  · obtain ⟨hi,hf,sd⟩ := new_distinct same ne
    refine ⟨ite_eq_right (by omega : ¬i<179),ite_eq_right (by omega : ¬f<179),
      amp f - amp i,sub_ne_zero.mpr sd,?_⟩
    unfold mu
    rw [same,sub_smul]
    abel
  rcases related (kind_lt i) (h.resolve_left same) (Ne.symm same) with a|b
  · obtain ⟨il,iu,fl,eq⟩ := a
    have hi : i < 895 := by have := new_kind i;omega
    have hf := (new_kind f).mp fl
    rw [kind_self (by omega : i < 915)] at il
    refine ⟨ite_eq_right il.not_gt,ite_eq_right (by omega : ¬f<179),
      amp f - 1,sub_ne_zero.mpr (amp_not_one hf),?_⟩
    unfold mu
    rw [eq,amp_old hi,zero_smul,sub_smul,one_smul]
    abel
  · obtain ⟨fl,fu,il,eq⟩ := b
    have hf : f < 895 := by have := new_kind f;omega
    have hi := (new_kind i).mp il
    rw [kind_self (by omega : f < 915)] at fl
    refine ⟨ite_eq_right (by omega : ¬i<179),ite_eq_right fl.not_gt,
      1 - amp i,sub_ne_zero.mpr (amp_not_one hi).symm,?_⟩
    unfold mu
    rw [eq,amp_old hf,zero_smul,sub_smul,one_smul]
    abel

lemma control_form {s t : ℕ} (hs : s < 20) (i : ℕ) :
    control (891+20*t+s) i = signedV s t (mu i) (topMark i) := by
  rw [control,signedV,totalShift,←total_formula hs t]
  funext j
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma combine_form {s t i : ℕ} {b : Bool} (hs : s < 20) (hb : b = true → 179 ≤ i)
    (a : Three) (u : ℤ) (he : amp i = u * a.speed (realItem i b)) :
    combined (891+20*t+s) i b = a.actual s t (realItem i b) u := by
  cases b with
  | false =>
    rw [combined,ite_eq_right (by decide : ¬false=true),control_form hs,Three.actual,
      Three.atV,←he]
    simp only [realItem,Item.v,Item.w,Bool.false_eq_true,↓reduceIte,top_kind,mu]
  | true =>
    have hi := hb rfl
    have pt := par_lt i
    rw [combined,ite_eq_left rfl,control_form hs,control_form hs,Three.actual,
      Three.atV,←he]
    have eq : mu (par i) = base (par i) := by
      rw [mu,amp_old (by omega),zero_smul,add_zero,kind_self (by omega)]
    rw [eq,mu]
    simp only [realItem,Item.v,Item.w,↓reduceIte,par_kind,topMark,ite_eq_right hi.not_gt,
      ite_eq_left pt,signedV]
    funext j
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring

lemma displaced {s t i f : ℕ} {b : Bool} (hs : s < 20) (out : f ∉ bundle i b)
    (bad : ¬accepts (realItem i b) (kind f)) :
    ∃ w : ℤ, w ≠ 0 ∧ control (891+20*t+s) f =
      combined (891+20*t+s) i b + w • signedV s t direction 0 := by
  cases b with
  | false =>
    have ne : f ≠ i := by simpa [bundle] using out
    simp only [accepts,realItem,Bool.false_eq_true,↓reduceIte] at bad
    obtain ⟨a,c,w,nz,h⟩ := matched_mu ne (by tauto)
    refine ⟨w,nz,?_⟩
    rw [combined,ite_eq_right (by decide : ¬false=true),control_form hs,control_form hs,
      a,c,h]
    funext j
    simp only [signedV,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  | true =>
    simp only [accepts,realItem,↓reduceIte,par_kind] at bad
    simp only [bundle,↓reduceIte,mem_insert,mem_singleton,not_or] at out
    have h := par_lt i
    unfold kind at bad
    split_ifs at bad <;> omega
end JFive
