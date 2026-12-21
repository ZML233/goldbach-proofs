import Mathlib

namespace PlaneRecovery
noncomputable section
open Finset Submodule Module
open scoped Classical

lemma drop {R E : Type} [Field R] [AddCommGroup E] [Module R E] [FiniteDimensional R E]
    (W : Submodule R E) (l : E →ₗ[R] R) {x : E} (hx : x ∈ W) (hn : l x ≠ 0) :
    finrank R (W ⊓ l.ker : Submodule R E) + 1 = finrank R W := by
  have h : x ∉ W ⊓ l.ker := fun t => hn (LinearMap.mem_ker.mp t.2)
  rw [←finrank_sup_span_singleton h]
  have he : W ⊓ l.ker ⊔ R ∙ x = W := by
    refine le_antisymm (sup_le inf_le_left (span_le.mpr (Set.singleton_subset_iff.mpr hx))) ?_
    intro y hy
    let z := (l y/l x) • x
    refine mem_sup.mpr ⟨y-z,⟨W.sub_mem hy (W.smul_mem _ hx),LinearMap.mem_ker.mpr ?_⟩,
      z,mem_span_singleton.mpr ⟨_,rfl⟩,sub_add_cancel ..⟩
    rw [map_sub,show z = (l y/l x) • x by rfl,map_smul,smul_eq_mul,div_mul_cancel₀ _ hn,sub_self]
  rw [he]

lemma extractRows {E ι : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (good : ι → Prop) (l : ι → E →ₗ[ℝ] ℝ) (n : ℕ) (W : Submodule ℝ E) (hd : finrank ℝ W = n)
    (h : ∀ x ∈ W, (∀ i, good i → l i x = 0) → x = 0) :
    ∃ F : Finset ι, F.card = n ∧ (∀ i ∈ F, good i ∧ ∃ y ∈ W, l i y ≠ 0) ∧
      ∀ x ∈ W, (∀ i ∈ F, l i x = 0) → x = 0 := by
  induction n generalizing W with
  | zero =>
    refine ⟨∅,rfl,by simp,?_⟩
    rw [Submodule.finrank_eq_zero.mp hd]
    simp
  | succ n ih =>
    obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (show W ≠ ⊥ by intro he; have := Submodule.finrank_eq_zero.mpr he; omega)
    obtain ⟨i,hi,ha⟩ : ∃ i, good i ∧ l i x ≠ 0 := by
      by_contra! e
      exact hx0 (h x hx e)
    have hr := drop W (l i) hx ha
    obtain ⟨F,hF,hg,hf⟩ := ih (W ⊓ (l i).ker) (by omega)
      (fun y hy => h y hy.1)
    have hm : i ∉ F := by
      intro h'
      obtain ⟨y,hy,hy'⟩ := (hg i h').2
      exact hy' (LinearMap.mem_ker.mp hy.2)
    · refine ⟨insert i F,by rw [card_insert_of_notMem hm,hF],?_,?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl|hj
        · exact ⟨hi,x,hx,ha⟩
        obtain ⟨h',y,hy,hy'⟩ := hg j hj
        exact ⟨h',y,hy.1,hy'⟩
      · intro y hy hh
        exact hf y ⟨hy,LinearMap.mem_ker.mpr (hh i (mem_insert_self ..))⟩
          (fun j hj => hh j (mem_insert_of_mem hj))

abbrev F := ZMod 2
abbrev V (k : ℕ) := Fin k → F
abbrev Plane (k : ℕ) := Submodule F (V k)
variable {k : ℕ}

def dot (v : V k) : V k →ₗ[F] F where
  toFun x := ∑ i, v i * x i
  map_add' x y := by simp [mul_add,sum_add_distrib]
  map_smul' c x := by simp [mul_sum,mul_left_comm]

lemma swap (x y : V k) : dot x y = dot y x := by simp [dot,mul_comm]

def sign (t : F) : ℝ := if t = 0 then 1 else -1
def ch (v x : V k) := sign (dot v x)

lemma mult (a b : F) : sign (a-b) = sign a * sign b := by
  have h : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a = b := by decide
  by_cases ha : a=0
  · simp [ha,sign]
  by_cases hb : b=0
  · simp [hb,sign]
  rw [h a b ha hb]
  simp [sign,hb]

lemma sub_ch (x y v : V k) : ch v (x-y) = ch v x * ch v y := by
  rw [ch,map_sub,mult]; rfl

def pts (U : Plane k) := univ.filter (fun x => x ∈ U)
@[simp] lemma mpt (U : Plane k) (x : V k) : x ∈ pts U ↔ x ∈ U := by simp [pts]

lemma vanish (v : V k) (U : Plane k) (x : V k) (hx : x ∈ U) (hne : dot v x ≠ 0) :
    ∑ u ∈ pts U, ch v u = 0 := by
  have h : (∑ u ∈ pts U, ch v u) = ∑ u ∈ pts U, -ch v u := by
    refine sum_bij (fun u _ => u-x) ?_ (fun a _ b _ e => sub_left_injective e) ?_ ?_
    · exact fun u hu => (mpt ..).mpr (U.sub_mem ((mpt ..).mp hu) hx)
    · intro y hy
      exact ⟨y+x,(mpt ..).mpr (U.add_mem ((mpt ..).mp hy) hx),add_sub_cancel_right ..⟩
    · intro u _
      rw [sub_ch,show ch v x = -1 by simp [ch,sign,hne] ]
      ring
  rw [sum_neg_distrib] at h
  linarith

lemma orth (x : V k) :
    (∑ v : V k, ch v x) = if x=0 then (Fintype.card (V k):ℝ) else 0 := by
  split
  · subst x; simp [ch,sign]
  · rename_i h
    obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! he; exact h (funext he)
    have hd : dot x (Pi.single i 1) ≠ 0 := by
      simpa [dot, Pi.single_apply] using hi
    have hv := vanish x ⊤ _ (mem_top : Pi.single i 1 ∈ (⊤ : Plane k)) hd
    rw [show pts (⊤ : Plane k) = univ by ext; simp] at hv
    exact (sum_congr rfl (fun v _ => congrArg sign (swap v x))).trans hv

def ft (f : V k → ℝ) (x : V k) := ∑ v, ch v x * f v
def score (U : Plane k) : (V k → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ x ∈ univ.filter (fun x => ∀ u ∈ U, dot x u=0), f x
  map_add' _ _ := by simp [sum_add_distrib]
  map_smul' _ _ := by simp [mul_sum]

lemma score_zero (U : Plane k) (f : V k → ℝ) (h : score U f = 0) :
    ∑ u ∈ pts U, ft f u = 0 := by
  unfold ft
  rw [sum_comm]
  apply Eq.trans _ (show ((pts U).card:ℝ) * score U f = 0 by rw [h,mul_zero])
  change _ = _ * ∑ x ∈ univ.filter (fun x => ∀ u ∈ U, dot x u = 0), f x
  rw [mul_sum,sum_filter]
  apply sum_congr rfl
  intro x _
  rw [←sum_mul]
  split
  · rename_i he
    rw [sum_congr rfl (g:=fun _ => (1:ℝ)) (fun u hu => by
      simp [ch,sign,he u ((mpt ..).mp hu)])]
    simp
  · rename_i he
    push Not at he
    obtain ⟨u,hu,hd⟩ := he
    rw [vanish x U u hu hd,zero_mul]

variable {k : ℕ}
lemma ft_inj (f : V k → ℝ) (hf : ∀ x, ft f x = 0) : f = 0 := by
  funext y
  have h : (∑ x, ch x y * ft f x) = 0 := by simp [hf]
  simp only [ft,mul_sum] at h
  rw [sum_comm] at h
  have he (v : V k) : (∑ x, ch x y * (ch v x * f v)) =
      (if y=v then (Fintype.card (V k):ℝ) else 0) * f v := by
    simp_rw [←mul_assoc,show ∀ x, ch v x = ch x v from fun x => congrArg sign (swap ..),
      ←sub_ch]
    rw [←sum_mul,orth]
    simp only [sub_eq_zero]
  simp_rw [he,ite_mul,zero_mul] at h
  have h' : (Fintype.card (V k):ℝ)* f y = 0 := by simpa using h
  exact (mul_eq_zero.mp h').resolve_left (by positivity)

def admiss (B : Plane k) (r : ℕ) (U : Plane k) :=
  finrank F U = r ∧ (U=B ∨ finrank F (U ⊓ B : Plane k) = r-1)

lemma neighbor {r : ℕ} {B W : Plane k} (hB : finrank F B = r)
    (hw : B ≤ W) (hd : finrank F W = r+1) (v x : V k) (hx : x ∈ W)
    (hn : dot v x ≠ 0) : admiss B r (W ⊓ (dot v).ker) := by
  let U := W ⊓ (dot v).ker
  have hu : finrank F U = r := Nat.succ.inj ((drop W _ hx hn).trans hd)
  refine ⟨hu,?_⟩
  have hle : U ⊔ B ≤ W := sup_le inf_le_left hw
  have h₁ := (Submodule.finrank_mono hle).trans hd.le
  have h₂ := finrank_sup_add_finrank_inf_eq U B
  have h₃ : finrank F (U ⊓ B : Plane k) ≤ r :=
    (Submodule.finrank_mono (inf_le_left : U ⊓ B ≤ U)).trans hu.le
  by_cases h : finrank F (U ⊓ B : Plane k) = r
  · exact Or.inl ((eq_of_le_of_finrank_eq inf_le_left (h.trans hu.symm)).symm.trans
      (eq_of_le_of_finrank_eq inf_le_right (h.trans hB.symm)))
  · right; change finrank F (U ⊓ B : Plane k) = r-1; omega

/- Average over the hyperplanes missing x. The character factor makes
the other slices vanish before using orthogonality. -/
lemma recover {r : ℕ} {B W : Plane k} (hB : finrank F B = r) (hw : B ≤ W)
    (hd : finrank F W = r+1) (f : V k → ℝ) (hf : f 0 = 0)
    (hs : ∀ U, admiss B r U → ∑ u ∈ pts U, f u = 0) (x : V k) (hx : x ∈ W)
    (hx0 : x ≠ 0) : f x = ∑ u ∈ pts W, f u := by
  have row (v : V k) :
      ∑ u ∈ pts W, (1 - ch v x) * (1 + ch v u) * f u = 0 := by
    by_cases h : dot v x = 0
    · simp [ch,sign,h]
    have he := hs _ (neighbor hB hw hd v x hx h)
    have eq : pts (W ⊓ (dot v).ker) = (pts W).filter (fun u => dot v u = 0) := by
      ext u; simp
    rw [eq,sum_filter] at he
    rw [←mul_zero (4:ℝ),←he,mul_sum]
    apply sum_congr rfl
    intro u _
    by_cases hu : dot v u = 0 <;> norm_num [ch,sign,h,hu]
  let n : ℝ := Fintype.card (V k)
  have col (u : V k) :
      (∑ v, (1-ch v x) * (1+ch v u) * f u) = n*f u - (if x=u then n*f u else 0) := by
    have he (v : V k) : (1-ch v x)*(1+ch v u) = 1 + ch v u - ch v x - ch v (x-u) := by
      rw [sub_ch]; ring
    simp_rw [he]
    rw [←sum_mul,sum_sub_distrib,sum_sub_distrib,sum_add_distrib,orth,orth,orth]
    simp only [sub_eq_zero,ite_eq_right hx0]
    by_cases hu : u=0
    · simp [hu,hf]
    by_cases heq : x=u <;> simp [n,hu,heq]
  have h : (∑ v, ∑ u ∈ pts W, (1-ch v x)*(1+ch v u)*f u) = 0 := by simp [row]
  rw [sum_comm] at h
  simp_rw [col] at h
  rw [sum_sub_distrib,←mul_sum,sum_ite_eq,ite_eq_left ((mpt ..).mpr hx)] at h
  exact mul_left_cancel₀ (by unfold n; positivity : n ≠ 0) (sub_eq_zero.mp h).symm

variable {k : ℕ}
def total : (V k → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ x, f x
  map_add' _ _ := by simp [sum_add_distrib]
  map_smul' _ _ := by simp [mul_sum]

lemma separate {r : ℕ} (hr : 0 < r) (hk : r < k) (B : Plane k) (hB : finrank F B = r)
    (f : V k → ℝ) (hf : f ∈ total.ker) (hs : ∀ U, admiss B r U → score U f = 0) : f = 0 := by
  have h0 : ft f 0 = 0 := by
    simp only [ft,ch,map_zero,sign,ite_true,one_mul]
    exact LinearMap.mem_ker.mp hf
  have hall (U) (hU : admiss B r U) := score_zero U f (hs U hU)
  obtain ⟨z,hz,hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show B ≠ ⊥ by intro he; have := Submodule.finrank_eq_zero.mpr he; omega)
  have htop : B ≠ ⊤ := by
    intro he
    rw [he,finrank_top,finrank_pi,Fintype.card_fin] at hB
    omega
  apply ft_inj
  intro x
  by_cases hx0 : x=0
  · exact hx0 ▸ h0
  obtain ⟨y,hy,hxy⟩ : ∃ y ∉ B, x ∈ B ⊔ F ∙ y := by
    by_cases hx : x ∈ B
    · obtain ⟨y,hy⟩ : ∃ y, y ∉ B := by
        by_contra! hh
        exact htop (top_unique (fun t _ => hh t))
      exact ⟨y,hy,mem_sup.mpr ⟨x,hx,0,zero_mem _,add_zero _⟩⟩
    exact ⟨x,hx,mem_sup.mpr ⟨0,zero_mem _,x,mem_span_singleton_self _,zero_add _⟩⟩
  let W := B ⊔ F ∙ y
  have hw : B ≤ W := le_sup_left
  have hd : finrank F W = r+1 := by rw [finrank_sup_span_singleton hy,hB]
  let S := (pts B).erase 0
  have hS : S.Nonempty := ⟨z,mem_erase.mpr ⟨hz0,(mpt ..).mpr hz⟩⟩
  have he : ∑ u ∈ S, ft f u = 0 := by
    have h := hall B ⟨hB,Or.inl rfl⟩
    rw [←sum_erase_add _ _ (show (0:V k) ∈ pts B by simp),h0,add_zero] at h
    exact h
  have eq (u) (hu : u ∈ S) : ft f u = ft f x := by
    obtain ⟨hne,ht⟩ := mem_erase.mp hu
    exact (recover hB hw hd _ h0 hall u (hw ((mpt ..).mp ht)) hne).trans
      (recover hB hw hd _ h0 hall x hxy hx0).symm
  rw [sum_congr rfl eq,sum_const,nsmul_eq_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (by exact_mod_cast (card_pos.mpr hS).ne')

lemma size (k : ℕ) : finrank ℝ (total (k:=k)).ker = 2^k - 1 := by
  have ht : total (k:=k) (fun _ => 1) ≠ 0 := by simp [total]
  have h := drop (⊤ : Submodule ℝ (V k → ℝ)) total (mem_top : (fun _ => (1:ℝ)) ∈ _) ht
  rw [top_inf_eq,finrank_top,finrank_pi,Fintype.card_fun,ZMod.card,Fintype.card_fin] at h
  omega

end
end PlaneRecovery
open PlaneRecovery

theorem Conjectures.TriangleLogSaving.By24 : (open scoped Classical in
∀ k r : ℕ, 0 < r → r < k →
let V := Fin k → ZMod 2
let score := fun (U : Submodule (ZMod 2) V) (w : V → ℝ) =>
  ∑ x ∈ (Finset.univ : Finset V).filter (fun x => ∀ u ∈ U, (∑ i, x i * u i) = 0), w x
∀ B : Submodule (ZMod 2) V, Module.finrank (ZMod 2) B = r →
  ∃ F : Finset (Submodule (ZMod 2) V), F.card = 2^k - 1 ∧
    (∀ U ∈ F, Module.finrank (ZMod 2) U = r ∧
      (U = B ∨ Module.finrank (ZMod 2) (U ⊓ B : Submodule (ZMod 2) V) = r-1)) ∧
    ∀ f h : V → ℝ, (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ h x) →
      (∑ x, f x) = (∑ x, h x) → (∀ U ∈ F, score U f = score U h) → f = h) := by
  classical
  intro k r hr hk V score B hB
  obtain ⟨A,hA,hg,ha⟩ := extractRows (admiss B r) PlaneRecovery.score _
    (total (k:=k)).ker (size k) (separate hr hk B hB)
  refine ⟨A,hA,fun U hU => (hg U hU).1,?_⟩
  intro f h _ _ he hh
  apply sub_eq_zero.mp
  apply ha
  · rw [LinearMap.mem_ker,map_sub]
    exact sub_eq_zero.mpr he
  · intro U hu
    rw [map_sub]
    exact sub_eq_zero.mpr (hh U hu)
