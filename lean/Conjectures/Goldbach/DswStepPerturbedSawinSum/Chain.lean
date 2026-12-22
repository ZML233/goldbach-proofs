import Conjectures.Goldbach.DswStepPerturbedSawinSum.SingleRow
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Transitions
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Saturation
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Powers

/- RankTensor -/
section
open Finset Fruit.Fiber.Koszul Fruit.Rank.Tate
open scoped Classical
noncomputable section
namespace Fruit.Rank.Tensor

variable {A J K L R V : Type} [LinearOrder A] [Fintype A] [CommRing R]
  [AddCommGroup V] [Module R V]

/- The cell s has one relation in each row of s. Each remaining row
has its own generator. The choice of a common or independent variable
is made by the index function at the edge. -/
def diff (F : A → Module.End R V) : Module.End R (Cube A V) :=
  ∑ i, coeff A (F i) * cut R V i

lemma component (F : A → Module.End R V) (x : Cube A V) (s : Finset A) :
    diff F x s = ∑ i, if i ∈ s then 0 else parity R i s • F i (x (insert i s)) := by
  rw [diff,LinearMap.sum_apply,Finset.sum_apply]
  apply sum_congr rfl
  intro i _
  rw [mul_apply_eq_comp,coeff_apply,cut_apply]
  split
  · rw [map_zero]
  · rw [map_smul]

omit [Fintype A] in
lemma edge_pair (F : A → Module.End R V) (i j : A) :
    coeff A (F i) * cut R V i * (coeff A (F j) * cut R V j) =
      coeff A (F i * F j) * (cut R V i * cut R V j) := by
  rw [map_mul, ← mul_assoc, mul_assoc (coeff A (F i)) (cut R V i),
    ← coeff_cut, ← mul_assoc, mul_assoc]

theorem square (F : A → Module.End R V) (h : ∀ i j, i ≠ j → F i * F j = F j * F i) :
    diff F * diff F = 0 := by
  apply square_sum
  · intro i
    rw [edge_pair, cut_square, mul_zero]
  · intro i j hij
    rw [edge_pair,edge_pair,h i j hij,← mul_add,cut_cut R V i j hij,mul_zero]

theorem morphism {W : Type} [AddCommGroup W] [Module R W]
    {F : A → Module.End R V} {G : A → Module.End R W}
    (T : V →ₗ[R] W) (h : ∀ i x, T (F i x) = G i (T x)) (x : Cube A V) (s : Finset A) :
    T (diff F x s) = diff G (fun t => T (x t)) s := by
  rw [component,component,map_sum]
  apply sum_congr rfl
  intro i _
  split
  · rw [map_zero]
  · rw [map_smul,h]

section
/- Koszul sign of the ordered list of odd slots under a row
permutation. The product over ordered pairs makes removal of one
odd slot a direct coefficient calculation. -/
variable (R) (σ : Equiv.Perm A)

abbrev twist (s : Finset A) : R := Fruit.Silent.Tate.twist R σ s

omit [Fintype A] in
lemma send_image (s : Finset A) : Digits.send σ s = s.image σ := by
  rw [Digits.send,Finset.map_eq_image]
  rfl

omit [Fintype A] in
lemma remove_sign {s : Finset A} {i : A} (hi : i ∉ s) :
    twist R σ (insert i s) * parity R (σ i) (s.image σ) =
      parity R i s * twist R σ s := by
  rw [← send_image]
  exact Digits.twist_face σ hi

variable {R}

def permute (T : Finset A → Module.End R V) (x : Cube A V) : Cube A V :=
  fun s => twist R σ (s.image σ.symm) • T (s.image σ.symm) (x (s.image σ.symm))

omit [Fintype A] in
lemma permute_at (T : Finset A → Module.End R V) (x : Cube A V) (s : Finset A) :
    permute σ T x (s.image σ) = twist R σ s • T s (x s) := by
  simp [permute,image_image,Function.comp_def]

theorem chain (F : A → Module.End R V) (T : Finset A → Module.End R V)
    (he : ∀ s i, i ∉ s → ∀ y, F (σ i) (T (insert i s) y) = T s (F i y))
    (x : Cube A V) :
    diff F (permute σ T x) = permute σ T (diff F x) := by
  funext u
  obtain ⟨s,rfl⟩ : ∃ s : Finset A, s.image σ = u :=
    ⟨u.image σ.symm,by simp [image_image,Function.comp_def]⟩
  rw [component,permute_at,component,map_sum,Finset.smul_sum]
  conv_lhs => rw [← Equiv.sum_comp σ]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ s
  · rw [ite_eq_left (mem_image_of_mem σ hi),ite_eq_left hi,map_zero,smul_zero]
  have hn : σ i ∉ s.image σ := by rw [← send_image,Digits.mem_send]; exact hi
  rw [ite_eq_right hn,ite_eq_right hi,← image_insert,permute_at,map_smul,map_smul,
    he s i hi, smul_smul,smul_smul,mul_comm _ (twist R σ (insert i s)),remove_sign R σ hi,
    mul_comm (parity R i s)]

end

abbrev Letters (A J K : Type) := (A → J) × (K →₀ ℕ)
abbrev Words (A J K R : Type) [Zero R] := Letters A J K →₀ R

def height (s : Finset A) (z : Letters A J K) := z.2.degree + s.card

variable [Fintype J]

def edge (R : Type) [CommRing R] (v : A → J → K) (i : A) :
    Module.End R (Words A J K R) :=
  Finsupp.linearCombination R fun z : Letters A J K =>
    ∑ j, unitVec R (Function.update z.1 i j,z.2 + Line.inc (v i j))

omit [Fintype A] in
lemma edge_unit (R : Type) [CommRing R] (v : A → J → K) (i : A) (w : A → J) (u : K →₀ ℕ) :
    edge R v i (unitVec R (w,u)) =
      ∑ j, unitVec R (Function.update w i j,u + Line.inc (v i j)) := lc_unit _ _

lemma edge_comm (R : Type) [CommRing R] (v : A → J → K) (i j : A) (h : i ≠ j) :
    edge R v i * edge R v j = edge R v j * edge R v i := by
  apply linear_test
  rintro ⟨w,u⟩
  rw [mul_apply_eq_comp,mul_apply_eq_comp,edge_unit,edge_unit,map_sum,map_sum]
  simp only [edge_unit]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  have he : Function.update (Function.update w j b) i a =
      Function.update (Function.update w i a) j b := by
    funext k
    by_cases hi : k = i
    · simp [hi,h]
    by_cases hj : k = j
    · simp [hj,h.symm]
    simp [hi,hj]
  rw [he,add_right_comm u]

theorem differential_square (R : Type) [CommRing R] (v : A → J → K) :
    diff (edge R v) * diff (edge R v) = 0 := square _ (edge_comm _ _)

lemma edge_lower (R : Type) [CommRing R] (v : A → J → K) (i : A)
    {s : Finset A} (hi : i ∉ s) :
    Filtered (height (J := J) (K := K) (insert i s)) (height s) (edge R v i) := by
  apply filtered_of_units
  rintro ⟨w,u⟩
  rw [edge_unit]
  apply Submodule.sum_mem
  intro j _
  apply unit_mem
  simp only [height,map_add,Line.degree_inc,card_insert_of_notMem hi]
  omega

/- Relations have a single letter choice. The extra coordinates of
an ambient word over those slots are fixed at the designated letter. -/
def sliceAt (R : Type) [CommRing R] (K : Type) (c : J) (s : Finset A) :
    Submodule R (Words A J K R) :=
  Submodule.span R {x | ∃ (w : A → J) (u : K →₀ ℕ), (∀ i ∈ s, w i = c) ∧ x = unitVec R (w,u)}

lemma edge_mem (v : A → J → K) (i : A) (c : J) {s : Finset A} (hi : i ∉ s)
    {x : Words A J K R} (hx : x ∈ sliceAt R K c (insert i s)) :
    edge R v i x ∈ sliceAt R K c s := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,u,hw,rfl⟩ := hx
    rw [edge_unit]
    apply Submodule.sum_mem
    intro j _
    apply Submodule.subset_span
    refine ⟨Function.update w i j,u+Line.inc (v i j),?_,rfl⟩
    intro k hk
    have h : k ≠ i := by rintro rfl; exact hi hk
    rw [Function.update_of_ne h]
    exact hw _ (mem_insert_of_mem hk)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ h g => rw [map_add]; exact Submodule.add_mem _ h g
  | smul a x _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

theorem diff_mem (v : A → J → K) (c : J) {x : Cube A (Words A J K R)}
    (hx : ∀ s, x s ∈ sliceAt R K c s) (s : Finset A) :
    diff (edge R v) x s ∈ sliceAt R K c s := by
  rw [component]
  apply Submodule.sum_mem
  intro i _
  split
  · exact Submodule.zero_mem _
  · rename_i hi
    exact Submodule.smul_mem _ _ (edge_mem v i c hi (hx _))

def merge (A J R : Type) [CommRing R] (f : K → L) :
    Words A J K R →ₗ[R] Words A J L R :=
  Finsupp.linearCombination R fun z : Letters A J K => unitVec R (z.1,z.2.mapDomain f)

omit [Fintype A] [Fintype J] [LinearOrder A] in
lemma merge_unit (R : Type) [CommRing R] (f : K → L) (w : A → J) (u : K →₀ ℕ) :
    merge A J R f (unitVec R (w,u)) = unitVec R (w,u.mapDomain f) := lc_unit _ _

lemma merge_lower (R : Type) [CommRing R] (f : K → L) (s : Finset A) :
    Filtered (height s) (height s) (merge A J R f) := by
  apply filtered_of_units
  rintro ⟨w,u⟩
  rw [merge_unit]
  apply unit_mem
  simp [height,Finsupp.degree_mapDomain]

lemma merge_edge (R : Type) [CommRing R] (v : A → J → K) (f : K → L) (i : A) :
    (merge A J R f).comp (edge R v i) =
      (edge R (fun a j => f (v a j)) i).comp (merge A J R f) := by
  apply linear_test
  rintro ⟨w,u⟩
  rw [LinearMap.comp_apply,LinearMap.comp_apply,edge_unit,merge_unit,map_sum,edge_unit]
  apply sum_congr rfl
  intro j _
  rw [merge_unit, Line.inc,Finsupp.mapDomain_add,Finsupp.mapDomain_single]
  rfl

theorem to_shared (x : Cube A (Words A J (A × J) R)) (s : Finset A) :
    merge A J R (Prod.snd : A × J → J) (diff (edge R (Prod.mk : A → J → A × J)) x s) =
      diff (edge R (fun _ : A => @id J)) (fun t => merge A J R (Prod.snd : A × J → J) (x t)) s := by
  apply morphism (F := edge R (Prod.mk : A → J → A × J)) (G := edge R (fun _ : A => @id J))
    (merge A J R (Prod.snd : A × J → J))
  intro i z
  exact LinearMap.congr_fun (merge_edge R (Prod.mk : A → J → A × J) Prod.snd i) z

def bottom (R : Type) [CommRing R] (v : A → J → K) : Submodule R (Words A J K R) :=
  Submodule.span R {x | ∃ i w u, x = edge R v i (unitVec R (w,u))}

omit [Fintype A] in
lemma edge_bottom (v : A → J → K) (i : A) (x : Words A J K R) :
    edge R v i x ∈ bottom R v := by
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y h g => rw [map_add]; exact Submodule.add_mem _ h g
  | single z r =>
    obtain ⟨w,u⟩ := z
    have hh : Finsupp.single (w,u) r = r • unitVec R (w,u) := by
      rw [unitVec,Finsupp.smul_single,smul_eq_mul,mul_one]
    rw [hh,map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,w,u,rfl⟩)

theorem bottom_exact (v : A → J → K) (c : J) (z : Words A J K R) :
    z ∈ bottom R v ↔ ∃ x : Cube A (Words A J K R),
      (∀ s, x s ∈ sliceAt R K c s) ∧ diff (edge R v) x ∅ = z := by
  constructor
  · intro hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i,w,u,rfl⟩ := hz
      let w' := Function.update w i c
      let x := fun s : Finset A => if s = {i} then unitVec R (w',u) else 0
      refine ⟨x,?_,?_⟩
      · intro s
        by_cases h : s = {i}
        · subst s
          rw [show x {i} = unitVec R (w',u) from ite_eq_left rfl]
          exact Submodule.subset_span ⟨w',u,by simp [w'],rfl⟩
        · rw [show x s = 0 from ite_eq_right h]
          exact Submodule.zero_mem _
      rw [component]
      simp [parity,x,edge_unit,w']
      rw [sum_eq_single i]
      · simp [edge_unit]
      · intro k _ hk
        rw [ite_eq_right hk,map_zero]
      · simp
    | zero => exact ⟨0,fun _ => Submodule.zero_mem _,by rw [map_zero]; rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨a,ha,rfl⟩ := hx
      obtain ⟨b,hb,rfl⟩ := hy
      exact ⟨a+b,fun s => Submodule.add_mem _ (ha s) (hb s),by rw [map_add,Pi.add_apply]⟩
    | smul a x _ hx =>
      obtain ⟨b,hb,rfl⟩ := hx
      exact ⟨a • b,fun s => Submodule.smul_mem _ a (hb s),by rw [map_smul,Pi.smul_apply]⟩
  · rintro ⟨x,_,rfl⟩
    rw [component]
    apply Submodule.sum_mem
    intro i _
    rw [ite_eq_right (notMem_empty _)]
    exact Submodule.smul_mem _ _ (edge_bottom _ _ _)

section
open Dwork
variable {p : ℕ} [Fact p.Prime]

def complete (p : ℕ) [Fact p.Prime] (v : A → J → K) (i : A) :
    Module.End ℂ_[p] (Ball p (Letters A J K)) :=
  (Tate.extend (edge (padicValSubring p) v i)).toLinearMap

theorem complete_lower (p : ℕ) [Fact p.Prime] (v : A → J → K)
    {i : A} {s : Finset A} (hi : i ∉ s) :
    Lower (height (insert i s)) (height s) (edge (padicValSubring p) v i) :=
  (edge_lower _ _ _ hi).lower

theorem completed_square (p : ℕ) [Fact p.Prime] (v : A → J → K) :
    diff (complete p v) * diff (complete p v) = 0 := by
  apply square
  intro i j hij
  have h := edge_comm (padicValSubring p) v i j hij
  change (edge _ v i).comp (edge _ v j) = (edge _ v j).comp (edge _ v i) at h
  have he := congrArg (fun T => Tate.extend T) h
  rw [Tate.extend_comp,Tate.extend_comp] at he
  exact LinearMap.ext fun x => DFunLike.congr_fun he x

theorem completed_shared (x : Cube A (Ball p (Letters A J (A × J)))) (s : Finset A) :
    Tate.extend (merge A J (padicValSubring p) (Prod.snd : A × J → J)) (diff (complete p (Prod.mk : A → J → A × J)) x s) =
      diff (complete p (fun _ : A => @id J))
        (fun t => Tate.extend (merge A J (padicValSubring p) (Prod.snd : A × J → J)) (x t)) s := by
  apply morphism (F := complete p (Prod.mk : A → J → A × J))
    (G := complete p (fun _ : A => @id J))
    (Tate.extend (merge A J (padicValSubring p) (Prod.snd : A × J → J))).toLinearMap
  intro i y
  have he := congrArg (fun T => Tate.extend T) (merge_edge (padicValSubring p) (Prod.mk : A → J → A × J) Prod.snd i)
  rw [Tate.extend_comp,Tate.extend_comp] at he
  exact DFunLike.congr_fun he y

end
end Fruit.Rank.Tensor
end
end

/- RankChain -/
section
open Finset Dwork Fruit.Silent.Tate
open Fruit.Rank.Tate (unitVec linear_test lc_unit wordWeight Ball Travel)
open scoped Classical
noncomputable section
namespace Fruit.Rank.Tensor

variable {A B E G J K R : Type} {p : ℕ} [Fact p.Prime] [CommRing R]

/- Forget a dummy generator or put it back. Neither operation changes
any parameter exponent. -/
def label (R J : Type) [CommRing R] (f : E → G) :
    ((E × (J →₀ ℕ)) →₀ R) →ₗ[R] ((G × (J →₀ ℕ)) →₀ R) :=
  Finsupp.linearCombination R fun z : E × (J →₀ ℕ) => unitVec R (f z.1,z.2)

lemma label_unit (R : Type) [CommRing R] (f : E → G) (e : E) (u : J →₀ ℕ) :
    label R J f (unitVec R (e,u)) = unitVec R (f e,u) := lc_unit _ _

def relabel (p : ℕ) [Fact p.Prime] (J : Type) (f : E → G) :
    Coeffs p E J →L[ℂ_[p]] Coeffs p G J := Tate.extend (label (padicValSubring p) J f)

lemma relabel_basis (f : E → G) (e : E) (u : J →₀ ℕ) :
    relabel p J f (basis p e u) = basis p (f e) u := by
  change Tate.extend (label (padicValSubring p) J f) (Tate.basis p (e,u)) = Tate.basis p (f e,u)
  rw [Tate.extend_basis]
  change Tate.includeFinite (label (padicValSubring p) J f (unitVec _ (e,u))) = _
  rw [label_unit]
  exact Tate.include_single _

lemma relabel_eq (f : E → G) :
    relabel p J f = (labels (some ∘ f) : Coeffs p E J →L[ℂ_[p]] Coeffs p G J) := by
  apply ext_basis
  intro e m
  rw [relabel_basis,labels_basis]
  rfl

lemma relabel_var (f : E → G) (j : J) (x : Coeffs p E J) :
    relabel p J f (mulVar j x) = mulVar j (relabel p J f x) := by
  have h : (relabel p J f).comp (mulVar j) = (mulVar j).comp (relabel p J f) := by
    apply ext_basis
    intro e m
    simp only [ContinuousLinearMap.comp_apply,mulVar,shift_basis,relabel_basis]
  exact DFunLike.congr_fun h x

lemma relabel_cancel (c : E) (x : Coeffs p Unit J) :
    relabel p J (fun _ : E => ()) (relabel p J (fun _ : Unit => c) x) = x := by
  have h : (relabel p J (fun _ : E => ())).comp (relabel p J (fun _ : Unit => c)) =
      ContinuousLinearMap.id ℂ_[p] (Coeffs p Unit J) := by
    apply ext_basis
    rintro ⟨⟩ m
    rw [ContinuousLinearMap.comp_apply,relabel_basis,relabel_basis,ContinuousLinearMap.id_apply]
  exact DFunLike.congr_fun h x

def odd (c : E) (T : Operator p Unit J) : Operator p E J :=
  (relabel p J (fun _ : Unit => c)).comp (T.comp (relabel p J (fun _ : E => ())))

lemma odd_pad (c : E) (T : Operator p Unit J) :
    odd c T = (relation c).pad T := by
  rw [odd,relabel_eq,relabel_eq]
  rfl

lemma odd_semilinear (c : E) {T : Operator p Unit J} {π : Equiv.Perm J}
    {q : ℂ_[p]} {a : J → ℂ_[p]} (h : Semilinear T π q a) :
    Semilinear (odd c T) π q a := by
  intro j x
  simp only [odd,ContinuousLinearMap.comp_apply,relabel_var,h j,map_add,map_smul]

lemma odd_bound (c : E) {ρ : ℝ} (hr : 0 ≤ ρ) (hu : ρ ≤ 1) {T : Operator p Unit J}
    (h : Travel ρ (wordWeight (fun _ : Unit => 1)) T) :
    Travel ρ (wordWeight (fun _ : E => 1)) (odd c T) := by
  have he : Tate.Filtered (wordWeight (fun _ : Unit => 1)) (wordWeight (fun _ : E => 1))
      (label (padicValSubring p) J (fun _ => c)) := by
    apply Tate.filtered_of_units
    rintro ⟨⟨⟩,u⟩
    rw [label_unit]
    exact Tate.unit_mem le_rfl
  exact (h.pre hr _ (Tate.norm_extend
    (label (padicValSubring p) J (fun _ : E => ())))).post hr hu he.lower

section
variable [Fintype J]

/- At a fixed output, exactly one new generator is possible. Sum
over the old generator and remove its prescribed unit exponent. -/
lemma edge_coeff (get : E → J) (put : E → J → E)
    (read : ∀ w j, get (put w j) = j) (write : ∀ w, put w (get w) = w)
    (last : ∀ w j k, put (put w j) k = put w k)
    (v : J → K) (T : Operator p E K)
    (hT : ∀ w u, T (basis p w u) = ∑ j, basis p (put w j) (u + Line.inc (v j)))
    (x : Coeffs p E K) (f : E) (n : K →₀ ℕ) :
    T x (f,n) = if Line.inc (v (get f)) ≤ n then
      ∑ j, x (put f j,n-Line.inc (v (get f))) else 0 := by
  let U : Coeffs p E K →L[ℂ_[p]] ℂ_[p] :=
    if Line.inc (v (get f)) ≤ n then
      ∑ j, WeightedC0.coordCLM (put f j,n-Line.inc (v (get f))) else 0
  have h : (WeightedC0.coordCLM (f,n)).comp T = U := by
    apply ext_basis
    intro w u
    rw [ContinuousLinearMap.comp_apply,WeightedC0.coordCLM_apply,hT,WeightedC0.sum_apply,
      sum_eq_single (get f)]
    · rw [basis_apply]
      by_cases hn : Line.inc (v (get f)) ≤ n
      · simp only [U,ite_eq_left hn,ContinuousLinearMap.sum_apply,WeightedC0.coordCLM_apply]
        rw [sum_eq_single (get w),basis_apply]
        · have he : f = put w (get f) ↔ put f (get w) = w := by
            constructor
            · intro hf
              calc
                _ = put (put w (get f)) (get w) := congrArg (fun z => put z (get w)) hf
                _ = _ := by rw [last,write]
            · intro hf
              calc
                _ = put (put f (get w)) (get f) := by rw [last,write]
                _ = _ := congrArg (fun z => put z (get f)) hf
          have hu : n = u + Line.inc (v (get f)) ↔ n-Line.inc (v (get f)) = u := by
            constructor
            · intro heq
              rw [heq,add_tsub_cancel_right]
            · intro heq
              rw [← heq,tsub_add_cancel_of_le hn]
          simp only [he,hu]
        · intro j _ hj
          have hh : put f j ≠ w := fun he => hj ((read f j).symm.trans (congrArg get he))
          simp [basis_apply,hh]
        · simp
      · have hu : n ≠ u + Line.inc (v (get f)) := by
          intro he
          apply hn
          rw [he]
          exact le_add_left le_rfl
        simp [U,hn,hu]
    · intro j _ hj
      have hh : f ≠ put w j := fun he => hj (((congrArg get he).trans (read w j)).symm)
      simp [basis_apply,hh]
    · simp
  have he := DFunLike.congr_fun h x
  by_cases hn : Line.inc (v (get f)) ≤ n <;>
    simpa only [ContinuousLinearMap.comp_apply,WeightedC0.coordCLM_apply,U,hn,ite_true,ite_false,
      ContinuousLinearMap.sum_apply,ContinuousLinearMap.zero_apply] using he

end

variable [Fintype B]

def oneEdge (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] :
    Operator p (Option B) (Option B) :=
  (Tate.extend (Line.diagonal B (padicValSubring p))).comp
    (relabel p (Option B) (fun _ : Option B => ()))

lemma include_sum {I Z : Type} (s : Finset I) (f : I → Tate.Lattice p Z) :
    Tate.includeFinite (∑ i ∈ s, f i) = ∑ i ∈ s, Tate.includeFinite (f i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty,Tate.include_zero]
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,Tate.include_add,ih]

lemma oneEdge_basis (j : Option B) (u : Line.Mon B) :
    oneEdge p B (basis p j u) = ∑ k, basis p k (u+Line.inc k) := by
  rw [oneEdge,ContinuousLinearMap.comp_apply,relabel_basis]
  change Tate.extend (Line.diagonal B (padicValSubring p)) (Tate.basis p ((),u)) = _
  rw [Tate.extend_basis]
  change Tate.includeFinite (Line.diagonal B (padicValSubring p) (unitVec _ ((),u))) = _
  rw [Line.diagonal_unit,include_sum]
  exact sum_congr rfl fun k _ => Tate.include_single _

lemma oneEdge_apply (x : Coeffs p (Option B) (Option B)) (e : Option B) (n : Line.Mon B) :
    oneEdge p B x (e,n) = if Line.inc e ≤ n then ∑ j, x (j,n-Line.inc e) else 0 :=
  edge_coeff id (fun _ j => j) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)
    id _ oneEdge_basis x e n

lemma single_chain (c : Option B) {T : Operator p (Option B) (Option B)}
    {S : Operator p Unit (Option B)}
    (h : ∀ x, Tate.extend (Line.diagonal B (padicValSubring p)) (S x) =
      T (Tate.extend (Line.diagonal B (padicValSubring p)) x))
    (x : Coeffs p (Option B) (Option B)) :
    oneEdge p B (odd c S x) = T (oneEdge p B x) := by
  simp only [oneEdge,odd,ContinuousLinearMap.comp_apply,relabel_cancel,h]

variable [LinearOrder A] [Fintype A]

def fullEdge (p : ℕ) [Fact p.Prime] (v : A → Option B → K) (i : A) :
    Operator p (A → Option B) K := Tate.extend (edge (padicValSubring p) v i)

omit [Fintype A] in
lemma fullEdge_basis (v : A → Option B → K) (i : A) (w : A → Option B) (u : K →₀ ℕ) :
    fullEdge p v i (basis p w u) =
      ∑ j, basis p (Function.update w i j) (u+Line.inc (v i j)) := by
  change Tate.extend (edge (padicValSubring p) v i) (Tate.basis p (w,u)) = _
  rw [Tate.extend_basis]
  change Tate.includeFinite (edge (padicValSubring p) v i (unitVec _ (w,u))) = _
  rw [edge_unit,include_sum]
  exact sum_congr rfl fun j _ => Tate.include_single _

set_option maxHeartbeats 650000 in
lemma fullEdge_apply (v : A → Option B → K) (i : A) (x : Coeffs p (A → Option B) K)
    (f : A → Option B) (n : K →₀ ℕ) :
    fullEdge p v i x (f,n) = if Line.inc (v i (f i)) ≤ n then
      ∑ j, x (Function.update f i j,n-Line.inc (v i (f i))) else 0 :=
  edge_coeff (p := p) (J := Option B) (K := K) (E := A → Option B)
    (fun w => w i) (fun w => Function.update w i)
    (fun _ _ => Function.update_self _ _ _) (fun w => by simp)
    (fun w j k => by simp) (v i) (fullEdge p v i) (fullEdge_basis v i) x f n

abbrev Family (p : ℕ) [Fact p.Prime] (A B : Type) :=
  A → Coeffs p (Option B) (Option B)

def combine (σ : Equiv.Perm A) (x : Family p A B) :=
  rowProduct (B := fun _ => Option B) σ x

variable (σ : Equiv.Perm A)

lemma combine_at (x : Family p A B) (i : A) (f : A → Option B)
    (n : (A × Option B) →₀ ℕ) :
    combine σ x (f,n) = x i (f (σ i),rowExp σ n i) *
      ∏ l ∈ univ.erase i, x l (f (σ l),rowExp σ n l) :=
  (mul_prod_erase univ (fun l => x l (f (σ l),rowExp σ n l)) (mem_univ i)).symm

lemma combine_sum (x : Family p A B) (z : Option B → Family p A B) (i : A)
    (hi : x i = ∑ j, z j i) (ho : ∀ j l, l ≠ i → z j l = x l) :
    combine σ x = ∑ j, combine σ (z j) := by
  apply WeightedC0.ext
  rintro ⟨f,n⟩
  rw [combine_at σ x i,hi,WeightedC0.sum_apply,WeightedC0.sum_apply,sum_mul]
  apply sum_congr rfl
  intro j _
  rw [combine_at σ (z j) i]
  congr 1
  apply prod_congr rfl
  intro l hl
  rw [ho j l (mem_erase.mp hl).1]

lemma combine_edge (x y : Family p A B) (i : A)
    (hi : y i = oneEdge p B (x i)) (ho : ∀ l, l ≠ i → y l = x l) :
    fullEdge p Prod.mk (σ i) (combine σ x) = combine σ y := by
  apply WeightedC0.ext
  rintro ⟨f,n⟩
  rw [fullEdge_apply,combine_at σ y i,hi,oneEdge_apply]
  simp only [Multi.exp_le]
  split
  · rw [sum_mul]
    apply sum_congr rfl
    intro j _
    rw [combine_at σ x i,Function.update_self,Multi.exp_sub]
    congr 1
    apply prod_congr rfl
    intro l hl
    have h := (mem_erase.mp hl).1
    have hn : σ l ≠ σ i := fun he => h (σ.injective he)
    rw [Function.update_of_ne hn,Multi.exp_sub_other σ _ _ _ h,ho l h]
  · rw [zero_mul]

lemma diagonal_edge (i : A) (x : Coeffs p (A → Option B) (A × Option B)) :
    Silent.Tate.diagonal (fullEdge p Prod.mk i x) = fullEdge p (fun _ : A => id) i (Silent.Tate.diagonal x) := by
  have h : Silent.Tate.diagonal.comp (fullEdge p (B := B) Prod.mk i) =
      (fullEdge p (fun _ : A => id) i).comp Silent.Tate.diagonal := by
    apply ext_basis
    intro e m
    simp only [ContinuousLinearMap.comp_apply,Silent.Tate.diagonal,fullEdge_basis,map_sum,
      rename_basis,Line.inc,Finsupp.mapDomain_add,Finsupp.mapDomain_single,id_eq]
  exact DFunLike.congr_fun h x

section
variable (τ : Equiv.Perm (Option B)) {q : ℂ_[p]} {a : Option B → ℂ_[p]}
  (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1)

abbrev EndRows (p : ℕ) [Fact p.Prime] (A B : Type) :=
  A → Operator p (Option B) (Option B)

def independent (T : EndRows p A B) :=
  apart σ τ hq ha T

lemma independent_basis (T : EndRows p A B) (ht : ∀ i, Semilinear (T i) τ q a)
    (e : A → Option B) (m : (A × Option B) →₀ ℕ) :
    independent σ τ hq ha T (basis p e m) =
      combine σ (fun i => T i (basis p (e i) (rowExp (Equiv.refl A) m i))) :=
  Multi.product_basis (B := fun _ => Option B) σ τ T ht hq ha e m

lemma diagonal_branch (T : EndRows p A B) (x : Coeffs p (A → Option B) (A × Option B)) :
    Silent.Tate.diagonal (independent σ τ hq ha T x) = common σ τ hq ha T (Silent.Tate.diagonal x) := by
  exact apart_diagonal σ τ hq ha T x

theorem independent_chain (S T : EndRows p A B) (i : A)
    (hs : ∀ l, Semilinear (S l) τ q a) (ht : ∀ l, Semilinear (T l) τ q a)
    (hi : ∀ y, oneEdge p B (S i y) = T i (oneEdge p B y))
    (ho : ∀ l, l ≠ i → T l = S l) :
    (fullEdge p Prod.mk (σ i)).comp (independent σ τ hq ha S) =
      (independent σ τ hq ha T).comp (fullEdge p Prod.mk i) := by
  apply ext_basis
  intro e m
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    independent_basis σ τ hq ha S hs,fullEdge_basis,map_sum]
  simp only [independent_basis σ τ hq ha T ht]
  let x : Family p A B := fun l => S l (basis p (e l) (rowExp (Equiv.refl A) m l))
  let y := Function.update x i (oneEdge p B (x i))
  rw [combine_edge σ x y i (by simp [y]) (fun l hl => by simp [y,hl])]
  apply combine_sum σ _ _ i
  · simp only [y,Function.update_self,x,hi,oneEdge_basis,map_sum]
    apply sum_congr rfl
    intro j _
    rw [show rowExp (Equiv.refl A) (m + Line.inc (i,j)) i =
        rowExp (Equiv.refl A) m i + Line.inc j from Multi.exp_add (Equiv.refl A) m i j]
  · intro j l hl
    simp only [y,x,Function.update_of_ne hl,ho l hl]
    rw [show rowExp (Equiv.refl A) (m + Line.inc (i,j)) l =
        rowExp (Equiv.refl A) m l from Multi.exp_add_other (Equiv.refl A) m i j hl]

theorem common_chain (S T : EndRows p A B) (i : A)
    (hs : ∀ l, Semilinear (S l) τ q a) (ht : ∀ l, Semilinear (T l) τ q a)
    (hi : ∀ y, oneEdge p B (S i y) = T i (oneEdge p B y))
    (ho : ∀ l, l ≠ i → T l = S l) :
    (fullEdge p (fun _ : A => id) (σ i)).comp (common σ τ hq ha S) =
      (common σ τ hq ha T).comp (fullEdge p (fun _ : A => id) i) := by
  apply ContinuousLinearMap.ext
  intro x
  let y := rename (Prod.mk i) x
  have hy : Silent.Tate.diagonal y = x := diagonal_section i x
  have h := DFunLike.congr_fun (independent_chain σ τ hq ha S T i hs ht hi ho) y
  replace h := congrArg (fun z => Silent.Tate.diagonal z) h
  simp only [ContinuousLinearMap.comp_apply,diagonal_edge,diagonal_branch,hy] at h
  exact h

end
end Fruit.Rank.Tensor
end
end

/- SilentRelation -/
section
noncomputable section
namespace Fruit.Silent.Tate

open Dwork Finset Filter TgfqtShortProof.Toric
open Fruit.Rank.Tensor (oneEdge fullEdge combine combine_at combine_edge diagonal_edge
  relabel relabel_cancel fullEdge_basis)
open scoped Classical BigOperators Topology

variable {p : ℕ} [Fact p.Prime] {A E F J B : Type}

theorem closed_of_basis (L : RowMap p E F J)
    {S : Submodule ℂ_[p] (Coeffs p F J)} (hs : IsClosed (S : Set (Coeffs p F J)))
    (h : ∀ e m, L (basis p e m) ∈ S) (x : Coeffs p E J) : L x ∈ S := by
  have ht := (hasSum_points x).map L L.continuous
  apply hs.mem_of_tendsto ht
  exact Filter.Eventually.of_forall fun s => S.sum_mem fun i _ => by
    change L (x i • basis p i.1 i.2) ∈ S
    rw [map_smul]
    exact S.smul_mem _ (h _ _)

theorem semimap_closed {π : Equiv.Perm J} {q : ℂ_[p]} {a : J → ℂ_[p]}
    {L M : RowMap p E F J} (hl : Semimap L π q a) (hm : Semimap M π q a)
    {S : Submodule ℂ_[p] (Coeffs p F J)} (hs : IsClosed (S : Set (Coeffs p F J)))
    (h : ∀ e n, shift n (L (basis p e 0) - M (basis p e 0)) ∈ S) (x : Coeffs p E J) :
    L x - M x ∈ S := by
  refine closed_of_basis (L - M) hs (fun e m => ?_) x
  rw [ContinuousLinearMap.sub_apply]
  suffices ∀ n, shift n (L (basis p e m) - M (basis p e m)) ∈ S by
    simpa only [shift_zero] using this 0
  induction m using steps with
  | hz => exact h e
  | hs m j ih =>
    intro n
    rw [← shift_basis]
    change shift n (L (mulVar j (basis p e m)) - M (mulVar j (basis p e m))) ∈ S
    rw [hl j,hm j,add_sub_add_comm,← smul_sub,← smul_sub,← map_sub,map_add,map_smul,
      map_smul,mulVar,← shift_add]
    exact S.add_mem (S.smul_mem _ (ih _)) (S.smul_mem _ (ih _))

variable [Fintype B] [Fintype A] [LinearOrder A]

abbrev columnBoundary (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] :
    RowMap p Unit (Option B) (Option B) :=
  Rank.Tate.extend (Rank.Line.diagonal B (padicValSubring p))

abbrev rowBoundary (p : ℕ) [Fact p.Prime] (i : A) :
    Operator p (A → Option B) (Option B) :=
  fullEdge p (fun _ : A => id) i

variable {S : Submodule ℂ_[p] (Coeffs p (A → Option B) (Option B))}

omit [Fintype A] in
theorem rowBoundary_shift (i : A) (n : Option B →₀ ℕ)
    (x : Coeffs p (A → Option B) (Option B)) :
    shift n (rowBoundary p i x) = rowBoundary p i (shift n x) := by
  have h : (shift n).comp (rowBoundary p i : Operator p (A → Option B) (Option B)) =
      (rowBoundary p i).comp (shift n) := by
    apply ext_basis
    intro e m
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,shift_basis,
      rowBoundary,fullEdge_basis,fullEdge_basis,map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [shift_basis,add_right_comm]
  exact DFunLike.congr_fun h x

abbrev Family (p : ℕ) [Fact p.Prime] (A B : Type) :=
  A → Coeffs p (Option B) (Option B)

theorem change_one (x y : Family p A B) (i : A)
    (hi : ∃ z, x i - y i = columnBoundary p B z)
    (ho : ∀ k, k ≠ i → x k = y k) :
    ∃ z, diagonal (combine 1 x) - diagonal (combine 1 y) = rowBoundary p i z := by
  obtain ⟨u,hu⟩ := hi
  let z := Function.update x i (relabel p (Option B) (fun _ : Unit => (none : Option B)) u)
  let t := Function.update x i (x i - y i)
  have he : t i = oneEdge p B (z i) := by
    simp only [t,z,Function.update_self,oneEdge,ContinuousLinearMap.comp_apply,relabel_cancel]
    exact hu
  have hdiff : combine 1 x - combine 1 y = combine 1 t := by
    apply WeightedC0.ext
    rintro ⟨f,m⟩
    rw [WeightedC0.sub_apply,combine_at 1 x i,combine_at 1 y i,combine_at 1 t i]
    have ht (k) (hk : k ≠ i) : t k = x k := Function.update_of_ne hk _ _
    have hp : (∏ l ∈ univ.erase i, y l (f l,rowExp 1 m l)) =
        ∏ l ∈ univ.erase i, x l (f l,rowExp 1 m l) :=
      prod_congr rfl fun l hl => by rw [ho l (mem_erase.mp hl).1]
    have hp' : (∏ l ∈ univ.erase i, t l (f l,rowExp 1 m l)) =
        ∏ l ∈ univ.erase i, x l (f l,rowExp 1 m l) :=
      prod_congr rfl fun l hl => by rw [ht l (mem_erase.mp hl).1]
    simp only [Equiv.Perm.one_apply,hp,hp',show t i = x i - y i from Function.update_self _ _ _,
      WeightedC0.sub_apply,sub_mul]
  refine ⟨diagonal (combine 1 z),?_⟩
  have hc := combine_edge 1 z t i he (by
    intro k hk
    simp only [z,t,Function.update_of_ne hk])
  rw [← map_sub,hdiff,← hc,diagonal_edge]
  rfl

theorem change_all (x y : Family p A B)
    (h : ∀ i, ∃ z, x i - y i = columnBoundary p B z)
    (hi : ∀ i : A, ∀ z, rowBoundary p i z ∈ S) (n : Option B →₀ ℕ) :
    shift n (diagonal (combine 1 x) - diagonal (combine 1 y)) ∈ S := by
  let z (s : Finset A) (i : A) := if i ∈ s then y i else x i
  have hstep (s : Finset A) :
      shift n (diagonal (combine 1 x) - diagonal (combine 1 (z s))) ∈ S := by
    induction s using Finset.induction_on with
    | empty => simp [z]
    | @insert i s hs ih =>
      have he : ∃ u, z s i - z (insert i s) i = columnBoundary p B u := by
        simpa [z,hs] using h i
      obtain ⟨w,hw⟩ := change_one (z s) (z (insert i s)) i he (by
        intro k hk
        simp [z,hk])
      rw [← sub_add_sub_cancel _ (diagonal (combine 1 (z s))) _,map_add,hw,rowBoundary_shift]
      exact S.add_mem ih (hi _ _)
  have hu : z univ = y := by funext i; simp [z]
  simpa only [hu] using hstep univ

variable [Fintype E] {π : Equiv.Perm (Option B)} {q : ℂ_[p]} {a : Option B → ℂ_[p]}

theorem cross_closed (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1)
    {L M : RowMap p E (Option B) (Option B)}
    (h : ∀ x, ∃ z, L x - M x = columnBoundary p B z)
    (hs : IsClosed (S : Set (Coeffs p (A → Option B) (Option B))))
    (hi : ∀ i : A, ∀ z, rowBoundary p i z ∈ S)
    (x : Coeffs p (A → E) (Option B)) :
    cross A π hq ha L x - cross A π hq ha M x ∈ S := by
  refine semimap_closed (cross_var _ _ _ _ _) (cross_var _ _ _ _ _) hs ?_ x
  intro e n
  rw [cross_constant,cross_constant]
  exact change_all (fun i => L (basis p (e i) 0)) (fun i => M (basis p (e i) 0))
    (fun _ => h _) hi n

open Fruit.Fiber

omit [Fintype A] in
theorem rowBoundary_eq (i : A) :
    (rowBoundary p i : Operator p (A → Option B) (Option B)) = Shell.insertOp p i := by
  apply ext_basis
  intro e m
  rw [rowBoundary,fullEdge_basis,Shell.insert_basis]
  refine sum_congr rfl fun j _ => ?_
  unfold Rank.Line.inc
  congr!

omit [LinearOrder A] in
theorem cross_rel (A : Type) [Fintype A] (π : Equiv.Perm (Option B))
    (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1)
    {L M : RowMap p E (Option B) (Option B)}
    (h : ∀ x, ∃ z, L x - M x = columnBoundary p B z)
    (x : Coeffs p (A → E) (Option B)) :
    cross A π hq ha L x - cross A π hq ha M x ∈ Shell.rel p A (Option B) := by
  let orderA := LinearOrder.lift' (Fintype.equivFin A) (Fintype.equivFin A).injective
  refine cross_closed (π := π) hq ha h
    (Shell.polynomialRel p A (Option B)).isClosed_topologicalClosure ?_ x
  intro i z
  rw [rowBoundary_eq]
  exact Shell.insert_mem _ _

omit [LinearOrder A] in
theorem cross_project (A : Type) [Fintype A] (π : Equiv.Perm (Option B))
    (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1)
    {L M : RowMap p E (Option B) (Option B)}
    (h : ∀ x, ∃ z, L x - M x = columnBoundary p B z) (c : Option B) :
    (Shell.P p A c).comp (cross A π hq ha L) =
      (Shell.P p A c).comp (cross A π hq ha M) := by
  apply ContinuousLinearMap.ext
  intro x
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,← sub_eq_zero,
    ← map_sub,Shell.P_zero]
  exact Shell.W_rel c (cross_rel A π hq ha h x)

omit [LinearOrder A] in
theorem cross_range (A : Type) [Fintype A] (π : Equiv.Perm (Option B))
    (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1)
    {L M : RowMap p E (Option B) (Option B)}
    (h : ∀ x, L x - M x ∈ (columnBoundary p B).range)
    (x : Coeffs p (A → E) (Option B)) :
    cross A π hq ha L x - cross A π hq ha M x ∈ Shell.rel p A (Option B) := by
  apply cross_rel A π hq ha _ x
  intro y
  obtain ⟨z,hz⟩ := h y
  exact ⟨z,hz.symm⟩

section Square

variable {q : ℂ_[p]} {a : Option B → ℂ_[p]} {π : Equiv.Perm (Option B)}
variable {U : Operator p (Option B) (Option B)} {D : Operator p Unit (Option B)}

theorem row_maps_rel (σ : Equiv.Perm A) (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1)
    (hu : Semilinear U π q a) (hd : Semilinear D π q a)
    (hc : ∀ x, columnBoundary p B (D x) = U (columnBoundary p B x)) :
    ∀ x ∈ Shell.rel p A (Option B),
      common σ π hq ha (fun _ => U) x ∈ Shell.rel p A (Option B) := by
  apply Shell.maps_rel
  intro i x
  let T : A → Operator p (Option B) (Option B) :=
    Function.update (fun _ => U) i (Rank.Tensor.odd none D)
  have ht (l : A) : Semilinear (T l) π q a := by
    by_cases h : l = i
    · subst l
      simp only [T,Function.update_self]
      exact Rank.Tensor.odd_semilinear _ hd
    simp only [T,Function.update_of_ne h]
    exact hu
  have he := Rank.Tensor.common_chain σ π hq ha T (fun _ => U) i ht (fun _ => hu)
    (by simp only [T,Function.update_self]; exact Rank.Tensor.single_chain none hc)
    (by intro l hl; simp only [T,Function.update_of_ne hl])
  have h := DFunLike.congr_fun he x
  change rowBoundary p (σ i) (common σ π hq ha T x) =
    common σ π hq ha (fun _ => U) (rowBoundary p i x) at h
  rw [rowBoundary_eq,rowBoundary_eq] at h
  rw [← h]
  exact Shell.insert_mem _ _

variable [Fintype F]

/- Linear column maps before and after an affine branch agree modulo the relation.
   Their induced maps commute after the target saturation. -/
set_option maxHeartbeats 1100000 in
theorem projected_square (c d : Option B) (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1)
    (hne : q ≠ 0) (hu : Semilinear U π q a) (hd : Semilinear D π q a)
    (hc : ∀ x, columnBoundary p B (D x) = U (columnBoundary p B x))
    {L : RowMap p E (Option B) (Option B)} {M : RowMap p F (Option B) (Option B)}
    {T : RowMap p E F (Option B)} (hl : Semimap L 1 1 0) (hm : Semimap M 1 1 0)
    (ht : Semimap T π q a) (h : ∀ x, ∃ z, U (L x) - M (T x) = columnBoundary p B z) :
    ((Shell.P p A d).comp (common 1 π hq ha (fun _ : A => U))).comp
        (projectedCross A 1 (q := 1) (a := 0) (by simp) (by simp) c L) =
      (projectedCross A 1 (q := 1) (a := 0) (by simp) (by simp) d M).comp
        (cross A π hq ha T) := by
  have hq1 : ‖(1 : ℂ_[p])‖ ≤ 1 := by simp
  have ha0 : ∀ j : Option B, ‖(0 : Option B → ℂ_[p]) j‖ ≤ 1 := by simp
  have hz := row_maps_rel (1 : Equiv.Perm A) hq ha hu hd hc
  rw [projectedCross_descend c d (common_var 1 π hq ha _) hne hz,
    ← cross_common A π hq ha U]
  have h1 : (cross A π hq ha U).comp (cross A 1 hq1 ha0 L) =
      cross A π hq ha (U.comp L) := by
    have he : offset 1 1 0 a = a := by ext; simp [offset]
    simpa only [he,mul_one] using cross_comp A hq ha (show Semimap U π q a from hu) hq1 ha0 hl
  have h2 : (cross A 1 hq1 ha0 M).comp (cross A π hq ha T) =
      cross A π hq ha (M.comp T) := by
    have he : offset π q a 0 = a := by ext; simp [offset]
    simpa only [he,one_mul] using cross_comp A hq1 ha0 hm hq ha ht
  rw [h1]
  change _ = (Shell.P p A d).comp ((cross A 1 hq1 ha0 M).comp (cross A π hq ha T))
  rw [h2]
  exact cross_project A π hq ha (L := U.comp L) (M := M.comp T) h d

end Square

end Fruit.Silent.Tate
end
end

/- Stretch -/
section
open Finset Dwork Equiv TgfqtShortProof.Toric
open scoped Classical
noncomputable section
namespace Fruit.Edge

open Rank.Tate Silent.Tate

variable {R E F J : Type} [CommRing R] (b : J → R)

abbrev Pairs (E J : Type) := E × (J →₀ ℕ)
abbrev Pol (R E J : Type) [Zero R] := Pairs E J →₀ R

def shifted (E : Type) (j : J) : Module.End R (Pol R E J) :=
  translate R j + b j • 1

lemma shifted_unit (j : J) (u : Pol R E J) :
    shifted b E j u = translate R j u + b j • u := rfl

lemma shifted_comm (E : Type) (i j : J) : Commute (shifted b E i) (shifted b E j) := by
  apply linear_test
  rintro ⟨e,v⟩
  simp only [Module.End.mul_apply,shifted_unit,map_add,map_smul,translate_unit,smul_add]
  rw [add_right_comm v (Rank.Line.inc i) (Rank.Line.inc j),smul_comm (b i) (b j)]
  abel

open scoped IsMulCommutative in
def evaluation (E : Type) :
    {f : MvPolynomial J R →ₐ[R] Module.End R (Pol R E J) //
      ∀ j, f (MvPolynomial.X j) = shifted b E j} := by
  let S := Algebra.adjoin R (Set.range (shifted b E))
  letI : IsMulCommutative S := Algebra.isMulCommutative_adjoin R (by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _
    exact shifted_comm b E i j)
  let g : J → S := fun j => ⟨shifted b E j, Algebra.subset_adjoin ⟨j,rfl⟩⟩
  exact ⟨S.val.comp (MvPolynomial.aeval g),
    fun j => congrArg S.val (MvPolynomial.aeval_X (R := R) g j)⟩

def feed (E : Type) (v : J →₀ ℕ) := (evaluation b E).val (MvPolynomial.monomial v 1)

lemma feed_zero (E : Type) : feed b E 0 = 1 := by
  rw [feed,MvPolynomial.monomial_zero',map_one,map_one]

lemma feed_step (E : Type) (v : J →₀ ℕ) (j : J) :
    feed b E (v + Finsupp.single j 1) = shifted b E j * feed b E v := by
  rw [feed,feed,← (evaluation b E).property,← map_mul,MvPolynomial.X,
    MvPolynomial.monomial_mul_monomial,one_mul,add_comm]

def build (v : E → Pol R F J) : Pol R E J →ₗ[R] Pol R F J :=
  Finsupp.linearCombination R (fun i => feed b F i.2 (v i.1))

lemma build_unit (v : E → Pol R F J) (e : E) (m : J →₀ ℕ) :
    build b v (unitVec R (e,m)) = feed b F m (v e) := lc_unit _ _

lemma build_base (v : E → Pol R F J) (e : E) :
    build b v (unitVec R (e,0)) = v e := by
  rw [build_unit,feed_zero]
  rfl

lemma build_var (v : E → Pol R F J) (j : J) :
    (build b v).comp (translate R j) =
      (translate R j).comp (build b v) + b j • build b v := by
  apply linear_test
  rintro ⟨e,m⟩
  rw [LinearMap.comp_apply,translate_unit,build_unit,Rank.Line.inc,feed_step,
    LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply,build_unit]
  rfl

lemma slide (w : F → ℕ) {n : ℕ} (j : J) {v : Pol R F J}
    (h : v ∈ slice R (wordWeight w) n) :
    shifted b F j v ∈ slice R (wordWeight w) (n+1) := by
  rw [shifted_unit]
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (slice_mono (Nat.le_succ _) h))
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨f,u⟩,hh,rfl⟩ := hx
    rw [translate_unit]
    apply unit_mem
    rw [wordWeight,map_add,Rank.Line.degree_inc,← Nat.add_assoc]
    exact Nat.succ_le_succ hh
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

theorem build_low {v : E → Pol R F J} {w : E → ℕ} {w' : F → ℕ}
    (hv : ∀ e, v e ∈ slice R (wordWeight w') (w e)) :
    Filtered (wordWeight w) (wordWeight w') (build b v) := by
  apply filtered_of_units
  rintro ⟨e,m⟩
  rw [build_unit]
  change feed b F m (v e) ∈ slice R (wordWeight w') (w e + m.degree)
  induction m using steps with
  | hz => simpa [feed_zero] using hv e
  | hs m j ih =>
    rw [feed_step,Module.End.mul_apply,map_add,Finsupp.degree_single,← Nat.add_assoc]
    exact slide b w' j ih

variable {p : ℕ} [Fact p.Prime]

lemma extend_smul {I K : Type} (A : Lattice p I →ₗ[padicValSubring p] Lattice p K)
    (a : padicValSubring p) : Rank.Tate.extend (a • A) = (a:ℂ_[p]) • Rank.Tate.extend A := by
  apply eq_points
  intro x
  change Rank.Tate.extend (a • A) (Rank.Tate.basis p x) = (a:ℂ_[p]) • Rank.Tate.extend A (Rank.Tate.basis p x)
  rw [extend_basis,LinearMap.smul_apply,include_smul,extend_basis]

theorem semimap (u : J → padicValSubring p) (v : E → Pol (padicValSubring p) F J) :
    Semimap (Rank.Tate.extend (build u v)) 1 1 (fun i => (u i:ℂ_[p])) := by
  intro j x
  have he := congrArg (fun A => Rank.Tate.extend A) (build_var u v j)
  rw [extend_comp,Rank.Lift.translation,extend_add,extend_comp,Rank.Lift.translation,
    extend_smul] at he
  rw [one_smul]
  exact DFunLike.congr_fun he x

theorem propagate {K L Y : Type}
    (C : Rank.Lift.Parametric p E K J Y) (D : Rank.Lift.Parametric p F L J Y)
    (U : Ball p Y →L[ℂ_[p]] Ball p Y) (a : J → ℂ_[p])
    (T : RowMap p E F J) (ht : Semimap T 1 1 a)
    (hs : ∀ j x, Rank.Lift.Live C x → U (C.col j x) = D.col j (U x) + a j • U x)
    (h0 : ∀ e, Rank.Tate.extend D.aug (T (Silent.Tate.basis p e 0)) = U (Rank.Tate.extend C.aug (Silent.Tate.basis p e 0))) :
    ∀ x, Rank.Tate.extend D.aug (T x) = U (Rank.Tate.extend C.aug x) := by
  have he : (Rank.Tate.extend D.aug).comp T = U.comp (Rank.Tate.extend C.aug) := by
    apply ext_basis
    intro e m
    change Rank.Tate.extend D.aug (T (Silent.Tate.basis p e m)) = U (Rank.Tate.extend C.aug (Silent.Tate.basis p e m))
    induction m using steps with
    | hz => exact h0 e
    | hs m j ih =>
      rw [← shift_basis]
      change Rank.Tate.extend D.aug (T (mulVar j (Silent.Tate.basis p e m))) =
        U (Rank.Tate.extend C.aug (mulVar j (Silent.Tate.basis p e m)))
      rw [ht j,one_smul,map_add,map_smul,D.aug_var,ih,C.aug_var,hs j _ (Rank.Lift.live_image C _)]
      rfl
  exact fun x => DFunLike.congr_fun he x

theorem lift_edge {K L Y : Type}
    (C : Rank.Lift.Parametric p E K J Y) (D : Rank.Lift.Parametric p F L J Y)
    (U : Lattice p Y →ₗ[padicValSubring p] Lattice p Y)
    (u : J → padicValSubring p)
    (hU : ∀ n x, x ∈ validSlice (padicValSubring p) C.target C.valid n →
      U x ∈ validSlice (padicValSubring p) D.target D.valid n)
    (hs : ∀ j x, Rank.Lift.Live C x →
      Rank.Tate.extend U (C.col j x) = D.col j (Rank.Tate.extend U x) + (u j:ℂ_[p]) • Rank.Tate.extend U x) :
    ∃ L : Lattice p (Pairs E J) →ₗ[padicValSubring p] Lattice p (Pairs F J),
      Filtered C.source D.source L ∧ Semimap (Rank.Tate.extend L) 1 1 (fun j => (u j:ℂ_[p])) ∧
      ∀ x, Rank.Tate.extend D.aug (Rank.Tate.extend L x) = Rank.Tate.extend U (Rank.Tate.extend C.aug x) := by
  let v := fun e : E => D.split.back (U (C.aug (unitVec (padicValSubring p) (e,0))))
  have he (e : E) : U (C.aug (unitVec (padicValSubring p) (e,0))) ∈
      validSlice (padicValSubring p) D.target D.valid (C.offset e) := by
    apply hU
    apply C.aug_mem
    exact unit_mem (by rw [C.degrees,wordWeight,map_zero,add_zero])
  refine ⟨build u v,?_,semimap u v,propagate C D (Rank.Tate.extend U) _ _ (semimap u v) hs ?_⟩
  · rw [C.degrees,D.degrees]
    apply build_low
    intro e
    rw [← D.degrees]
    have hx := he e
    rw [← D.onto] at hx
    obtain ⟨x,hx,hu⟩ := hx
    apply D.split.back_low (C.offset e)
    rw [← hu]
    exact D.filtered_aug _ hx
  intro e
  change Rank.Tate.extend D.aug (Rank.Tate.extend (build u v) (Rank.Tate.basis p (e,0))) =
    Rank.Tate.extend U (Rank.Tate.extend C.aug (Rank.Tate.basis p (e,0)))
  rw [extend_basis,Rank.Tate.extend_apply,extend_basis,Rank.Tate.extend_apply]
  change includeFinite (D.aug (build u v (unitVec _ (e,0)))) =
      includeFinite (U (C.aug (unitVec _ (e,0))))
  rw [build_base]
  have hx := he e
  rw [← D.onto] at hx
  obtain ⟨x,_,hu⟩ := hx
  apply congrArg includeFinite
  change D.aug (D.split.back (U (C.aug (unitVec _ (e,0))))) = _
  rw [← hu]
  exact LinearMap.congr_fun D.split.fixed x

end Fruit.Edge
end

open Finset Dwork Equiv TgfqtShortProof.Toric
open scoped Classical
noncomputable section
namespace Fruit.Stage
open Rank.Line Rank.Tate Rank.Lift Silent.Tate

variable {p t s n : ℕ} [Fact p.Prime] {B : Type} [Fintype B] [DecidableEq B]
variable (hb : 1 ≤ Fintype.card B) (S : Stage p B)

abbrev Jet (B : Type) [Fintype B] (t : ℕ) := Edge.Pairs (Seat B t) (Option B)
abbrev Lanes (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] (t s : ℕ) :=
  RowMap p (Seat B t) (Seat B s) (Option B)

def read (hb : 1 ≤ Fintype.card B) (S : Stage p B) (t : ℕ) (ht : t ≤ Fintype.card B+1) :=
  Rank.Tate.extend (panel hb S t ht).aug

lemma read_live (ht : t ≤ Fintype.card B+1) (x : Free p B t) :
    Cut.Live (usable t) (read hb S t ht x) :=
  (panel_live (S:=S) hb ht _).mp (live_image (panel hb S t ht) x)

lemma read_fixed (ht : t ≤ Fintype.card B+1) (x : Float.quotient p B)
    (hx : Cut.Live (usable t) x) :
    read hb S t ht (Rank.Tate.extend (panel hb S t ht).split.back x) = x :=
  live_fixed _ _ ((panel_live (S:=S) hb ht _).mpr hx)

lemma read_rel (ht : t ≤ Fintype.card B+1) {x y : Free p B t}
    (h : read hb S t ht x = read hb S t ht y) :
    ∃ z, x-y = Rank.Tate.extend (panel hb S t ht).bd z := by
  have he : x-y ∈ LinearMap.ker (read hb S t ht).toLinearMap := by
    change read hb S t ht (x-y) = 0
    rw [map_sub,h,sub_self]
  unfold read at he
  rw [(panel hb S t ht).completed_exact] at he
  obtain ⟨z,hz⟩ := he
  exact ⟨z,hz.symm⟩

lemma read_inj (ht : t+1 ≤ Fintype.card B+1) : Function.Injective (read hb S (t+1) ht) := by
  intro x y h
  obtain ⟨z,hz⟩ := read_rel hb S ht h
  have he : z = 0 := by
    apply WeightedC0.ext
    intro i
    exact Empty.elim i.1
  rw [he,map_zero] at hz
  exact sub_eq_zero.mp hz

def signedStep (p : ℕ) [Fact p.Prime] (j : Option (Option B)) (k : Option B) : padicValSubring p :=
  - ((if some k = j then 1 else 0 : ℕ):padicValSubring p)

lemma signedStep_val (p : ℕ) [Fact p.Prime] (j : Option (Option B)) (k : Option B) :
    (signedStep p j k:ℂ_[p]) = Raw.shiftBy p j k := by
  rw [signedStep,Raw.shiftBy,Subring.coe_neg,Subring.coe_natCast]
  by_cases he : some k = j <;> simp [he]

lemma shiftBy_le (p : ℕ) [Fact p.Prime] (j : Option (Option B)) (k : Option B) :
    ‖Raw.shiftBy p j k‖ ≤ 1 := by
  rw [Raw.shiftBy,norm_neg]
  exact IsUltrametricDist.norm_natCast_le_one _ _

structure Passage (hb : 1 ≤ Fintype.card B) (S : Stage p B) (t : ℕ)
    (ht : t+1 ≤ Fintype.card B+1) (j : Option (Option B)) where
  send : Lattice p (Jet B (t+1)) →ₗ[padicValSubring p] Lattice p (Jet B t)
  filt : Filtered (wordWeight (depth B (t+1))) (wordWeight (depth B t)) send
  semi : Semimap (Rank.Tate.extend send) 1 1 (Raw.shiftBy p j)
  works : ∀ x, read hb S t (by omega) (Rank.Tate.extend send x) = S.line j (read hb S (t+1) ht x)

theorem passage_exists (ht : t+1 ≤ Fintype.card B+1) (j : Option (Option B)) :
    Nonempty (Passage hb S t ht j) := by
  have hl : t ≤ Fintype.card B+1 := by omega
  let C := panel hb S (t+1) ht
  let D := panel hb S t hl
  let U := Fiber.Row.lineMult S.frame j
  have hf : ∀ n x, x ∈ validSlice (padicValSubring p) C.target C.valid n →
      U x ∈ validSlice (padicValSubring p) D.target D.valid n := by
    intro n x
    simp only [C,D,panel_target,panel_valid,valid_block]
    exact S.line_filtered t n j
  have hs : ∀ k x, Rank.Lift.Live C x → Rank.Tate.extend U (C.col k x) =
      D.col k (Rank.Tate.extend U x) + (signedStep p j k:ℂ_[p]) • Rank.Tate.extend U x := by
    intro k x hx
    simp only [C,D,panel_col,signedStep_val]
    exact S.line_var t j k x ((panel_live (S:=S) hb ht x).mp hx)
  obtain ⟨L,hL,hv,hw⟩ := Edge.lift_edge C D U (signedStep p j) hf hs
  simp only [C,D,panel_source] at hL
  simp only [signedStep_val] at hv
  exact ⟨L,hL,hv,hw⟩

def passage (ht : t+1 ≤ Fintype.card B+1) (j : Option (Option B)) :=
  Classical.choice (passage_exists hb S ht j)

def step (ht : t+1 ≤ Fintype.card B+1) (j : Option (Option B)) : Lanes p B (t+1) t :=
  Rank.Tate.extend (passage hb S ht j).send

theorem step_var (ht : t+1 ≤ Fintype.card B+1) (j : Option (Option B)) :
    Semimap (step hb S ht j) 1 1 (Raw.shiftBy p j) := (passage hb S ht j).semi

theorem step_norm (ht : t+1 ≤ Fintype.card B+1) (j : Option (Option B)) :
    ‖step hb S ht j‖ ≤ 1 := norm_extend _

theorem step_read (ht : t+1 ≤ Fintype.card B+1) (j : Option (Option B)) (x : Free p B (t+1)) :
    read hb S t (by omega) (step hb S ht j x) = S.line j (read hb S (t+1) ht x) :=
  (passage hb S ht j).works x

theorem step_comm (ht : t+2 ≤ Fintype.card B+1) (j k : Option (Option B))
    (x : Free p B (t+2)) :
    read hb S t (by omega) (step hb S (t:=t) (by omega) j (step hb S ht k x)) =
      read hb S t (by omega) (step hb S (t:=t) (by omega) k (step hb S ht j x)) := by
  rw [step_read,step_read,step_read,step_read,S.line_comm t j k _ (read_live hb S ht _)]

end Fruit.Stage
end

open Finset Dwork Equiv
open scoped Classical
noncomputable section
namespace Fruit

open Silent.Tate

structure Drift (p : ℕ) [Fact p.Prime] (J : Type) where
  perm : Perm J
  scale : ℂ_[p]
  digit : J → ℂ_[p]
  hp : ‖scale‖ ≤ 1
  hd : ∀ j, ‖digit j‖ ≤ 1

namespace Drift

variable {p n m : ℕ} [Fact p.Prime] {A E F G J : Type}

theorem ext {f g : Drift p J} (hπ : f.perm = g.perm) (hs : f.scale = g.scale)
    (ha : ∀ j, f.digit j = g.digit j) : f = g := by
  rcases f with ⟨π,s,a,_,_⟩
  rcases g with ⟨τ,t,b,_,_⟩
  change π = τ at hπ
  change s = t at hs
  have hb : a = b := funext ha
  cases hπ
  cases hs
  cases hb
  rfl

def comp (g f : Drift p J) : Drift p J :=
  ⟨g.perm * f.perm,g.scale*f.scale,offset f.perm f.scale f.digit g.digit,
    scalar_bound g.hp f.hp,offset_bound _ f.hp f.hd g.hd⟩

def cartier (p : ℕ) [Fact p.Prime] (π : Perm J) (Q : ℕ) (a : J → ℕ) : Drift p J :=
  ⟨π,Q,fun j => (a j:ℂ_[p]),IsUltrametricDist.norm_natCast_le_one _ _,
    fun _ => IsUltrametricDist.norm_natCast_le_one _ _⟩

def translate (p : ℕ) [Fact p.Prime] (j : Option J) : Drift p J :=
  ⟨1,1,Raw.shiftBy p j,norm_one.le,fun k => by
    rw [Raw.shiftBy,norm_neg]
    exact IsUltrametricDist.norm_natCast_le_one _ _⟩

def affine (f : Drift p J) (L : RowMap p E F J) := Semimap L f.perm f.scale f.digit

lemma affine.compose {g f : Drift p J} {L : RowMap p E F J} {M : RowMap p F G J}
    (hm : g.affine M) (hl : f.affine L) : (g.comp f).affine (M.comp L) :=
  Semimap.comp hm hl

variable [Fintype J] [Fintype E] [Fintype F] [Fintype G] (A : Type) [Fintype A]

def allRows (f : Drift p J) (L : RowMap p E F J) : RowMap p (A → E) (A → F) J :=
  cross A f.perm f.hp f.hd L

lemma allRows_bound (f : Drift p J) {L : RowMap p E F J} (h : ‖L‖ ≤ 1) :
    ‖allRows A f L‖ ≤ 1 := cross_norm A f.perm f.hp f.hd h

lemma allRows_var (f : Drift p J) (L : RowMap p E F J) :
    f.affine (allRows A f L) := cross_var A f.perm f.hp f.hd _

lemma allRows_comp {g f : Drift p J} {L : RowMap p E F J} {M : RowMap p F G J}
    (hm : g.affine M) (hl : f.affine L) :
    (allRows A g M).comp (allRows A f L) = allRows A (g.comp f) (M.comp L) :=
  cross_comp A g.hp g.hd hm f.hp f.hd hl

lemma allRows_reorder (σ : Perm A) {f : Drift p J} {L : RowMap p E F J} (hl : f.affine L) :
    (reorder σ).comp (allRows A f L) = (allRows A f L).comp (reorder σ) :=
  cross_reorder σ f.hp f.hd hl

lemma common_as (σ : Perm A) {f : Drift p J} {L : Operator p E J} (hl : f.affine L) :
    (reorder σ).comp (allRows A f L) = common σ f.perm f.hp f.hd (fun _ : A => L) := by
  rw [allRows,cross_common,reorder_common σ 1 f.hp f.hd (L:=fun _ => L) (fun _ => hl),mul_one]

variable {A}

theorem cartier_append (π τ : Perm J) (a : J → Fin (p^n)) (d : J → Fin (p^m)) :
    (cartier p τ (p^m) (Grid.digits d)).comp (cartier p π (p^n) (Grid.digits a)) =
      cartier p (τ*π) (p^(n+m)) (Grid.digits (Digits.append p π a d)) := by
  refine ext rfl ?_ ?_
  · change ((p^m:ℕ):ℂ_[p]) * ((p^n:ℕ):ℂ_[p]) = ((p^(n+m):ℕ):ℂ_[p])
    rw [pow_add,Nat.cast_mul,mul_comm]
  intro j
  change ((p^n:ℕ):ℂ_[p]) * ((d (π j)).val:ℂ_[p]) + ((a j).val:ℂ_[p]) =
    ((↑(a j) + p^n * ↑(d (π j)):ℕ) : ℂ_[p])
  rw [Nat.cast_add,Nat.cast_mul,add_comm]

theorem translation_comm (p : ℕ) [Fact p.Prime] (i j : Option J) :
    (translate p i).comp (translate p j) = (translate p j).comp (translate p i) := by
  refine ext rfl rfl fun k => ?_
  simp only [comp,translate,offset,Perm.one_apply,one_mul,add_comm]

lemma shift_zero (p : ℕ) [Fact p.Prime] (j : J) : Raw.shiftBy p none j = 0 := by
  simp [Raw.shiftBy]

theorem no_carry (p : ℕ) [Fact p.Prime] (π : Perm J) (i : J) (a : J → ℕ) :
    (cartier p π p (Raw.up a i)).comp (translate p (some i)) =
      (cartier p π p a).comp (translate p none) := by
  refine ext rfl rfl fun k => ?_
  simp only [comp,cartier,translate,offset,Perm.one_apply,one_mul,Raw.up,Raw.shiftBy,
    Option.some.injEq,reduceCtorEq,ite_false,Nat.cast_zero,neg_zero,Nat.cast_add]
  by_cases hk : k=i <;> simp [hk]

theorem carry_zero (p : ℕ) [Fact p.Prime] (π : Perm J) (a : J → ℕ) :
    (cartier p π p a).comp (translate p none) =
      (translate p none).comp (cartier p π p a) := by
  refine ext (mul_one _ |>.trans (one_mul _).symm) (mul_one _ |>.trans (one_mul _).symm)
    fun k => ?_
  simp only [comp,cartier,translate,offset,Perm.one_apply,one_mul,shift_zero,mul_zero,
    zero_add,add_zero]

theorem carry (p : ℕ) [Fact p.Prime] (π : Perm J) (i : J) (a : J → ℕ) (h : a i = p-1) :
    (cartier p π p (Raw.reset a i)).comp (translate p (some i)) =
      (translate p (some (π i))).comp (cartier p π p a) := by
  refine ext (mul_one _ |>.trans (one_mul _).symm) (mul_one _ |>.trans (one_mul _).symm)
    fun k => ?_
  have hp := (Fact.out : p.Prime).pos
  simp only [comp,cartier,translate,offset,Perm.one_apply,one_mul,Raw.reset,Raw.shiftBy,
    Option.some.injEq,π.injective.eq_iff]
  by_cases hk : k=i
  · subst k
    simp [h,Nat.cast_sub hp]
    ring
  simp [hk]

end Drift
end Fruit
end

open Finset Dwork Equiv TgfqtShortProof.Toric
open scoped Classical
noncomputable section
namespace Fruit.Digits

variable {J : Type} {p : ℕ} [Fact p.Prime] {I : Finset J}

def single (p : ℕ) (a : J → Fin p) (j : J) : Fin (p^1) := Fin.cast (pow_one p).symm (a j)

lemma single_eq (p : ℕ) (a : J → Fin p) : Grid.digits (single p a) = Grid.digits a := rfl

lemma single_layer (z : Darts p I) : Word.Layer (p^1) I (Grid.digits (single p z.val)) := by
  rw [single_eq,pow_one]
  exact z.property

def solo (p : ℕ) (I : Finset J) : Darts p I ≃ Darts (p^1) I where
  toFun a := ⟨single p a.val,by rw [single_eq,pow_one]; exact a.property⟩
  invFun z := ⟨fun j => Fin.cast (pow_one p) (z.val j), by
    intro j hj
    change Grid.digits z.val j = _
    exact (z.property j hj).trans (by rw [pow_one])⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma limits [Fintype J] (z : Darts p I) :
    (∀ j, Grid.digits z.val j < p) ∧ Raw.permits p I.card (Grid.digits z.val) :=
  ⟨fun j => (z.val j).isLt,Word.Layer.bound z.property⟩

abbrev larger {T : Type} [LinearOrder T] (i : T) (I : Finset T) := insert i I

lemma larger_card {T : Type} [LinearOrder T] {i : T} {I : Finset T} (hi : i ∉ I) :
    (larger i I).card = I.card+1 := card_insert_of_notMem hi

lemma send_larger {T : Type} [LinearOrder T] (π : Perm T) (i : T) (I : Finset T) :
    send π (larger i I) = larger (π i) (send π I) := send_insert _ _ _

end Fruit.Digits

namespace Fruit.Stage
open Rank.Tate Rank.Lift Rank.Line Digits

variable {p n m t : ℕ} [Fact p.Prime] {B : Type} [Fintype B] [DecidableEq B]
variable {S D H : Stage p B} {π τ : Perm (Option B)} {I : Finset (Option B)}

variable (hp : 5 ≤ p) (hb : 1 ≤ Fintype.card B)

def selected [NeZero n] (h : Move S D n π) (ht : t ≤ Fintype.card B+1)
    (hi : I.card = t) (a : Darts (p^n) I) : Board hp hb S D π t ht a.val :=
  board hb ht hp h ⟨I,hi,a.property⟩

lemma selected_var [NeZero n] (h : Move S D n π) (ht : t ≤ Fintype.card B+1)
    (hi : I.card = t) (a : Darts (p^n) I) :
    Silent.Tate.Semimap (selected hp hb h ht hi a).base π ((p^n:ℕ):ℂ_[p]) (degrees p a.val) :=
  (selected hp hb h ht hi a).base_var

lemma selected_read [NeZero n] (h : Move S D n π) (ht : t ≤ Fintype.card B+1)
    (hi : I.card = t) (a : Darts (p^n) I) (x : Free p B t) :
    read hb D t ht ((selected hp hb h ht hi a).base x) =
      act hp S D n π t a.val (read hb S t ht x) :=
  (selected hp hb h ht hi a).square x

theorem selected_comp [NeZero n] [NeZero m] [NeZero (n+m)] (h : Move S D n π)
    (h' : Move D H m τ) (ht : t ≤ Fintype.card B+1) (hi : I.card = t)
    (a : Darts (p^n) I) (d : Darts (p^m) (send π I)) (x : Free p B t) :
    read hb H t ht ((selected hp hb (h.comp h') ht hi (stack p π I a d)).base x) =
      read hb H t ht ((selected hp hb h' ht ((send_card π I).trans hi) d).base
        ((selected hp hb h ht hi a).base x)) := by
  subst t
  rw [selected_read,selected_read,selected_read]
  exact DFunLike.congr_fun (act_add hp h h' a.property d.property) _

variable (h : Move S D 1 π)

def picked (ht : t ≤ Fintype.card B+1) (hi : I.card = t) (a : Darts p I) :=
  (selected hp hb h ht hi (solo p I a)).base

theorem picked_read (ht : t ≤ Fintype.card B+1) (hi : I.card = t)
    (a : Darts p I) (x : Free p B t) :
    read hb D t ht (picked hp hb h ht hi a x) =
      Float.turn hp S.chart D.chart π t (Grid.digits a.val) (read hb S t ht x) := by
  rw [picked,selected_read,one_as_turn]
  rfl

theorem picked_var (ht : t ≤ Fintype.card B+1) (hi : I.card = t) (a : Darts p I) :
    Silent.Tate.Semimap (picked hp hb h ht hi a) π (p:ℂ_[p])
      (fun j => (Grid.digits a.val j:ℂ_[p])) := by
  have he := selected_var hp hb h ht hi (solo p I a)
  have hq : ((p^1:ℕ):ℂ_[p]) = (p:ℂ_[p]) := by rw [pow_one]
  rw [← hq]
  exact he

variable [LinearOrder (Option B)]
variable {i : Option B} (hi : i ∉ I) (ht : I.card+1 ≤ Fintype.card B+1)

theorem no_hit (a : Darts p I) (ha : Grid.digits a.val i + 1 < p) (x : Free p B (I.card+1)) :
    read hb D I.card (by omega) (picked hp hb h (t:=I.card) (by omega) rfl (next hi p a)
      (step hb S ht (some i) x)) =
    read hb D I.card (by omega) (picked hp hb h (t:=I.card) (by omega) rfl a
      (step hb S ht none x)) := by
  rw [picked_read,picked_read,step_read,step_read,next_up hi a ha,line_none]
  exact Float.turn_no_carry hp S.chart D.chart h.tick (limits a).1 (limits a).2
    i ha _ (read_live hb S ht x)

theorem hit_zero (a : Darts p (larger i I)) (x : Free p B (I.card+1)) :
    read hb D I.card (by omega) (picked hp hb h (t:=I.card) (by omega) rfl (forget i I a)
      (step hb S ht none x)) =
    read hb D I.card (by omega) (step hb D ht none
      (picked hp hb h ht (larger_card hi) a x)) := by
  rw [picked_read,step_read,step_read,picked_read,line_none,line_none]
  have ht' := (limits a).2
  rw [larger_card hi] at ht'
  exact Float.turn_carry_zero hp S.chart D.chart h.tick (limits a).1 ht' _ (read_live hb S ht x)

theorem hit_one (a : Darts p (larger i I)) (x : Free p B (I.card+1)) :
    read hb D I.card (by omega) (picked hp hb h (t:=I.card) (by omega) rfl
      (next hi p (forget i I a)) (step hb S ht (some i) x)) =
    read hb D I.card (by omega) (step hb D ht (some (π i))
      (picked hp hb h ht (larger_card hi) a x)) := by
  rw [picked_read,step_read,step_read,picked_read,next_reset hi _ (forget_max a)]
  have ht' := (limits a).2
  rw [larger_card hi] at ht'
  exact Float.turn_carry hp S.chart D.chart h.tick (limits a).1 ht' i
    (forget_max a) _ (read_live hb S ht x)

end Fruit.Stage
end

open Finset Dwork Equiv TgfqtShortProof.Toric
open scoped Classical
noncomputable section
namespace Fruit.Stage

open Silent.Tate Fiber.Shell
open Rank.Line Rank.Tate

variable {p n m t s u : ℕ} [Fact p.Prime] {A B : Type}
variable [Fintype B] [DecidableEq B] {π : Perm (Option B)}

abbrev Label (A B : Type) [Fintype B] (t : ℕ) := A → Seat B t
abbrev Tiles (A B : Type) [Fintype B] (t : ℕ) := Label A B t × Mon B
abbrev Sheet (p : ℕ) [Fact p.Prime] (A B : Type) [Fintype B] (t : ℕ) :=
  Coeffs p (Label A B t) (Option B)
abbrev Maps (p : ℕ) [Fact p.Prime] (A B : Type) [Fintype B] (t s : ℕ) :=
  RowMap p (Label A B t) (Label A B s) (Option B)

variable (A : Type) [Fintype A]

def weight (B : Type) [Fintype B] (t : ℕ) : Tiles A B t → ℕ :=
  wordWeight (sumWeight A (depth B t))

def trim (p : ℕ) [Fact p.Prime] (A B : Type) [Fintype A] [Fintype B] :
    (t : ℕ) → Maps p A B t t
  | 0 => P p A (none : Option B)
  | _+1 => 1

lemma trim_pos (x : Sheet p A B (t+1)) : trim p A B (t+1) x = x := rfl

lemma trim_norm (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] (t : ℕ) :
    ‖trim p A B t‖ ≤ 1 := by
  cases t with
  | zero => exact P_norm _ _ _
  | succ t => exact ContinuousLinearMap.norm_id_le

lemma trim_sq (x : Sheet p A B t) : trim p A B t (trim p A B t x) = trim p A B t x := by
  cases t with
  | zero => exact DFunLike.congr_fun (P_sq p A (none:Option B)) x
  | succ t => rfl

lemma weight_zero (x : Tiles A B 0) : weight A B 0 x = x.2.degree := by
  rw [weight,wordWeight,sumWeight]
  simp [depth]

lemma trim_height (x y : Tiles A B t) (h : weight A B t x ≠ weight A B t y) :
    trim p A B t (Rank.Tate.basis p x) y = 0 := by
  cases t with
  | zero =>
    rw [weight_zero,weight_zero] at h
    exact P_degree (none:Option B) x.1 x.2 y.1 y.2 h.symm
  | succ t =>
    rw [trim_pos,Rank.Tate.basis_apply,if_neg]
    exact fun he => h (congrArg _ he.symm)

variable {A}

lemma travel_comp {I J K : Type} {F : Ball p J →L[ℂ_[p]] Ball p K}
    {U : Ball p I →L[ℂ_[p]] Ball p J} {g : J → ℕ} {w : K → ℕ}
    {ρ : ℝ} (hr : 0 ≤ ρ) (hu : ρ ≤ 1) (hf : ‖F‖ ≤ 1)
    (hl : ∀ i j, g i < w j → F (Rank.Tate.basis p i) j = 0)
    (h : Travel ρ g U) : Travel ρ w (F.comp U) := by
  intro x j
  rw [ContinuousLinearMap.comp_apply]
  apply output_bound F _ _ (pow_nonneg hr _)
  intro i
  by_cases he : g i < w j
  · rw [hl i j he,norm_zero,mul_zero]
    exact pow_nonneg hr _
  have hh : ‖F (Rank.Tate.basis p i) j‖ ≤ 1 :=
    (Rank.Tate.term_norm _ _).trans (by simpa [Rank.Tate.basis_norm] using F.le_of_opNorm_le hf (Rank.Tate.basis p i))
  exact (mul_le_of_le_one_right (norm_nonneg _) hh).trans
    ((h x i).trans (pow_le_pow_of_le_one hr hu (le_of_not_gt he)))

def fanout (A : Type) [Fintype A] (f : Drift p (Option B)) (L : Lanes p B t s) :
    Maps p A B t s :=
  (trim p A B s).comp (Drift.allRows A f L)

lemma fanout_bound (f : Drift p (Option B)) {L : Lanes p B t s} (h : ‖L‖ ≤ 1) :
    ‖fanout A f L‖ ≤ 1 :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (trim_norm _ _ _ _)).trans (Drift.allRows_bound A f h))

lemma fanout_noninc (f : Drift p (Option B)) {L : Lanes p B t s}
    (hl : Noninc (depth B t) (depth B s) L) (x : Tiles A B t) (y : Tiles A B s)
    (h : weight A B t x < weight A B s y) :
    fanout A f L (Rank.Tate.basis p x) y = 0 := by
  let a := Drift.allRows A f L (Rank.Tate.basis p x)
  have hu : ∀ j : Tiles A B s, weight A B t x < weight A B s j → a j = 0 :=
    fun j hj => cross_noninc A _ f.hp f.hd hl x.1 x.2 j.1 j.2 hj
  change trim p A B s a y = 0
  rw [apply_eq_tsum_matrixEntry]
  refine Eq.trans (tsum_congr (g := fun _ => (0:ℂ_[p])) fun j => ?_) (by simp)
  by_cases hj : weight A B s j = weight A B s y
  · rw [hu j (hj.symm ▸ h),mul_zero]
  rw [show matrixEntry (trim p A B s) y j = 0 from trim_height _ _ _ hj,
    zero_mul]

theorem fanout_cost (f : Drift p (Option B)) {L : Lanes p B t t} (hs : f.affine L)
    (hq : ‖f.scale‖ ≤ Raw.rate p) (hl : Travel (Raw.rate p) (wordWeight (depth B t)) L) :
    Travel (Raw.rate p) (weight A B t) (fanout A f L) := by
  refine travel_comp (Raw.rate_pos p).le (Raw.rate_lt_one p).le (trim_norm _ _ _ _)
    (g:=weight A B t) (fun i j hej => trim_height A i j hej.ne) ?_
  rw [Drift.allRows,cross_common]
  exact (Rank.Multi.both_cost (B:=fun _ : A => Seat B t) 1 f.perm
    (Raw.rate_pos p).le (Raw.rate_lt_one p).le hq f.hd (fun _ => depth B t)
    (fun _ => L) (fun _ => hl)).2

theorem fanout_nuclear (f : Drift p (Option B)) (L : Lanes p B t t)
    (hq : ‖f.scale‖ < 1) : IsNuclear (fanout A f L) :=
  (trace_formula (Drift.allRows_var A f L) hq f.hd).1.comp_left _

end Fruit.Stage
end
end

/- Chain -/
section
open Finset Dwork Equiv TgfqtShortProof.Toric
open scoped Classical
noncomputable section
namespace Fruit.Stage

open Silent.Tate Fiber.Shell

variable {p t s u : ℕ} [Fact p.Prime] {A B : Type} [Fintype B] [DecidableEq B]
variable (A : Type) [Fintype A]
variable {f g : Drift p (Option B)}

theorem compare (hb : 1 ≤ Fintype.card B) (S : Stage p B) (ht : t ≤ Fintype.card B+1)
    {f g : Drift p (Option B)} (he : f = g) {L M : Lanes p B s t}
    (h : ∀ x, read hb S t ht (L x) = read hb S t ht (M x)) :
    fanout A f L = fanout A g M := by
  subst g
  cases t with
  | zero =>
    apply cross_project A f.perm f.hp f.hd (c:=none)
    intro x
    exact read_rel hb S _ (h x)
  | succ t =>
    have hm : L = M := ContinuousLinearMap.ext fun x => read_inj hb S ht (h x)
    rw [hm]

lemma descend_common [LinearOrder A] {L : Operator p (Option B) (Option B)}
    (σ : Perm A) (hf : f.scale ≠ 0) (hl : f.affine L)
    {V : Operator p Unit (Option B)} (hv : f.affine V)
    (hc : ∀ x, columnBoundary p B (V x) = L (columnBoundary p B x)) :
    let T := common σ f.perm f.hp f.hd (fun _ : A => L)
    let P₀ := P p A (none : Option B)
    (P₀.comp T).comp P₀ = P₀.comp T := by
  intro T P₀
  have hu : Semilinear T f.perm f.scale f.digit := common_var _ _ _ _ _
  have hr := row_maps_rel σ f.hp f.hd hl hv hc
  have he := descend (none : Option B) none hu hf hr
  rw [mul_sub,mul_one,sub_eq_zero] at he
  exact he.symm

theorem descend_cross {L : Operator p (Option B) (Option B)}
    (hf : f.scale ≠ 0) (hl : f.affine L) {V : Operator p Unit (Option B)}
    (hv : f.affine V) (hc : ∀ x, columnBoundary p B (V x) = L (columnBoundary p B x)) :
    let T := f.allRows A L
    let P₀ := P p A (none : Option B)
    (P₀.comp T).comp P₀ = P₀.comp T := by
  letI := LinearOrder.lift' (Fintype.equivFin A) (Fintype.equivFin A).injective
  rw [Drift.allRows,cross_common]
  exact descend_common A 1 hf hl hv hc

def permute (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] (t : ℕ) (σ : Perm A) :
    Maps p A B t t :=
  (trim p A B t).comp (reorder σ)

lemma descend_permute (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] (t : ℕ) (σ : Perm A) :
    (permute A p B t σ).comp (trim p A B t) = permute A p B t σ := by
  cases t with
  | succ t => rfl
  | zero =>
    apply ContinuousLinearMap.ext
    intro x
    exact reorder_descend none none σ x

variable {A}

lemma permute_mul (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] (t : ℕ) (σ ρ : Perm A) :
    (permute A p B t σ).comp (permute A p B t ρ) = permute A p B t (σ*ρ) := by
  change (permute A p B t σ).comp ((trim p A B t).comp (reorder ρ)) = _
  rw [← ContinuousLinearMap.comp_assoc,descend_permute,permute,
    ContinuousLinearMap.comp_assoc,reorder_comp]
  rfl

def Down (A : Type) [Fintype A] (L : Maps p A B t s) : Prop :=
  L.comp (trim p A B t) = L

lemma Down.positive (L : Maps p A B (t+1) s) : Down A L := rfl

lemma Down.value {L : Maps p A B t s} (h : Down A L) (x : Sheet p A B t) :
    L (trim p A B t x) = L x := DFunLike.congr_fun h x

theorem descend_board {n : ℕ} [NeZero n] {hp : 5 ≤ p} {hb : 1 ≤ Fintype.card B}
    {S D : Stage p B} {π : Perm (Option B)} {ht : t ≤ Fintype.card B+1}
    {z : Option B → Fin (p^n)} (V : Board hp hb S D π t ht z) :
    Down A (fanout A (Drift.cartier p π (p^n) (Grid.digits z)) V.base) := by
  cases t with
  | succ t => exact Down.positive _
  | zero =>
    let f := Drift.cartier p π (p^n) (Grid.digits z)
    have hf : f.scale ≠ 0 := by
      change ((p^n:ℕ):ℂ_[p]) ≠ 0
      exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
    exact descend_cross A hf V.base_var V.upper_var V.chain

theorem commute_permute (σ : Perm A) {L : Lanes p B t s} (hl : f.affine L)
    (hd : Down A (fanout A f L)) :
    (permute A p B s σ).comp (fanout A f L) =
      (fanout A f L).comp (permute A p B t σ) := by
  change (permute A p B s σ).comp ((trim _ _ _ _).comp (Drift.allRows A f L)) =
    (fanout A f L).comp ((trim _ _ _ _).comp (reorder σ))
  rw [← ContinuousLinearMap.comp_assoc,← ContinuousLinearMap.comp_assoc (fanout _ _ _),
    descend_permute,show (fanout A f L).comp (trim p A B t) = fanout A f L from hd,
    permute,fanout,ContinuousLinearMap.comp_assoc,ContinuousLinearMap.comp_assoc,
    Drift.allRows_reorder A σ hl]

theorem combine_boards {L : Lanes p B u t} {M : Lanes p B t s}
    (hm : g.affine M) (hl : f.affine L) (hd : Down A (fanout A g M)) :
    (fanout A g M).comp (fanout A f L) = fanout A (g.comp f) (M.comp L) := by
  change (fanout A g M).comp ((trim _ _ _ _).comp (Drift.allRows A f L)) = _
  rw [← ContinuousLinearMap.comp_assoc,
    show (fanout A g M).comp (trim p A B t) = fanout A g M from hd,fanout,
    ContinuousLinearMap.comp_assoc,Drift.allRows_comp A hm hl]
  rfl

end Fruit.Stage
end

open Finset Dwork Equiv TgfqtShortProof.Toric
open scoped Classical
noncomputable section
namespace Fruit.Stage

open Digits Rank.Tate Silent.Tate

variable {p n m t : ℕ} [Fact p.Prime] {B : Type} [Fintype B] [DecidableEq B]
variable {S D H : Stage p B} {π τ : Perm (Option B)} {I : Finset (Option B)}
variable (A : Type) [Fintype A] (hp : 5 ≤ p) (hb : 1 ≤ Fintype.card B)

lemma available (hi : I.card = t) : t ≤ Fintype.card B+1 := by
  rw [← hi,← Fintype.card_option]
  exact card_le_univ _

def branch [NeZero n] (h : Move S D n π) (hi : I.card = t) (a : Darts (p^n) I) :
    Maps p A B t t :=
  fanout A (Drift.cartier p π (p^n) (Grid.digits a.val))
    (selected hp hb h (available hi) hi a).base

lemma branch_nuc [NeZero n] (h : Move S D n π) (hi : I.card = t) (a : Darts (p^n) I) :
    IsNuclear (branch A hp hb h hi a) :=
  fanout_nuclear (Drift.cartier p π (p^n) (Grid.digits a.val)) _ (power_contract p n)

lemma branch_cost [NeZero n] (h : Move S D n π) (hi : I.card = t) (a : Darts (p^n) I) :
    Travel (Raw.rate p) (weight A B t) (branch A hp hb h hi a) :=
  fanout_cost (f:=Drift.cartier p π (p^n) (Grid.digits a.val))
    (selected_var hp hb h _ hi a) (charge_le p n)
    (is_costed hb _ hp (selected hp hb h _ hi a))

lemma branch_perm [NeZero n] (h : Move S D n π) (hi : I.card = t) (a : Darts (p^n) I)
    (σ : Perm A) :
    (permute A p B t σ).comp (branch A hp hb h hi a) =
      (branch A hp hb h hi a).comp (permute A p B t σ) :=
  commute_permute (f:=Drift.cartier p π (p^n) (Grid.digits a.val)) σ (selected_var hp hb h _ hi a) (descend_board (selected hp hb h _ hi a))

theorem branch_join [NeZero n] [NeZero m] [NeZero (n+m)]
    (h : Move S D n π) (h' : Move D H m τ) (hi : I.card = t)
    (a : Darts (p^n) I) (d : Darts (p^m) (send π I)) :
    branch A hp hb (h.comp h') hi (stack p π I a d) =
      (branch A hp hb h' ((send_card π I).trans hi) d).comp (branch A hp hb h hi a) := by
  have hj := (send_card π I).trans hi
  let f := Drift.cartier p π (p^n) (Grid.digits a.val)
  let g := Drift.cartier p τ (p^m) (Grid.digits d.val)
  have hf : f.affine (selected hp hb h (available hi) hi a).base := selected_var _ _ _ _ _ _
  have hg : g.affine (selected hp hb h' (available hi) hj d).base := selected_var _ _ _ _ _ _
  rw [branch,branch,branch,combine_boards hg hf (descend_board (selected hp hb h' _ hj d))]
  exact Stage.compare A hb H _ (Drift.cartier_append π τ a.val d.val).symm
    (selected_comp hp hb h h' _ hi a d)

variable [LinearOrder (Option B)]

def transfer (S D : Stage p B) (n : ℕ) (π : Perm (Option B)) (t : ℕ) (I : Finset (Option B)) :
    Maps p A B t t :=
  if h : Move S D n π ∧ I.card = t ∧ NeZero n then
    let _ : NeZero n := h.2.2
    blend S.scalar π I (branch A hp hb h.1 h.2.1)
  else 0

lemma transfer_eq [NeZero n] (h : Move S D n π) (hi : I.card = t) :
    transfer A hp hb S D n π t I = blend S.scalar π I (branch A hp hb h hi) :=
  dif_pos ⟨h,hi,inferInstance⟩

lemma transfer_nuc [NeZero n] (h : Move S D n π) (hi : I.card = t) :
    IsNuclear (transfer A hp hb S D n π t I) := by
  rw [transfer_eq A hp hb h hi,blend]
  exact Nuclear.sum_nuclear _ _ fun a => (branch_nuc A hp hb h hi a).smul _

lemma transfer_cost [NeZero n] (h : Move S D n π) (hi : I.card = t) :
    Travel (Raw.rate p) (weight A B t) (transfer A hp hb S D n π t I) := by
  rw [transfer_eq A hp hb h hi,blend]
  exact Nuclear.branch_sum _ _ _ (fun _ _ => norm_ink (scalar_le S) _ _ _)
    (fun a _ => branch_cost A hp hb h hi a)

lemma transfer_perm [NeZero n] (h : Move S D n π) (hi : I.card = t) (σ : Perm A)
    (x : Sheet p A B t) :
    permute A p B t σ (transfer A hp hb S D n π t I x) =
      transfer A hp hb S D n π t I (permute A p B t σ x) := by
  rw [transfer_eq A hp hb h hi,blend]
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,map_sum,map_smul]
  refine sum_congr rfl fun a _ => ?_
  rw [show permute A p B t σ (branch A hp hb h hi a x) = _ from
    DFunLike.congr_fun (branch_perm A hp hb h hi a σ) x]
  rfl

theorem transfer_comp [NeZero n] [NeZero m] (h : Move S D n π) (h' : Move D H m τ)
    (hi : I.card = t) :
    transfer A hp hb S H (n+m) (τ*π) t I =
      (transfer A hp hb D H m τ t (send π I)).comp (transfer A hp hb S D n π t I) := by
  let _ : NeZero (n+m) := ⟨by have := NeZero.pos n; omega⟩
  rw [transfer_eq A hp hb (h.comp h') hi,transfer_eq A hp hb h' ((send_card π I).trans hi),
    transfer_eq A hp hb h hi]
  exact blend_product h.scalar τ I _ _ _ (branch_join A hp hb h h' hi)

def traverse (S : Stage p B) (n : ℕ) (π : Perm (Option B)) (t : ℕ) (I : Finset (Option B)) :
    ℕ → Maps p A B t t
  | 0 => 1
  | k+1 => (transfer A hp hb S S n π t (send (π^k) I)).comp (traverse S n π t I k)

theorem transfer_repeat [NeZero n] (h : Move S S n π) (hi : I.card = t)
    (k : ℕ) (hk : 0 < k) :
    traverse A hp hb S n π t I k = transfer A hp hb S S (n*k) (π^k) t I := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases he : k=0
    · subst k
      rw [traverse,traverse,pow_zero,send_one,pow_one,Nat.mul_one]
      rfl
    let _ : NeZero k := ⟨he⟩
    rw [traverse,ih (NeZero.pos _),Nat.mul_succ,pow_succ',transfer_comp A hp hb (h.repeat k) h hi]

end Fruit.Stage
end

open Finset Dwork Equiv TgfqtShortProof.Toric
open scoped Classical
noncomputable section
namespace Fruit.Stage

open Digits Fiber.Koszul
variable {p n m t : ℕ} [Fact p.Prime] {B : Type} [Fintype B] [DecidableEq B]
variable {S D H : Stage p B} {π τ : Perm (Option B)} {I : Finset (Option B)}
variable (A : Type) [Fintype A] (hp : 5 ≤ p) (hb : 1 ≤ Fintype.card B)

def lane (S : Stage p B) (ht : t+1 ≤ Fintype.card B+1) (j : Option (Option B)) :
    Maps p A B (t+1) t := fanout A (Drift.translate p j) (step hb S ht j)

lemma lane_var (S : Stage p B) (ht : t+1 ≤ Fintype.card B+1) (j : Option (Option B)) :
    (Drift.translate p j).affine (step hb S ht j) := step_var hb S ht j

lemma lane_comm (S : Stage p B) (ht : t+2 ≤ Fintype.card B+1) (j k : Option (Option B))
    (x : Sheet p A B (t+2)) :
    lane A hb S (t:=t) (by omega) j (lane A hb S ht k x) =
      lane A hb S (t:=t) (by omega) k (lane A hb S ht j x) := by
  let hw : t+1 ≤ Fintype.card B+1 := by omega
  have he : (lane A hb S hw j).comp (lane A hb S ht k) =
      (lane A hb S hw k).comp (lane A hb S ht j) := by
    unfold lane
    rw [combine_boards (lane_var hb S hw j) (lane_var hb S ht k) (Down.positive _),
      combine_boards (lane_var hb S hw k) (lane_var hb S ht j) (Down.positive _)]
    exact Stage.compare A hb S (by omega) (Drift.translation_comm p j k) (step_comm hb S ht j k)
  exact DFunLike.congr_fun he x

lemma lane_perm (S : Stage p B) (ht : t+1 ≤ Fintype.card B+1) (j : Option (Option B))
    (σ : Perm A) (x : Sheet p A B (t+1)) :
    permute A p B t σ (lane A hb S ht j x) =
      lane A hb S ht j (permute A p B (t+1) σ x) :=
  DFunLike.congr_fun (commute_permute σ (lane_var hb S ht j) (Down.positive _)) x

def diff (S : Stage p B) (t : ℕ) (i : Option B) : Maps p A B (t+1) t :=
  if ht : t+1 ≤ Fintype.card B+1 then
    lane A hb S ht (some i) - S.scalar i • lane A hb S ht none
  else 0

lemma diff_apply (S : Stage p B) (ht : t+1 ≤ Fintype.card B+1) (i : Option B)
    (x : Sheet p A B (t+1)) :
    diff A hb S t i x = lane A hb S ht (some i) x - S.scalar i • lane A hb S ht none x := by
  rw [diff,dif_pos ht]
  rfl

theorem diff_comm (S : Stage p B) (t : ℕ) (i j : Option B) (x : Sheet p A B (t+2)) :
    diff A hb S t i (diff A hb S (t+1) j x) = diff A hb S t j (diff A hb S (t+1) i x) := by
  by_cases ht : t+2 ≤ Fintype.card B+1
  · have hl : t+1 ≤ Fintype.card B+1 := by omega
    simp only [diff_apply A hb S hl,diff_apply A hb S ht,map_sub,map_smul,smul_sub]
    rw [lane_comm A hb S ht (some i) (some j),lane_comm A hb S ht (some i) none,
      lane_comm A hb S ht none (some j),smul_comm (S.scalar i) (S.scalar j)]
    abel
  have he (k) : diff A hb S (t+1) k = 0 := dif_neg ht
  rw [he,he,ContinuousLinearMap.zero_apply,map_zero,map_zero]

lemma diff_perm (S : Stage p B) (t : ℕ) (i : Option B) (σ : Perm A) (x : Sheet p A B (t+1)) :
    permute A p B t σ (diff A hb S t i x) =
      diff A hb S t i (permute A p B (t+1) σ x) := by
  by_cases ht : t+1 ≤ Fintype.card B+1
  · rw [diff_apply A hb S ht,diff_apply A hb S ht,map_sub,map_smul,lane_perm,lane_perm]
  simp [diff,ht]

variable (h : Move S D 1 π)

def onTick (hi : I.card = t) (a : Darts p I) : Maps p A B t t :=
  fanout A (Drift.cartier p π p (Grid.digits a.val)) (picked hp hb h (available hi) hi a)

lemma tick_var (hi : I.card = t) (a : Darts p I) :
    (Drift.cartier p π p (Grid.digits a.val)).affine (picked hp hb h (available hi) hi a) :=
  picked_var hp hb h _ hi a

lemma tick_eq (hi : I.card = t) (a : Darts p I) :
    onTick A hp hb h hi a = branch A hp hb h hi (solo p I a) := by
  have he : Drift.cartier p π p (Grid.digits a.val) =
      Drift.cartier p π (p^1) (Grid.digits (solo p I a).val) :=
    congrArg (fun q => Drift.cartier p π q (Grid.digits a.val)) (pow_one p).symm
  rw [onTick,he]
  rfl

lemma tick_down (hi : I.card = t) (a : Darts p I) :
    Down A (onTick A hp hb h hi a) := by
  rw [tick_eq]
  exact descend_board (selected hp hb h _ hi (solo p I a))

variable [LinearOrder (Option B)]

lemma blend_cast {J V : Type} [Fintype J] [LinearOrder J] [AddCommGroup V] [Module ℂ_[p] V]
    (β : J → ℂ_[p]) (π : Perm J) (I : Finset J) (F : Darts p I → V)
    (G : Darts (p^1) I → V) (he : ∀ a, F a = G (solo p I a)) :
    blend β π I G = blend β π I F := by
  unfold blend
  symm
  refine Fintype.sum_equiv (solo p I) (fun a => ink β π I (Grid.digits a.val) • F a)
    (fun a => ink β π I (Grid.digits a.val) • G a) fun a => ?_
  rw [he]
  rfl

lemma transfer_one (hi : I.card = t) :
    transfer A hp hb S D 1 π t I = blend S.scalar π I (onTick A hp hb h hi) := by
  rw [transfer_eq A hp hb h hi]
  exact blend_cast S.scalar π I _ _ (tick_eq A hp hb h hi)

variable {i : Option B} (hi : i ∉ I) (ht : I.card+1 ≤ Fintype.card B+1)

set_option maxHeartbeats 800000 in
theorem tick_idle (a : Darts p I) (ha : Grid.digits a.val i + 1 < p) :
    (onTick A hp hb h rfl (next hi p a)).comp (lane A hb S ht (some i)) =
      (onTick A hp hb h rfl a).comp (lane A hb S ht none) := by
  unfold lane onTick
  rw [combine_boards (tick_var hp hb h rfl (next hi p a)) (lane_var hb S ht (some i))
      (tick_down A hp hb h _ _),
    combine_boards (tick_var hp hb h rfl a) (lane_var hb S ht none)
      (tick_down A hp hb h _ _)]
  refine Stage.compare A hb D (available (I:=I) rfl) ?_ ?_
  · rw [next_up hi a ha]
    exact Drift.no_carry _ _ _ _
  exact no_hit hp hb h hi ht a ha

set_option maxHeartbeats 800000 in
theorem tick_up (a : Darts p (larger i I)) :
    (onTick A hp hb h rfl (next hi p (forget i I a))).comp (lane A hb S ht (some i)) =
      (lane A hb D ht (some (π i))).comp (onTick A hp hb h (larger_card hi) a) := by
  unfold lane onTick
  rw [combine_boards (tick_var hp hb h rfl (next hi p (forget i I a)))
      (lane_var hb S ht (some i)) (tick_down A hp hb h _ _),
    combine_boards (lane_var hb D ht (some (π i))) (tick_var hp hb h (larger_card hi) a)
      (Down.positive _)]
  refine Stage.compare A hb D (available (I:=I) rfl) ?_ ?_
  · rw [next_reset hi _ (forget_max a)]
    exact Drift.carry _ _ _ _ (forget_max a)
  exact hit_one hp hb h hi ht a

set_option maxHeartbeats 800000 in
theorem tick_stay (a : Darts p (larger i I)) :
    (onTick A hp hb h rfl (forget i I a)).comp (lane A hb S ht none) =
      (lane A hb D ht none).comp (onTick A hp hb h (larger_card hi) a) := by
  unfold lane onTick
  rw [combine_boards (tick_var hp hb h rfl (forget i I a)) (lane_var hb S ht none)
      (tick_down A hp hb h _ _),
    combine_boards (lane_var hb D ht none) (tick_var hp hb h (larger_card hi) a)
      (Down.positive _)]
  exact Stage.compare A hb D (available (I:=I) rfl) (Drift.carry_zero p π _)
    (hit_zero hp hb h hi ht a)

def Chain (S D : Stage p B) (n : ℕ) (π : Perm (Option B)) : Prop :=
  ∀ t (I : Finset (Option B)), I.card = t → ∀ i ∉ I, ∀ x,
    transfer A hp hb S D n π t I (parity ℂ_[p] i I • diff A hb S t i x) =
      parity ℂ_[p] (π i) (send π I) •
        diff A hb D t (π i) (transfer A hp hb S D n π (t+1) (larger i I) x)

theorem tick_chain (h : Move S D 1 π) : Chain A hp hb S D 1 π := by
  intro t I ht i hi x
  subst t
  have hb' : I.card+1 ≤ Fintype.card B+1 := available (larger_card hi)
  have he := Digits.carry S.scalar π hi
    (fun a => onTick A hp hb h rfl a (lane A hb S hb' (some i) x))
    (fun a => onTick A hp hb h rfl a (lane A hb S hb' none x))
    (fun a => lane A hb D hb' (some (π i)) (onTick A hp hb h (larger_card hi) a x))
    (fun a => lane A hb D hb' none (onTick A hp hb h (larger_card hi) a x))
    (fun a ha => DFunLike.congr_fun (tick_idle A hp hb h hi hb' a ha) x)
    (fun a => DFunLike.congr_fun (tick_up A hp hb h hi hb' a) x)
    (fun a => DFunLike.congr_fun (tick_stay A hp hb h hi hb' a) x)
  have hs : D.scalar (π i) = S.scalar i ^ p := by rw [h.scalar,pow_one]
  rw [map_smul,transfer_one A hp hb h (I:=I) rfl,
    transfer_one A hp hb h (larger_card hi),diff_apply A hb D hb',hs,
    diff_apply A hb S hb']
  simp only [blend,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,map_sum,map_smul,
    map_sub,smul_sub,sum_sub_distrib,smul_sum] at he ⊢
  simp only [smul_smul] at he ⊢
  simpa only [mul_comm,mul_left_comm,mul_assoc] using he

variable {A hp hb}

theorem Chain.comp [NeZero n] [NeZero m] (f : Move S D n π) (g : Move D H m τ)
    (h : Chain A hp hb S D n π) (h' : Chain A hp hb D H m τ) : Chain A hp hb S H (n+m) (τ*π) := by
  intro t I ht i hi x
  have ha : (larger i I).card = t+1 := (larger_card hi).trans (congrArg Nat.succ ht)
  rw [transfer_comp A hp hb f g ht,transfer_comp A hp hb f g ha,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,h _ I ht i hi,send_larger,send_mul,Perm.mul_apply,
    h' _ _ ((send_card π I).trans ht) (π i) (mt (mem_send π I i).mp hi)]

end Fruit.Stage
end
end
