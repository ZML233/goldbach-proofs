import Conjectures.YesMetaSetTheory.SharpDevlinIndiscerniblesFullL.DevlinBlockValues
import Conjectures.YesMetaSetTheory.SharpDevlinIndiscernibleCollapseCofinality.DevlinIndiscernibleOmegaMinimum

/-! # Devlin V.2.16(c)：最小 ω 坐标排除项值的变化 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {C : M.Domain} {hn : Nonempty ((fun a : M.Domain => {x : M.Domain // M.mem x a}) C)}

private abbrev sharp_devlin_pair_m {A : Type u} (a b : A) : Fin 2 → A :=
  Fin.cases a (fun _ => b)

private theoremₛ sharp_devlin_pair_order_l {A : Type u} (rel : A → A → Prop) {a b : A}
    (ab : rel a b) : ∀ i j : Fin 2, i < j → rel (sharp_devlin_pair_m a b i) (sharp_devlin_pair_m a b j) := by
  intro i
  refine Fin.cases ?_ ?_ i
  · intro j
    refine Fin.cases (fun h => (Nat.lt_irrefl 0 h).elim) (fun _ _ => ab) j
  · intro i j ij
    have high : i.val + 1 < j.val := ij
    have hj := j.isLt
    omega

/-- Use the original below-first-input formula on any other increasing input
    tuple with the same initial tuple and block lengths. -/
private theoremₛ sharp_devlin_value_below_l {ω T : M.Domain}
    (ext : Extensional ((rt_model_l C hn))) {H : ((rt_model_l C hn)).Domain → Prop} (ind : SharpTupleIndiscernible_d H)
    (b : ((rt_model_l C hn)).Domain) (empty : ∀ x, ¬ ((rt_model_l C hn)).mem x b)
    {r n : Nat} (head head' : Fin r → ((rt_model_l C hn)).Domain) (a a' : Fin (n + 1) → ((rt_model_l C hn)).Domain)
    (hh : ∀ i, H (head i)) (hh' : ∀ i, H (head' i)) (ha : ∀ i, H (a i)) (ha' : ∀ i, H (a' i))
    (ih : ∀ i j, i < j → M.mem (head i).val (head j).val)
    (ih' : ∀ i j, i < j → M.mem (head' i).val (head' j).val)
    (ia : ∀ i j, i < j → M.mem (a i).val (a j).val)
    (ia' : ∀ i j, i < j → M.mem (a' i).val (a' j).val)
    (before : ∀ i j, M.mem (head i).val (a j).val)
    (before' : ∀ i j, M.mem (head' i).val (a' j).val)
    (t : Wt_term_m (Fin (r + (n + 1))) (St_label_m (kp_pair_l (ZF.modelsKP Z)) ω T)) {x y : ((rt_model_l C hn)).Domain}
    (vx : St_term_native_d (kp_pair_l (ZF.modelsKP Z)) (Fin.addCases head a) b t x)
    (vy : St_term_native_d (kp_pair_l (ZF.modelsKP Z)) (Fin.addCases head' a') b t y)
    (low : M.mem x.val (a 0).val) : M.mem y.val (a' 0).val := by
  let join (p : Fin r → ((rt_model_l C hn)).Domain) (q : Fin (n + 1) → ((rt_model_l C hn)).Domain) :
      Fin (r + (n + 1)) → ((rt_model_l C hn)).Domain := Fin.addCases p q
  have member (p : Fin r → ((rt_model_l C hn)).Domain) (q : Fin (n + 1) → ((rt_model_l C hn)).Domain)
      (hp : ∀ i, H (p i)) (hq : ∀ i, H (q i)) (i : Fin (r + (n + 1))) : H (join p q i) := by
    refine Fin.addCases (motive := fun j => H (join p q j)) ?_ ?_ i
    · intro j
      simpa only [join, Fin.addCases_left] using hp j
    · intro j
      simpa only [join, Fin.addCases_right] using hq j
  let terms : Fin 2 → Wt_term_m (Fin (r + (n + 1))) (St_label_m (kp_pair_l (ZF.modelsKP Z)) ω T) :=
    sharp_devlin_pair_m t (.gen ((0 : Fin (n + 1)).natAdd r))
  have val (p : Fin r → ((rt_model_l C hn)).Domain) (q : Fin (n + 1) → ((rt_model_l C hn)).Domain) (z : ((rt_model_l C hn)).Domain)
      (vz : St_term_native_d (kp_pair_l (ZF.modelsKP Z)) (join p q) b t z) :
      ∀ i, St_term_native_d (kp_pair_l (ZF.modelsKP Z)) (join p q ∘ id) b (terms i) (sharp_devlin_pair_m z (q 0) i) := by
    intro i
    refine Fin.cases ?_ (fun _ => ?_) i
    · exact vz
    · change q 0 = join p q ((0 : Fin (n + 1)).natAdd r)
      simp only [join, Fin.addCases_right]
  let φ : Formula 1 2 := .mem (.bound 0) (.bound 1)
  have equivalent := sharp_devlin_compare_outputs_l (H := H) ext ind b empty (join head a) (join head' a')
    (member head a hh ha) (member head' a' hh' ha')
    (sharp_em_join_order_l ih ia before) (sharp_em_join_order_l ih' ia' before')
    (fun _ => id) terms (sharp_devlin_pair_m x (a 0)) (sharp_devlin_pair_m y (a' 0))
    (val head a x vx) (val head' a' y vy) φ ⟨rfl, rfl⟩ b
  exact equivalent.mp low

/-- On the minimum-ω realization, a term below the first tail coordinate has
    the same value on each separated tail. The alternative increasing graph
    supplies an actual internally coded solution with a smaller ω row. -/
theoremₛ sharp_devlin_least_omega_tail_l {ω θ c R B H E z T : M.Domain}
    (hw : M.IsOmega ω) (standard : Omega_std_d ω) (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) θ)
    (wθ : M.mem ω θ) (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c C R) (tr : M.TransitiveSet C)
    (bc : M.mem B C) (empty : ∀ x, ¬ M.mem x B) (sub : M.MemberSubset H C)
    (en : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) E θ H) (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E θ)
    (internal : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c C B B H) (minRow : Rd_entry_d ω z E)
    (least : ∀ x, M.mem x z → ¬ Devlin_omega_coordinate_d (kp_pair_l (ZF.modelsKP Z)) ω θ C c B x) :
    Sharp_em_tail_preservation_d Z (ω := ω) (T := T) (nx := hn) H ⟨B, bc⟩ := by
  let b : ((rt_model_l C hn)).Domain := ⟨B, bc⟩
  let ext := rt_model_ext_l Z.1 tr hn
  have emptyL (x : ((rt_model_l C hn)).Domain) : ¬ ((rt_model_l C hn)).mem x b := empty x.val
  have ordH (x : M.Domain) (hx : M.mem x H) : M.IsOrdinal x := by
    obtain_dep ⟨i, hi, row⟩ := en.2 x hx
    exact inc.1.2 i hi x row
  let coordinate (x : ((rt_model_l C hn)).Domain) : Prop := M.mem x.val H
  have native : SharpTupleIndiscernible_d coordinate :=
    sharp_devlin_indiscernible_native_l (hn := hn) Z hw tr src bc empty sub ordH internal
  intro r n head early late hh he hl ih ie il before after t x low vx
  obtain_dep ⟨y, vy⟩ := sharp_devlin_term_total_l (Fin.addCases head late) b t
  have headLate (i : Fin r) (j : Fin (n + 1)) : M.mem (head i).val (late j).val :=
    (ordH _ (hl j)).transitive _ (after 0 j) _ (before i 0)
  have lowY : M.mem y.val (late 0).val :=
    sharp_devlin_value_below_l (H := coordinate) Z ext native b emptyL head head early late
      hh hh he hl ih ih ie il before headLate t vx vy low
  have ox := (ordH _ (he 0)).mem low
  have oy := (ordH _ (hl 0)).mem lowY
  obtain_dep ⟨blocks⟩ := sharp_devlin_blocks_l (hn := hn) Z hw reg wθ sub en.1.1 inc r n
  obtain_dep ⟨G, fn, value, rows, termVal⟩ := blocks.term_value_graph_l Z src tr bc hw reg wθ en.1.1 t
  have below (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) θ) : M.mem (value i).val (blocks.tail i 0).val :=
    sharp_devlin_value_below_l (H := coordinate) Z ext native b emptyL head blocks.head early (blocks.tail i)
      hh blocks.head_mem he (blocks.tail_mem i) ih blocks.head_order ie (blocks.tail_order i)
      before (fun p j => blocks.before p i j) t vx (termVal i) low
  have ord (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) θ) : M.IsOrdinal (value i).val := (ordH _ (blocks.tail_mem i 0)).mem (below i)
  let original : Fin 2 → Fin (n + 1) → ((rt_model_l C hn)).Domain := sharp_devlin_pair_m early late
  have origIn : ∀ i j, M.mem (original i j).val H := Fin.cases he (fun _ => hl)
  have origInc : ∀ i j l, j < l → M.mem (original i j).val (original i l).val :=
    Fin.cases ie (fun _ => il)
  have origPre : ∀ i j l, M.mem (head i).val (original j l).val :=
    fun i => Fin.cases (before i) (fun _ => headLate i)
  have origSep : ∀ i j, i < j → ∀ l m, M.mem (original i l).val (original j m).val :=
    sharp_devlin_pair_order_l (fun (a b : Fin (n + 1) → ((rt_model_l C hn)).Domain) =>
      ∀ l m : Fin (n + 1), M.mem (a l).val (b m).val) after
  have origVal : ∀ i, St_term_native_d (kp_pair_l (ZF.modelsKP Z)) (Fin.addCases head (original i)) b t
      (sharp_devlin_pair_m x y i) := Fin.cases vx (fun _ => vy)
  have compare (i j : (fun a : M.Domain => {x : M.Domain // M.mem x a}) θ) (ij : M.mem i.val j.val) (φ : Formula 1 2) (closed : φ.FreeClosed) :
      Formula.satisfies (⟨sharp_devlin_pair_m x y, fun _ => b⟩ : Env ((rt_model_l C hn)) 2) φ ↔
        Formula.satisfies (⟨sharp_devlin_pair_m (value i) (value j), fun _ => b⟩ : Env ((rt_model_l C hn)) 2) φ := by
    let q : Fin 2 → (fun a : M.Domain => {x : M.Domain // M.mem x a}) θ := sharp_devlin_pair_m i j
    let result : Fin 2 → ((rt_model_l C hn)).Domain := sharp_devlin_pair_m (value i) (value j)
    have bind : value ∘ q = result := funext (Fin.cases rfl (fun _ => rfl))
    have two : ∀ p, St_term_native_d (kp_pair_l (ZF.modelsKP Z)) (Fin.addCases blocks.head (blocks.tail (q p))) b t (result p) :=
      fun p => congrFun bind p ▸ termVal (q p)
    exact sharp_devlin_compare_blocks_l (H := coordinate) ext native b emptyL head blocks.head original (blocks.tail ∘ q)
      hh blocks.head_mem origIn (fun p => blocks.tail_mem (q p)) ih blocks.head_order
      origInc (fun p => blocks.tail_order (q p)) origPre (fun p j => blocks.before p (q j))
      origSep (fun a b ab => blocks.separated (q a) (q b)
        (sharp_devlin_pair_order_l (fun a b : (fun a : M.Domain => {x : M.Domain // M.mem x a}) θ => M.mem a.val b.val) ij a b ab))
      t (sharp_devlin_pair_m x y) result origVal two φ closed b
  obtain_dep ⟨A, range⟩ := ZF.exists_range_of_setFunction Z (kp_pair_l (ZF.modelsKP Z)) fn.1 fn.2.1
  have image (a : M.Domain) : M.mem a A ↔ ∃ i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) θ, (value i).val = a := by
    constructor
    · intro ha
      obtain_dep ⟨i, edge⟩ := (range a).mp ha
      let j : (fun a : M.Domain => {x : M.Domain // M.mem x a}) θ := ⟨i, fn.input_mem_of_pairMember edge⟩
      exact ⟨j, fn.1.2 j.val _ _ (rows j) edge⟩
    · rintro ⟨i, rfl⟩
      exact (range _).mpr ⟨i.val, rows i⟩
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) ox oy with eq | up | down
  · exact (Subtype.ext eq : x = y).symm ▸ vy
  · have strict (i j : (fun a : M.Domain => {x : M.Domain // M.mem x a}) θ) (ij : M.mem i.val j.val) : M.mem (value i).val (value j).val :=
      (compare i j ij (.mem (.bound 0) (.bound 1)) ⟨rfl, rfl⟩).mp up
    have out (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) θ) a (edge : Rd_entry_d i.val a G) : a = (value i).val :=
      fn.1.2 i.val _ _ edge (rows i)
    have subA : M.MemberSubset A C := by
      intro a ha
      obtain_dep ⟨i, rfl⟩ := (image a).mp ha
      exact (value i).property
    have func : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G θ A :=
      ⟨fn.1, fn.2.1, fun i hi => ⟨(value ⟨i, hi⟩).val,
        (image _).mpr ⟨⟨i, hi⟩, rfl⟩, rows ⟨i, hi⟩⟩⟩
    let oθ := reg.isCardinal.1
    have inO (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) θ) : M.IsOrdinal i.val := oθ.mem i.property
    have grows : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) G θ := by
      refine ⟨⟨⟨oθ, fn.1, fn.2.1⟩, ?_⟩, ?_⟩
      · intro i hi a edge
        exact (out ⟨i, hi⟩ a edge).symm ▸ ord ⟨i, hi⟩
      · intro i hi j hj ij a a' left right
        exact (out ⟨i, hi⟩ a left).symm ▸ (out ⟨j, hj⟩ a' right).symm ▸ strict ⟨i, hi⟩ ⟨j, hj⟩ ij
    have injective {i j a : M.Domain} (left : Rd_entry_d i a G) (right : Rd_entry_d j a G) : i = j := by
      have hi := fn.input_mem_of_pairMember left
      have hj := fn.input_mem_of_pairMember right
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (oθ.mem hi) (oθ.mem hj) with same | before | after
      · exact same
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) a (grows.2 i hi j hj before a a left right)).elim
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) a (grows.2 j hj i hi after a a right left)).elim
    have bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) G θ A :=
      ⟨⟨func, fun i j a left right => injective left right⟩,
        fun a ha => by
          obtain_dep ⟨i, edge⟩ := (range a).mp ha
          exact ⟨i, fn.input_mem_of_pairMember edge, edge⟩⟩
    have lift (m : Nat) (a : Fin m → ((rt_model_l C hn)).Domain) (ha : ∀ i, M.mem (a i).val A)
        (ia : ∀ i j, i < j → M.mem (a i).val (a j).val) :
        ∃ p : Fin m → (fun a : M.Domain => {x : M.Domain // M.mem x a}) θ, (∀ i, value (p i) = a i) ∧ ∀ i j, i < j → M.mem (p i).val (p j).val := by
      obtain_dep ⟨p, repr⟩ := wt_collect_l (fun i => (image (a i).val).mp (ha i))
      refine ⟨p, fun i => Subtype.ext (repr i), ?_⟩
      intro i j ij
      have aij : M.mem (value (p i)).val (value (p j)).val :=
        (repr i).symm ▸ (repr j).symm ▸ ia i j ij
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (inO (p i)) (inO (p j)) with same | smaller | larger
      · have eq : p i = p j := Subtype.ext same
        exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ (eq ▸ aij)).elim
      · exact smaller
      · have aji := strict (p j) (p i) larger
        exact (KP.mem_irrefl_d (ZF.modelsKP Z) (value (p i)).val
          ((ord (p i)).transitive _ aji _ aij)).elim
    have newNative : SharpTupleIndiscernible_d (fun a : ((rt_model_l C hn)).Domain => M.mem a.val A) := by
      intro m a a' ha ha' ia ia' φ closed z'
      obtain_dep ⟨p, hp, ip⟩ := lift m a ha ia
      obtain_dep ⟨q, hq, iq⟩ := lift m a' ha' ia'
      have terms := sharp_devlin_compare_blocks_l (H := coordinate) ext native b emptyL blocks.head blocks.head
        (blocks.tail ∘ p) (blocks.tail ∘ q) blocks.head_mem blocks.head_mem
        (fun i => blocks.tail_mem (p i)) (fun i => blocks.tail_mem (q i))
        blocks.head_order blocks.head_order (fun i => blocks.tail_order (p i)) (fun i => blocks.tail_order (q i))
        (fun i j => blocks.before i (p j)) (fun i j => blocks.before i (q j))
        (fun i j ij => blocks.separated (p i) (p j) (ip i j ij))
        (fun i j ij => blocks.separated (q i) (q j) (iq i j ij)) t (value ∘ p) (value ∘ q)
        (fun i => termVal (p i)) (fun i => termVal (q i)) φ closed z'
      exact (Formula.closed_env_l φ closed (funext hp)).symm.trans
        (terms.trans (Formula.closed_env_l φ closed (funext hq)))
    have newInd := sharp_devlin_indiscernible_internal_l (hn := hn) Z hw standard tr src bc empty subA newNative
    have smaller : M.mem (value ⟨ω, wθ⟩).val z :=
      (blocks.omega_row_l Z hw wθ en.1.1 minRow) ▸ below ⟨ω, wθ⟩
    exact (least _ smaller ⟨A, G, subA, bij, grows, newInd, rows ⟨ω, wθ⟩⟩).elim
  · have decreasing (i j : (fun a : M.Domain => {x : M.Domain // M.mem x a}) θ) (ij : M.mem i.val j.val) : M.mem (value j).val (value i).val :=
      (compare i j ij (.mem (.bound 1) (.bound 0)) ⟨rfl, rfl⟩).mp down
    obtain_dep ⟨a, aA, min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
      ⟨(value ⟨ω, wθ⟩).val, (image _).mpr ⟨⟨ω, wθ⟩, rfl⟩⟩
    obtain_dep ⟨i, ia⟩ := (image a).mp aA
    obtain_dep ⟨j, jθ, ij⟩ := reg.isLimitOrdinal.2.2 i.val i.property
    let l : (fun a : M.Domain => {x : M.Domain // M.mem x a}) θ := ⟨j, jθ⟩
    exact (min (value l).val ((image _).mpr ⟨l, rfl⟩) (ia ▸ decreasing i l ij)).elim

end YesMetaZFC.SetTheory.InnerModel
