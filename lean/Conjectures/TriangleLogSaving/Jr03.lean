import Conjectures.TriangleLogSaving.Je02

namespace JR03
open Finset TLS02
open Puncture (I equation independent)
open scoped Classical

private def tape : ℕ := 45947228761052739407608814774676537985658173843858441454939749575627361986718913911079615108504903486005917725715479679306592206387945052596794149018154867759116081559122142121852767939743082874150243755948991733987197589614795817798715104688473212844174093928598077764803791902103717654338503146228261708754869610114453421106651461317328817752816449531096488807147654527509510906712012909562178360280662093210970931253618669761964307785747042899906134978176235364550088292064369718858957714207887160389309907398888855527568538981165502207105262253730914031506070653354154651840814457348655601986668812601654759867484691971807323288506727767144280879796929700535009503212107773367676962512207793637346589455603166677337083964802047541805848355553534370046730835736375487916228109058267430164828448507490882602741053704813544086036678242813352186943488432272329927495452671067552290804133834298091294028089970619368939702258684041413264025570385181407961063952885420168899063876456323406988487322764201853058991463539637020724019382989590426672332759053003035447446995073636094896483019128335813042535845530205028188036632745810784479642159522274317457046905990712295038200443001360198746219132751454778509205908087104606584712482086207350536839893162077249039800580396405238914194377391183517772437958570611940064673812174342698048855681185582038238699909094158986061965183648457222114747431079552426953693589121003570355849318303620887684511594158440473245137993973796860133272072262538980742108685812387769004299360450682137619207231654529906613459189701795022787774417671676082572674620043919491297611011409505842583080920303923234351129121333912871920135108520922690757666139089546765936529337508901005991529536148448540895036606940194902034879285555643839699508636865480691998740758088899694511570865743517411424599859227985709022991167094648481492030586476854316558996858403703075478822473203667567560031816650877970166276260927248515912378570984592775558307087768046650198708334202591851524035237412967867127307432983978552932389024112199709845142906473214936124996579420824588211209774088251846900638005303089427507582428623186836775722534758080256522629653815610844433770836156159255015586856196893527491425177930520084835388190361099778197171034512459003505376930948185262834729014065513453222773592984285844856603248778240271876680668640907458604801493843724596161647781518475420016133080279723797698755002567544894985627586680024517144924781255874617388897293

private def row (i : ℕ) : Finset ℕ :=
  D.filter fun x => ∃ j ∈ range 6, tape / 2^(8*(6*x+j)) % 256 = i+1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 300000000 in
private theorem row_check : ∀ i : Fin 175, row i = R i := by
  decide +kernel

private theorem size_check : ∀ i : Fin 175, (R i).card ≤ 24 := by
  decide +kernel

private theorem gap_check : ∀ i : Fin 175, 29 ≤ i.val →
    12 ≤ (R (label i) \ R i).card := by
  decide +kernel

private theorem dCard : D.card = 171 := by simp [TLS02.D]
private theorem iCard : I.card = 175 := by simp [Puncture.I]

private theorem full_large {e : ℕ} (he : e ∈ I) (m d : ℕ → ℝ)
    (hm : ∀ x ∈ D, 0 ≤ m x) (large : 159 < (live m).card)
    (hd : ∀ i ∈ I, i ≠ e → score m i ≠ 0 → score d i = 0) :
    ∀ x ∈ D, d x = 0 := by
  let A := active e d
  have aI : A ⊆ I := act_in e d
  have bal : ∀ i ∈ A, Half m (R i) := by
    intro i hi
    have hmem := mem_filter.mp hi
    have hz : score m i = 0 := by
      by_contra h
      exact hmem.2 (hd i (aI hi) (mem_erase.mp hmem.1).1 h)
    unfold Half
    unfold score at hz
    linarith
  have scene : Scene e m (fun _ => 0) := by
    refine ⟨hm, ?_, by omega, ?_⟩
    · simp [diff]
    · intro i hi
      simp [active, score] at hi
  have touchAll : ∀ i ∈ A, ∀ j ∈ A, touch i j := by
    intro i hi j hj dis
    have h := card_le_card (TLS02.full scene (inside i) (inside j) (bal i hi) (bal j hj) dis)
    have hsize := card_union_le (R i) (R j)
    have hi' : (R i).card ≤ 24 := size_check ⟨i, mem_range.mp (aI hi)⟩
    have hj' : (R j).card ≤ 24 := size_check ⟨j, mem_range.mp (aI hj)⟩
    have hs : (live m).card ≤ 48 := h.trans (hsize.trans (add_le_add hi' hj'))
    exact (not_le.mpr large) (hs.trans (by decide))
  have notNested : ∀ i ∈ A, 29 ≤ i → label i ∉ A := by
    intro i hi hic hp
    have eq : ∑ x ∈ R i, m x = ∑ x ∈ R (label i), m x := by
      have h1 := bal i hi
      have h2 := bal (label i) hp
      unfold Half at h1 h2
      linarith
    have dis : Disjoint (live m) (R (label i) \ R i) := by
      rw [disjoint_left]
      intro x hx hgap
      have h := mem_sdiff.mp hgap
      exact h.2 (vanish scene (fun _ h => par h) (inside _) eq hx h.1)
    have hu : live m ∪ (R (label i) \ R i) ⊆ D :=
      union_subset (pos_in m) ((sdiff_subset).trans (inside _))
    have hc := card_le_card hu
    rw [card_union_of_disjoint dis] at hc
    have hg : 12 ≤ (R (label i) \ R i).card :=
      gap_check ⟨i, mem_range.mp (aI hi)⟩ hic
    have hBound : (live m).card + 12 ≤ 171 :=
      (Nat.add_le_add_left hg _).trans (hc.trans_eq dCard)
    omega
  have fam : Family A := by
    refine ⟨aI, touchAll, ?_⟩
    intro i hi j hj eq
    by_cases h1 : 29 ≤ i
    · by_cases h2 : 29 ≤ j
      · exact sibling (aI hi) (aI hj) (touchAll i hi j hj) eq h1 h2
      · have h : label j = j := Nat.mod_eq_of_lt (by omega)
        exact (notNested i hi h1 (by rw [eq,h]; exact hj)).elim
    · by_cases h2 : 29 ≤ j
      · have h : label i = i := Nat.mod_eq_of_lt (by omega)
        exact (notNested j hj h2 (by rw [← eq,h]; exact hi)).elim
      · simpa [label, Nat.mod_eq_of_lt (show i < 29 by omega),
          Nat.mod_eq_of_lt (show j < 29 by omega)] using eq
  obtain ⟨W, hw, fw, cw⟩ := fam.fill
  obtain ⟨i, hi, j, hj, k, hk, ij, jk, eq⟩ := fw.triangle cw
  obtain ⟨r, hr, hout, only⟩ := outside (show W.card ≤ 6 by omega) he
  have off (a : ℕ) (ha : a ∈ I) (hwa : a ∉ W) (hra : a ≠ r) :
      score d a = 0 := by
    by_contra hn
    exact hwa (hw (mem_filter.mpr ⟨mem_erase.mpr ⟨only a ha hwa hra, ha⟩, hn⟩))
  have rb : r ∉ bundle i false ∪ bundle j false ∪ bundle k false := by
    simpa [bundle, eq, or_assoc, or_left_comm, or_comm] using hout
  have rank := nonsing (fw.rows hi) (fw.rows hj) (fw.rows hk) ij jk
    (fw.hits _ hi _ hj) (fw.hits _ hi _ hk) (fw.hits _ hj _ hk)
    (by simp : false = true → 29 ≤ i) (by simp : false = true → 29 ≤ j)
    (by simp : false = true → 29 ≤ k) hr rb
  have hneij : i ≠ j := fun h => ij.ne (congrArg label h)
  have hneik : i ≠ k := fun h => (ij.trans jk).ne (congrArg label h)
  have hnejk : j ≠ k := fun h => jk.ne (congrArg label h)
  have annih : equation (bv i false) (bv j false) (bv k false) (vec r)
      (score d i) (score d j) (score d k) (score d r) := by
    intro l
    have sub : insert r W ⊆ I := insert_subset hr fw.rows
    have hsum : ∑ a ∈ insert r W, (vec a l : ℝ) * score d a = 0 := by
      rw [sum_subset sub (by
        intro a ha han
        rw [off a ha (fun h => han (mem_insert_of_mem h))
          (fun h => han (mem_insert.mpr (Or.inl h))), mul_zero])]
      exact annihilate d l
    rw [sum_insert hout, eq] at hsum
    simp only [sum_insert, mem_insert, mem_singleton, hneij, hneik, hnejk,
      or_self, not_false_eq_true, sum_singleton] at hsum
    simp only [bv, Bool.false_eq_true, if_false]
    linarith only [hsum]
  obtain ⟨hz1, hz2, hz3, hzr⟩ := independent rank annih
  apply from_zero d
  intro a ha
  by_cases h : a ∈ W
  · rw [eq] at h
    simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl
    · exact hz1
    · exact hz2
    · exact hz3
  rcases eq_or_ne a r with rfl | h'
  · exact hzr
  · exact off a ha h h'

private def w1 (x : ℕ) : ℕ :=
  if x ∈ ({36,40,42,59,74,83,92,101,119,122,154,160} : Finset ℕ) then 0
  else 1 + (if x = 24 then 140 else if x = 66 then 137 else if x = 90 then 128 else 0)

private def w2 (x : ℕ) : ℕ :=
  if x ∈ ({4,38,45,57,58,87,110,115,123,132,148,168} : Finset ℕ) then 0
  else 1 + (if x = 34 then 139 else if x = 75 then 139 else if x = 92 then 129 else 0)

private def B1 : Finset ℕ := {10,97,0,2}
private def B2 : Finset ℕ := {16,103,6,8}

set_option maxRecDepth 32768 in
private theorem weights1 : (D.filter fun x => 0 < w1 x).card = 159 ∧
    ∀ i ∈ B1, 2 * (∑ x ∈ R i, w1 x) = ∑ x ∈ D, w1 x := by
  decide +kernel

set_option maxRecDepth 32768 in
private theorem weights2 : (D.filter fun x => 0 < w2 x).card = 159 ∧
    ∀ i ∈ B2, 2 * (∑ x ∈ R i, w2 x) = ∑ x ∈ D, w2 x := by
  decide +kernel

private theorem thin (K : Finset (Finset ℕ)) (hK : K.card < D.card) :
    ¬ (∀ d : ℕ → ℝ, (∀ U ∈ K,
      (∑ x ∈ D, if x ∈ U then -d x else d x) = 0) → ∀ x ∈ D, d x = 0) := by
  intro full
  let L : (↥D → ℝ) →ₗ[ℝ] (↥K → ℝ) :=
    { toFun := fun d U => ∑ x : ↥D, (if x.val ∈ U.val then (-1 : ℝ) else 1) * d x
      map_add' := by
        intro a b
        ext U
        simp [mul_add, sum_add_distrib]
      map_smul' := by
        intro c d
        funext U
        change (∑ x : ↥D, (if x.val ∈ U.val then (-1 : ℝ) else 1) * (c * d x)) =
          c * ∑ x : ↥D, (if x.val ∈ U.val then (-1 : ℝ) else 1) * d x
        rw [mul_sum]
        apply sum_congr rfl
        intro x _
        ring }
  have inj : Function.Injective L := by
    intro a b h
    let d (x : ℕ) : ℝ := if hx : x ∈ D then a ⟨x,hx⟩ - b ⟨x,hx⟩ else 0
    have hz := full d (by
      intro U hU
      have he := congrFun h (⟨U,hU⟩ : ↥K)
      change (∑ x : ↥D, (if x.val ∈ U then (-1 : ℝ) else 1) * a x) =
        ∑ x : ↥D, (if x.val ∈ U then (-1 : ℝ) else 1) * b x at he
      rw [← Finset.sum_coe_sort]
      have hh : (∑ x : ↥D, (if x.val ∈ U then (-1 : ℝ) else 1) * (a x - b x)) = 0 := by
        simp_rw [mul_sub]
        rw [sum_sub_distrib, he, sub_self]
      convert hh using 1
      apply sum_congr rfl
      intro x _
      simp [d, x.property])
    funext x
    exact sub_eq_zero.mp (by simpa [d,x.property] using hz x.val x.property)
  have le := LinearMap.finrank_le_finrank_of_injective inj
  exact (not_le.mpr hK) (by simpa [Module.finrank_fintype_fun_eq_card] using le)

private theorem thin_after {e : ℕ} (he : e ∈ I) (B : Finset ℕ) (hB : B ⊆ I)
    (heB : e ∉ B) (bc : B.card = 4) (w : ℕ → ℝ)
    (hw : ∀ i ∈ B, score w i = 0) :
    let K := (((I.image R).erase (R e)).filter fun U =>
      (∑ x ∈ D, if x ∈ U then -w x else w x) ≠ 0)
    ¬ (∀ d : ℕ → ℝ, (∀ U ∈ K,
      (∑ x ∈ D, if x ∈ U then -d x else d x) = 0) → ∀ x ∈ D, d x = 0) := by
  intro K
  apply thin
  have sub : K ⊆ (I \ insert e B).image R := by
    intro U hU
    obtain ⟨hu, hne⟩ := mem_filter.mp hU
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_erase.mp hu).2
    refine mem_image.mpr ⟨i,mem_sdiff.mpr ⟨hi,?_⟩,rfl⟩
    intro hai
    rcases mem_insert.mp hai with rfl | hb
    · exact (mem_erase.mp hu).1 rfl
    · exact hne ((readout w i).trans (hw i hb))
  have lc := (card_le_card sub).trans (card_image_le : ((I \ insert e B).image R).card ≤ _)
  rw [card_sdiff_of_subset (insert_subset he hB), card_insert_of_notMem heB, bc] at lc
  rw [iCard] at lc
  rw [dCard]
  omega

end JR03


theorem Conjectures.TriangleLogSaving.Jr03 : (open scoped Classical in
let full := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ d : ℕ → ℝ, (∀ U ∈ H,
    (∑ x ∈ D, if x ∈ U then -d x else d x) = 0) → ∀ x ∈ D, d x = 0
let D := Finset.range 171
let I := Finset.range 175
let tape : ℕ := 45947228761052739407608814774676537985658173843858441454939749575627361986718913911079615108504903486005917725715479679306592206387945052596794149018154867759116081559122142121852767939743082874150243755948991733987197589614795817798715104688473212844174093928598077764803791902103717654338503146228261708754869610114453421106651461317328817752816449531096488807147654527509510906712012909562178360280662093210970931253618669761964307785747042899906134978176235364550088292064369718858957714207887160389309907398888855527568538981165502207105262253730914031506070653354154651840814457348655601986668812601654759867484691971807323288506727767144280879796929700535009503212107773367676962512207793637346589455603166677337083964802047541805848355553534370046730835736375487916228109058267430164828448507490882602741053704813544086036678242813352186943488432272329927495452671067552290804133834298091294028089970619368939702258684041413264025570385181407961063952885420168899063876456323406988487322764201853058991463539637020724019382989590426672332759053003035447446995073636094896483019128335813042535845530205028188036632745810784479642159522274317457046905990712295038200443001360198746219132751454778509205908087104606584712482086207350536839893162077249039800580396405238914194377391183517772437958570611940064673812174342698048855681185582038238699909094158986061965183648457222114747431079552426953693589121003570355849318303620887684511594158440473245137993973796860133272072262538980742108685812387769004299360450682137619207231654529906613459189701795022787774417671676082572674620043919491297611011409505842583080920303923234351129121333912871920135108520922690757666139089546765936529337508901005991529536148448540895036606940194902034879285555643839699508636865480691998740758088899694511570865743517411424599859227985709022991167094648481492030586476854316558996858403703075478822473203667567560031816650877970166276260927248515912378570984592775558307087768046650198708334202591851524035237412967867127307432983978552932389024112199709845142906473214936124996579420824588211209774088251846900638005303089427507582428623186836775722534758080256522629653815610844433770836156159255015586856196893527491425177930520084835388190361099778197171034512459003505376930948185262834729014065513453222773592984285844856603248778240271876680668640907458604801493843724596161647781518475420016133080279723797698755002567544894985627586680024517144924781255874617388897293
let row := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let H := I.image row
let fails := fun (e : ℕ) (m : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ m x) ∧
  ¬ full D ((H.erase (row e)).filter fun U =>
    (∑ x ∈ D, if x ∈ U then -m x else m x) ≠ 0)
∀ e ∈ I, (∀ m, fails e m → (D.filter fun x => 0 < m x).card ≤ 159) ∧
  ∃ m, fails e m ∧ (D.filter fun x => 0 < m x).card = 159) := by

  intro full D I tape row H fails e he
  have he' : e ∈ Puncture.I := he
  have roweq (i : ℕ) (hi : i ∈ Puncture.I) : row i = TLS02.R i :=
    JR03.row_check ⟨i, Finset.mem_range.mp hi⟩
  have eEq : row e = TLS02.R e := roweq e he'
  have HEq : H = Puncture.I.image TLS02.R := by
    apply Finset.image_congr
    exact roweq
  constructor
  · intro m hm
    by_contra! hl
    apply hm.2
    intro d hd
    apply JR03.full_large he' m d hm.1 hl
    intro i hi hiE hiM
    rw [← TLS02.readout]
    apply hd (TLS02.R i)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_erase.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [eEq]
      exact fun h => hiE (TLS02.distinct hi he' h)
    · rw [HEq]
      exact Finset.mem_image_of_mem TLS02.R hi
    · change (∑ x ∈ TLS02.D, if x ∈ TLS02.R i then -m x else m x) ≠ 0
      rwa [TLS02.readout]
  · have aux (B : Finset ℕ) (w : ℕ → ℕ)
        (hb : B ⊆ Puncture.I) (en : e ∉ B) (bc : B.card = 4)
        (wc : (TLS02.D.filter fun x => 0 < w x).card = 159)
        (wz : ∀ i ∈ B, 2 * (∑ x ∈ TLS02.R i, w x) = ∑ x ∈ TLS02.D, w x) :
        ∃ m, fails e m ∧ (D.filter fun x => 0 < m x).card = 159 := by
      let m (x : ℕ) : ℝ := w x
      have zs : ∀ i ∈ B, TLS02.score m i = 0 := by
        intro i hi
        unfold TLS02.score
        dsimp only [m]
        exact sub_eq_zero.mpr (by exact_mod_cast (wz i hi).symm)
      refine ⟨m, ⟨fun x _ => Nat.cast_nonneg _, ?_⟩, ?_⟩
      · change ¬ full D ((H.erase (row e)).filter _)
        rw [HEq, eEq]
        exact JR03.thin_after he' B hb en bc m zs
      · change (TLS02.D.filter fun x => 0 < (w x : ℝ)).card = 159
        simpa only [Nat.cast_pos] using wc
    by_cases hb : e ∈ JR03.B1
    · have hn : e ∉ JR03.B2 :=
        Finset.disjoint_left.mp (by decide : Disjoint JR03.B1 JR03.B2) hb
      exact aux JR03.B2 JR03.w2 (by decide) hn (by decide)
        JR03.weights2.1 JR03.weights2.2
    · exact aux JR03.B1 JR03.w1 (by decide) hb (by decide)
        JR03.weights1.1 JR03.weights1.2
