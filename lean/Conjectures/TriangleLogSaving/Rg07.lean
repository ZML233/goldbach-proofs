import Mathlib
import Conjectures.TriangleLogSaving.Rg07.Gf2Proofs

theorem Conjectures.TriangleLogSaving.Rg07 : (open scoped Classical in
let D := Finset.range 171
let I := Finset.range 175
let tape : ℕ := 49015477768323113037693431032479005366124546488577395532876866348182464089039892595634842680280456982072754497318181909695750610079724134915354948163829532967745915050510842869726299290518533365589265300354211524454307310412393239900248180570514643611325489151810015883347030248500034381248294938729835242182588619059866131673238148097360387487502582612979532269689901445553443169542043022117901614751132132493125466845788887399511230601498184568777859750881213485856592474608501633625485228719414083440115436977579640326321494625918691237169599324710576970910273521141340719057952938950464220245381880281372963860378160127726537233278582462540746316742927158572723518895096552697698984448066712353835570223812906106062401658168667651565629802856289892297391463259252623660759903182556905994707792936486988670832773634536161387453685001641152430103220422584823323835646471361720555687579504353550339075486133416757658620240375444484998672181844816852006535340410213566680241949239509245611734664268804348213037404343543608399288780454690908191090478877558691537310894578288322389629697322243650589806613317417973143064925650735492051539679600300794962469745327021774626811428159978185390114648459989788486820435941566497625308872478569682427091985066199677960102444587830029526078755607871530787912864607162261788417906511078240990695986085596530032454461470994939990341044326548568896570608142867752363420406829903970240591044075051346174843115465880682404773750068125368960442384644740859679148278712220428463100108288505912877638696183018802098807696087702665099015325252587936763943299265989261828902417865471654713757508097605319340369557186426926340798012753801217482442877619322060201653753693832117947791150334842098355765649714171829024854305798083270641584542310395878760834410419945150637587394844646880894047082852649309727143174382492571785119220380713959502828353128239718735327009650928234998024649936136929244103171122988291859233181782788264192205528232027057343713599704862892659284270616566606125773745061690379077536847411315944883050841975432960169159053083159265780186872858672333772838893116820206622452277340912123097444027017050301849502579282981455506842345988563828517157844327641633394527283868732259092863458705405299932015267924257618168771517283272238507048051425968028986654822073627321269687984833499359813993254954245647387169886618913776851544176151971009382634108601265498827568863319676399621559986596268710162343725661022325307084552
let row := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let rows := fun N : ℕ => (Finset.range N).filter fun q =>
  N < 2*q ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (N-q) ∧ Odd (N-q)
let nonres := fun q p : ℕ => ¬ ∃ x : ℕ, x < q ∧ (x*x) % q = p % q
let bit := fun q j : ℕ => if nonres q (Nat.nth Nat.Prime j) then (1:ℕ) else 0
let Q := rows 16814
let cut := fun V : Finset ℕ => Q.filter fun q => Odd (∑ j ∈ V, bit q j)
let bij := fun f : ℕ → ℕ => D.image f = Q ∧ Set.InjOn f (↑D : Set ℕ)
let matchRow := fun (f : ℕ → ℕ) (i : ℕ) (V : Finset ℕ) =>
  cut V = (row i).image f ∨ cut V = Q \ (row i).image f
let masks := (Finset.range 169).powerset
let valid := fun (f : ℕ → ℕ) (m : ℕ → Finset ℕ) => bij f ∧
  (∀ i ∈ I, m i ∈ masks ∧ matchRow f i (m i)) ∧ (I.image m).card = 175
let total := fun m : ℕ → Finset ℕ => ∑ i ∈ I, (m i).card
let cap := fun (m : ℕ → Finset ℕ) (b : ℕ) => ∀ i ∈ I, (m i).card ≤ b
let R := (Finset.range 169).filter fun j =>
  ∃ V ∈ masks, j ∈ V ∧ (cut V = ∅ ∨ cut V = Q)
R.card = 87 ∧ ∃ f, bij f ∧ ∀ j ∈ R, ∃ m, valid f m ∧
  (∀ i ∈ I, j ∉ m i) ∧ cap m 94 ∧ total m ≤ 13942) := by
  open Conjectures.TriangleLogSaving.Rg07Aux in
  intro D I tape row rows nonres bit Q cut bij matchRow masks valid total cap R
  classical
  have : Std.Commutative (fun x1 x2 : ℕ => x1 ||| x2) := ⟨Nat.or_comm⟩
  have : Std.Associative (fun x1 x2 : ℕ => x1 ||| x2) := ⟨Nat.or_assoc⟩
  let toBits : Finset ℕ → ℕ := fun S => S.fold (· ||| ·) 0 (fun i => 2 ^ i)
  let bitsToSet : ℕ → ℕ → Finset ℕ := fun n v => (Finset.range n).filter fun i => v.testBit i
  have toBits_empty : toBits ∅ = 0 := by simp [toBits]
  have toBits_insert : ∀ x S, x ∉ S → toBits (insert x S) = 2 ^ x ||| toBits S := by
    intro x S hx
    show (insert x S).fold (· ||| ·) 0 (fun i => 2 ^ i) = 2 ^ x ||| toBits S
    rw [Finset.fold_insert hx]
  have testBit_toBits : ∀ (S : Finset ℕ) (i : ℕ), (toBits S).testBit i = decide (i ∈ S) := by
    intro S
    induction S using Finset.induction with
    | empty => intro i; simp [toBits_empty]
    | insert x S hx ih =>
      intro i
      rw [toBits_insert x S hx, Nat.testBit_or, Nat.testBit_two_pow, ih]
      by_cases hix : i = x
      · subst hix; simp
      · simp [hix, Ne.symm hix]
  have toBits_lt : ∀ {n : ℕ} {S : Finset ℕ}, S ⊆ Finset.range n → toBits S < 2 ^ n := by
    intro n S hS
    induction S using Finset.induction with
    | empty => simp [toBits_empty]
    | insert x S hx ih =>
      rw [toBits_insert x S hx]
      have hxlt : x < n := Finset.mem_range.mp (hS (Finset.mem_insert_self x S))
      exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) hxlt)
        (ih (Finset.Subset.trans (Finset.subset_insert x S) hS))
  have bitsToSet_sub : ∀ n v, bitsToSet n v ⊆ Finset.range n := fun n v => Finset.filter_subset _ _
  have toBits_bitsToSet : ∀ {n v : ℕ}, v < 2 ^ n → toBits (bitsToSet n v) = v := by
    intro n v hv
    apply eq_of_testBit_eq_lt (toBits_lt (bitsToSet_sub n v)) hv
    intro i hi; rw [testBit_toBits]; simp [bitsToSet, hi]
  have bitsToSet_toBits : ∀ {n : ℕ} {S : Finset ℕ}, S ⊆ Finset.range n → bitsToSet n (toBits S) = S := by
    intro n S hS
    ext i; simp only [bitsToSet, Finset.mem_filter, Finset.mem_range, testBit_toBits, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hi => ⟨Finset.mem_range.mp (hS hi), hi⟩⟩
  have bitsToSet_inj : ∀ {n a b : ℕ}, a < 2 ^ n → b < 2 ^ n → bitsToSet n a = bitsToSet n b → a = b := by
    intro n a b ha hb h; rw [← toBits_bitsToSet ha, ← toBits_bitsToSet hb, h]
  have bitsToSet_xor_ones171 : ∀ v < 2 ^ 171,
      bitsToSet 171 (v ^^^ ones171) = Finset.range 171 \ bitsToSet 171 v := by
    intro v hv; ext i
    simp only [bitsToSet, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_range, Nat.testBit_xor]
    have h1 : ∀ hi : i < 171, ones171.testBit i = true := fun hi => by
      rw [ones171, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
    constructor
    · rintro ⟨hi, hb⟩; rw [h1 hi] at hb
      exact ⟨hi, fun ⟨_, hv1⟩ => by rw [hv1] at hb; simp at hb⟩
    · rintro ⟨hi, hnot⟩
      have hvf : v.testBit i = false := by
        cases h : v.testBit i
        · rfl
        · exact False.elim (hnot ⟨hi, h⟩)
      exact ⟨hi, by rw [h1 hi, hvf]; rfl⟩
  have card_bitsToSet_169 : ∀ v, (bitsToSet 169 v).card = popcnt169 v := fun v => (popcnt169_eq v).symm
  have and_xor_right : ∀ x y z : ℕ, (x ^^^ y) &&& z = (x &&& z) ^^^ (y &&& z) :=
    fun x y z => Nat.eq_of_testBit_eq fun i => by
      simp only [Nat.testBit_and, Nat.testBit_xor]
      cases x.testBit i <;> cases y.testBit i <;> cases z.testBit i <;> rfl
  have and_ones171 : ∀ v < 2 ^ 171, ones171 &&& v = v := fun v hv =>
    eq_of_testBit_eq_lt (Nat.lt_of_le_of_lt Nat.and_le_right hv) hv fun i hi => by
      rw [Nat.testBit_and, ones171, Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.true_and]
  have xor_cancel_right : ∀ a b : ℕ, (a ^^^ b) ^^^ b = a := fun a b => by
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have hpar_VOdd_ones : parity171 (ones171 &&& jrVOdd) = true := by
    rw [and_ones171 jrVOdd jrVOdd_lt]; unfold parity171; rw [popcnt_VOdd]; rfl
  have parity171_xorSelectRange : ∀ (L : List ℕ) (v u lo k : ℕ),
      (∀ t < k, parity171 (L.getD (lo + t) 0 &&& u) = false) →
      parity171 (xorSelectRange L v lo k &&& u) = false := by
    intro L v u lo k h
    induction k generalizing lo with
    | zero => unfold parity171; rw [xorSelectRange, Nat.zero_and, popcnt171_eq]; simp
    | succ m ih =>
      rw [xorSelectRange, and_xor_right, parity171_xor]
      have h2 := ih (lo + 1) fun t ht => by
        simpa [Nat.add_assoc, Nat.add_comm 1 t] using h (t + 1) (by omega)
      have h1 : parity171 ((if v.testBit lo then L.getD lo 0 else 0) &&& u) = false := by
        split_ifs
        · simpa using h 0 (Nat.succ_pos m)
        · unfold parity171; rw [Nat.zero_and, popcnt171_eq]; simp
      rw [h1, h2]; rfl
  have ones171_not_colSpan : ¬ ∃ v : ℕ, xorSelect169 mCols v = ones171 := by
    rintro ⟨v, hv⟩
    have h0 : parity171 (xorSelect169 mCols v &&& jrVOdd) = false := by
      rw [xorSelect169_eq]
      exact parity171_xorSelectRange mCols v jrVOdd 0 169 fun t ht => by simpa using mCols_orth_VOdd t ht
    rw [hv, hpar_VOdd_ones] at h0
    cases h0
  have parity_piv : ∀ (v pv : ℕ) (colAt : ℕ → ℕ) (m k n : ℕ)
      (hcol_lt : ∀ t < m, colAt t < n)
      (hvanish : ∀ i < n, (∀ t < m, i ≠ colAt t) → v.testBit i = false)
      (hpv : ∀ t < m, pv.testBit (colAt t) = (k == t))
      (hk : k < m),
      ((Finset.range n).filter fun i => (v &&& pv).testBit i = true).card % 2 =
        if v.testBit (colAt k) then 1 else 0 := by
    intro v pv colAt m k n hcol_lt hvanish hpv hk
    have hfilt : (Finset.range n).filter (fun i => (v &&& pv).testBit i = true) =
        if v.testBit (colAt k) then {colAt k} else ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, Nat.testBit_and]
      by_cases hb : v.testBit (colAt k) = true
      · simp only [hb, ↓reduceIte, Finset.mem_singleton]
        constructor
        · rintro ⟨hi, hand⟩
          have hmem : ∃ t < m, i = colAt t := by
            by_contra hn; push Not at hn; rw [hvanish i hi hn] at hand; simp at hand
          obtain ⟨t, ht, rfl⟩ := hmem
          rw [hpv t ht] at hand; simp only [Bool.and_eq_true, beq_iff_eq] at hand; rw [hand.2]
        · rintro rfl; exact ⟨hcol_lt k hk, by rw [hb, hpv k hk]; simp⟩
      · simp only [hb, ↓reduceIte]
        constructor
        · rintro ⟨hi, hand⟩
          have hmem : ∃ t < m, i = colAt t := by
            by_contra hn; push Not at hn; rw [hvanish i hi hn] at hand; simp at hand
          obtain ⟨t, ht, rfl⟩ := hmem
          rw [hpv t ht] at hand; simp only [Bool.and_eq_true, beq_iff_eq] at hand
          rw [← hand.2] at hand; exact False.elim (hb hand.1)
        · simp
    rw [hfilt]; split_ifs <;> simp
  have m_transpose_parity : ∀ a b : ℕ,
      parity171 (a &&& xorSelect169 mCols b) = parity169 (b &&& xorSelect171 mRows a) := by
    intro a b
    have hcard_swap : ∀ (A B : Finset ℕ) (P : ℕ → ℕ → Bool),
        ((A.filter fun i => ((B.filter fun j => P i j).card % 2 == 1)).card) % 2 =
        ((B.filter fun j => ((A.filter fun i => P i j).card % 2 == 1)).card) % 2 := by
      intro A B P
      have h1 : ∀ S : Finset ℕ,
          (S.filter fun i => ((B.filter fun j => P i j).card % 2 == 1)).card % 2 =
          (∑ i ∈ S, (B.filter fun j => P i j).card) % 2 := by
        intro S; induction S using Finset.induction with
        | empty => simp
        | insert x S hx ih =>
          rw [Finset.filter_insert, Finset.sum_insert hx]
          rcases Nat.mod_two_eq_zero_or_one (B.filter fun j => P x j).card with hm | hm
          · have hx_f : ((B.filter fun j => P x j).card % 2 == 1) = false := by rw [hm]; rfl
            rw [if_neg (fun h => by rw [hx_f] at h; cases h), Nat.add_mod, hm, Nat.zero_add, Nat.mod_mod, ih]
          · have hx_t : ((B.filter fun j => P x j).card % 2 == 1) = true := by rw [hm]; rfl
            have hx' : x ∉ S.filter fun i => ((B.filter fun j => P i j).card % 2 == 1) :=
              fun h => hx (Finset.mem_filter.mp h).1
            rw [if_pos hx_t, Finset.card_insert_of_notMem hx', Nat.add_mod _ 1, ih, Nat.add_mod (B.filter fun j => P x j).card, hm]; omega
      have h2 : ∀ T : Finset ℕ,
          (T.filter fun j => ((A.filter fun i => P i j).card % 2 == 1)).card % 2 =
          (∑ j ∈ T, (A.filter fun i => P i j).card) % 2 := by
        intro T; induction T using Finset.induction with
        | empty => simp
        | insert y T hy ih =>
          rw [Finset.filter_insert, Finset.sum_insert hy]
          rcases Nat.mod_two_eq_zero_or_one (A.filter fun i => P i y).card with hm | hm
          · have hy_f : ((A.filter fun i => P i y).card % 2 == 1) = false := by rw [hm]; rfl
            rw [if_neg (fun h => by rw [hy_f] at h; cases h), Nat.add_mod, hm, Nat.zero_add, Nat.mod_mod, ih]
          · have hy_t : ((A.filter fun i => P i y).card % 2 == 1) = true := by rw [hm]; rfl
            have hy' : y ∉ T.filter fun j => ((A.filter fun i => P i j).card % 2 == 1) :=
              fun h => hy (Finset.mem_filter.mp h).1
            rw [if_pos hy_t, Finset.card_insert_of_notMem hy', Nat.add_mod _ 1, ih, Nat.add_mod (A.filter fun i => P i y).card, hm]; omega
      rw [h1 A, h2 B]; congr 1
      have hs1 : ∑ i ∈ A, (B.filter fun j => P i j).card = ∑ i ∈ A, ∑ j ∈ B, if P i j then 1 else 0 :=
        Finset.sum_congr rfl fun i _ => by simp [Finset.sum_boole]
      have hs2 : ∑ j ∈ B, (A.filter fun i => P i j).card = ∑ j ∈ B, ∑ i ∈ A, if P i j then 1 else 0 :=
        Finset.sum_congr rfl fun j _ => by simp [Finset.sum_boole]
      rw [hs1, hs2, Finset.sum_comm]
    unfold parity171 parity169; rw [popcnt171_eq, popcnt169_eq]
    have hl : (Finset.range 171).filter (fun i => (a &&& xorSelect169 mCols b).testBit i = true) =
        (Finset.range 171).filter (fun i =>
          (((Finset.range 169).filter fun j => a.testBit i && b.testBit j && (mCols.getD j 0).testBit i).card % 2 == 1)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Nat.testBit_and, xorSelect169_eq, testBit_xorSelectRange, Nat.zero_add]
      constructor
      · rintro ⟨hi, hb⟩; refine ⟨hi, ?_⟩; simp only [Bool.and_eq_true] at hb
        have heq : ((Finset.range 169).filter fun j => a.testBit i && b.testBit j && (mCols.getD j 0).testBit i) =
            ((Finset.range 169).filter fun j => b.testBit j && (mCols.getD j 0).testBit i) := by ext j; simp [hb.1]
        rw [heq]; exact hb.2
      · rintro ⟨hi, hb⟩; refine ⟨hi, ?_⟩
        cases ha : a.testBit i
        · exfalso
          have hempty : ((Finset.range 169).filter fun j => a.testBit i && b.testBit j && (mCols.getD j 0).testBit i) = ∅ := by ext j; simp [ha]
          rw [hempty] at hb; simp at hb
        · simp only [Bool.true_and]
          have heq : ((Finset.range 169).filter fun j => b.testBit j && (mCols.getD j 0).testBit i) =
              ((Finset.range 169).filter fun j => a.testBit i && b.testBit j && (mCols.getD j 0).testBit i) := by ext j; simp [ha]
          rw [heq]; exact hb
    have hr : (Finset.range 169).filter (fun j => (b &&& xorSelect171 mRows a).testBit j = true) =
        (Finset.range 169).filter (fun j =>
          (((Finset.range 171).filter fun i => a.testBit i && b.testBit j && (mCols.getD j 0).testBit i).card % 2 == 1)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Nat.testBit_and, xorSelect171_eq, testBit_xorSelectRange, Nat.zero_add]
      constructor
      · rintro ⟨hj, hb⟩; refine ⟨hj, ?_⟩; simp only [Bool.and_eq_true] at hb
        have heq : ((Finset.range 171).filter fun i => a.testBit i && b.testBit j && (mCols.getD j 0).testBit i) =
            ((Finset.range 171).filter fun i => a.testBit i && (mRows.getD i 0).testBit j) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_range, hb.1, Bool.and_true]
          exact ⟨fun ⟨hi, hm⟩ => ⟨hi, by rwa [← mCols_eq_mRows i j hi hj]⟩,
                 fun ⟨hi, hm⟩ => ⟨hi, by rwa [mCols_eq_mRows i j hi hj]⟩⟩
        rw [heq]; exact hb.2
      · rintro ⟨hj, hb⟩; refine ⟨hj, ?_⟩
        cases hbb : b.testBit j
        · exfalso
          have hempty : ((Finset.range 171).filter fun i => a.testBit i && b.testBit j && (mCols.getD j 0).testBit i) = ∅ := by ext i; simp [hbb]
          rw [hempty] at hb; simp at hb
        · simp only [Bool.true_and]
          have heq : ((Finset.range 171).filter fun i => a.testBit i && (mRows.getD i 0).testBit j) =
              ((Finset.range 171).filter fun i => a.testBit i && b.testBit j && (mCols.getD j 0).testBit i) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_range, hbb, Bool.and_true]
            exact ⟨fun ⟨hi, hm⟩ => ⟨hi, by rwa [mCols_eq_mRows i j hi hj]⟩,
                   fun ⟨hi, hm⟩ => ⟨hi, by rwa [← mCols_eq_mRows i j hi hj]⟩⟩
          rw [heq]; exact hb
    rw [hl, hr]
    exact congrArg (· == 1) (hcard_swap (Finset.range 171) (Finset.range 169)
      (fun i j => a.testBit i && b.testBit j && (mCols.getD j 0).testBit i))
  have rker_iff : ∀ v < 2 ^ 169, xorSelect169 mCols v = 0 ↔ v = 0 ∨ v = jrK0 := by
    intro v hv; constructor
    · intro h0
      let v' := if v.testBit 167 then v ^^^ jrK0 else v
      have hv'_lt : v' < 2 ^ 169 := by
        dsimp only [v']; split_ifs; exact Nat.xor_lt_two_pow hv jrK0_lt; exact hv
      have hv'_167 : v'.testBit 167 = false := by
        dsimp only [v']; split_ifs with h
        · rw [Nat.testBit_xor, h, jrK0_bit167]; rfl
        · simpa using h
      have hv'_zero : xorSelect169 mCols v' = 0 := by
        dsimp only [v']; split_ifs
        · rw [xorSelect169_eq, xorSelectRange_xor, ← xorSelect169_eq, ← xorSelect169_eq, h0, xorCols_K0, Nat.xor_zero]
        · exact h0
      have hv'_bit : ∀ k < 168, v'.testBit (mrcolAt k) = false := by
        intro k hk
        have hpar : parity169 (v' &&& xorSelect171 mRows (mrPivM.getD k 0)) = false := by
          rw [← m_transpose_parity, hv'_zero, Nat.and_zero]; unfold parity171; rw [popcnt171_eq]; simp
        rw [mr_piv_ok k hk] at hpar; unfold parity169 at hpar
        rw [popcnt169_eq, parity_piv v' (mrPivV.getD k 0) mrcolAt 168 k 169
          (fun t ht => by unfold mrcolAt; split_ifs <;> omega)
          (fun i hi hne => by
            have : i = 167 := by
              by_contra h167
              by_cases hlt : i < 167
              · exact hne i (by omega) (by simp [mrcolAt, hlt])
              · have : i = 168 := by omega
                subst this; exact hne 167 (by omega) (by simp [mrcolAt])
            subst this; exact hv'_167)
          (fun t ht => mr_piv_v_bits k hk t ht) hk] at hpar
        cases hb : v'.testBit (mrcolAt k)
        · rfl
        · simp [hb] at hpar
      have hv'_eq : v' = 0 := eq_of_testBit_eq_lt hv'_lt (by decide) fun j hj => by
        by_cases h167 : j = 167
        · subst h167; simpa using hv'_167
        · by_cases hlt : j < 167
          · have := hv'_bit j (by omega); simp [mrcolAt, hlt] at this; simpa using this
          · have : j = 168 := by omega
            subst this; have := hv'_bit 167 (by omega); simp [mrcolAt] at this; simpa using this
      dsimp only [v'] at hv'_eq
      split_ifs at hv'_eq
      · right; calc v = (v ^^^ jrK0) ^^^ jrK0 := (xor_cancel_right _ _).symm
          _ = 0 ^^^ jrK0 := by rw [hv'_eq]
          _ = jrK0 := Nat.zero_xor jrK0
      · left; exact hv'_eq
    · rintro (rfl | rfl)
      · rw [xorSelect169_eq, xorSelectRange_zero]
      · exact xorCols_K0
  -- Strictly increasing bijection g : D -> Q
  let g : ℕ → ℕ := fun x => qList.getD x 0
  have hg_bij : bij g := by
    constructor
    · change D.image g = rows 16814; dsimp only [rows]; rw [Q_eq]; ext q
      simp only [D, Finset.mem_image, Finset.mem_range, List.mem_toFinset]
      constructor
      · rintro ⟨x, hx, rfl⟩
        show qList.getD x 0 ∈ qList
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [qList_len]; exact hx), Option.getD_some]
        exact List.getElem_mem _
      · intro hq
        obtain ⟨x, hx, rfl⟩ := List.mem_iff_getElem.mp hq
        refine ⟨x, by rw [qList_len] at hx; exact hx, ?_⟩
        show qList.getD x 0 = qList[x]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx, Option.getD_some]
    · intro x hx y hy hxy
      have hx' : x < qList.length := by rw [qList_len]; exact Finset.mem_range.mp hx
      have hy' : y < qList.length := by rw [qList_len]; exact Finset.mem_range.mp hy
      have hgx : g x = qList[x] := by
        show qList.getD x 0 = qList[x]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx', Option.getD_some]
      have hgy : g y = qList[y] := by
        show qList.getD y 0 = qList[y]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hy', Option.getD_some]
      rw [hgx, hgy] at hxy
      exact (List.Nodup.getElem_inj_iff qList_nodup).mp hxy
  have hg_img_inj : ∀ S T : Finset ℕ, S ⊆ D → T ⊆ D → S.image g = T.image g → S = T := by
    intro S T hS hT heq; ext x; constructor
    · intro hx; have hmem : g x ∈ T.image g := by rw [← heq]; exact Finset.mem_image_of_mem g hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hmem; rwa [hg_bij.2 (hT hy) (hS hx) hyx] at hy
    · intro hx; have hmem : g x ∈ S.image g := by rw [heq]; exact Finset.mem_image_of_mem g hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hmem; rwa [hg_bij.2 (hS hy) (hT hx) hyx] at hy
  have row_eq : ∀ i < 175, row i = bitsToSet 171 (rowBits.getD i 0) := by
    have htape_eq : tape = jrTape := rfl
    intro i hi; ext x
    simp only [row, bitsToSet, Finset.mem_filter, D, htape_eq]
    exact ⟨fun ⟨hx, h⟩ => ⟨hx, (rowBits_testBit_eq_tape i x hi (Finset.mem_range.mp hx)).mpr h⟩,
           fun ⟨hx, h⟩ => ⟨hx, (rowBits_testBit_eq_tape i x hi (Finset.mem_range.mp hx)).mp h⟩⟩
  have cut_eq : ∀ V ∈ masks, cut V = (bitsToSet 171 (xorSelect169 mCols (toBits V))).image g := by
    intro V hV
    have hVsub : V ⊆ Finset.range 169 := Finset.mem_powerset.mp hV
    have hsum_eq : ∀ i < 171, ∑ j ∈ V, bit (g i) j =
        ((Finset.range 169).filter fun j => (toBits V).testBit (0 + j) && (mCols.getD (0 + j) 0).testBit i).card := by
      intro i hi'
      have hstep1 : ∑ j ∈ V, bit (g i) j = ∑ j ∈ V, (if (mCols.getD j 0).testBit i then (1 : ℕ) else 0) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : j < 169 := Finset.mem_range.mp (hVsub hj)
        change (if ¬ ∃ x : ℕ, x < g i ∧ (x * x) % g i = (Nat.nth Nat.Prime j) % g i then (1 : ℕ) else 0) =
          (if (mCols.getD j 0).testBit i then (1 : ℕ) else 0)
        rw [mCols_eq_mRows i j hi' hj']; exact legRow_all_ok i hi' j hj'
      rw [hstep1, ← Finset.sum_filter, Finset.card_eq_sum_ones]
      have hfeq : V.filter (fun j => (mCols.getD j 0).testBit i) =
          (Finset.range 169).filter (fun j => (toBits V).testBit (0 + j) && (mCols.getD (0 + j) 0).testBit i) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range, Nat.zero_add, testBit_toBits, decide_eq_true_eq, Bool.and_eq_true]
        exact ⟨fun ⟨hj, hm⟩ => ⟨Finset.mem_range.mp (hVsub hj), hj, hm⟩, fun ⟨_, hj, hm⟩ => ⟨hj, hm⟩⟩
      rw [hfeq]
    ext q; simp only [cut, Finset.mem_filter, Finset.mem_image, bitsToSet, Finset.mem_range]
    constructor
    · rintro ⟨hq, hodd⟩; rw [← hg_bij.1] at hq
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
      have hi' : i < 171 := Finset.mem_range.mp hi
      refine ⟨i, ⟨hi', ?_⟩, rfl⟩
      rw [xorSelect169_eq, testBit_xorSelectRange]
      rw [hsum_eq i hi'] at hodd; rcases hodd with ⟨k, hk⟩; simp only [beq_iff_eq]; omega
    · rintro ⟨i, ⟨hi', hbit⟩, rfl⟩
      refine ⟨by rw [← hg_bij.1]; exact Finset.mem_image_of_mem g (Finset.mem_range.mpr hi'), ?_⟩
      rw [xorSelect169_eq, testBit_xorSelectRange] at hbit
      rw [hsum_eq i hi']; simp only [beq_iff_eq] at hbit
      exact ⟨((Finset.range 169).filter fun j => (toBits V).testBit (0 + j) && (mCols.getD (0 + j) 0).testBit i).card / 2, by omega⟩
  -- 1. Prove R = bitsToSet 169 jrK0 and R.card = 87
  have hR_eq : R = bitsToSet 169 jrK0 := by
    ext j; simp only [R, bitsToSet, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hj, V, hVm, hjV, hcut⟩
      refine ⟨hj, ?_⟩
      have hMv_lt : xorSelect169 mCols (toBits V) < 2 ^ 171 := by
        rw [xorSelect169_eq]; exact xorSelectRange_lt mCols (toBits V) 0 169 171 fun t ht => mCols_lt (0 + t) (by omega)
      rcases hcut with h0 | hQ
      · rw [cut_eq V hVm] at h0
        have hbits0 : bitsToSet 171 (xorSelect169 mCols (toBits V)) = bitsToSet 171 0 := by
          apply hg_img_inj _ _ (bitsToSet_sub 171 _) (bitsToSet_sub 171 _)
          have : bitsToSet 171 0 = ∅ := by ext x; simp [bitsToSet]
          rw [this, Finset.image_empty, h0]
        have hx0 : xorSelect169 mCols (toBits V) = 0 := bitsToSet_inj hMv_lt (by decide) hbits0
        rcases (rker_iff (toBits V) (toBits_lt (Finset.mem_powerset.mp hVm))).mp hx0 with hv0 | hvK
        · exfalso; have hbit := testBit_toBits V j; rw [hv0, Nat.zero_testBit, decide_eq_true hjV] at hbit; cases hbit
        · have hbit := testBit_toBits V j; rw [hvK, decide_eq_true hjV] at hbit; exact hbit
      · exfalso
        rw [cut_eq V hVm, ← hg_bij.1] at hQ
        have hbits1 : bitsToSet 171 (xorSelect169 mCols (toBits V)) = bitsToSet 171 ones171 := by
          apply hg_img_inj _ _ (bitsToSet_sub 171 _) (bitsToSet_sub 171 _)
          have h1 : bitsToSet 171 ones171 = D := by
            ext x; simp only [bitsToSet, Finset.mem_filter, Finset.mem_range, D]
            constructor
            · exact fun h => h.1
            · intro hx; exact ⟨hx, by rw [ones171, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hx⟩
          rw [h1, hQ]
        exact ones171_not_colSpan ⟨toBits V, bitsToSet_inj hMv_lt (by unfold ones171; omega) hbits1⟩
    · rintro ⟨hj, hK⟩
      refine ⟨hj, bitsToSet 169 jrK0, Finset.mem_powerset.mpr (bitsToSet_sub 169 jrK0),
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hK⟩, Or.inl ?_⟩
      rw [cut_eq _ (Finset.mem_powerset.mpr (bitsToSet_sub 169 jrK0)), toBits_bitsToSet jrK0_lt, xorCols_K0]
      have : bitsToSet 171 0 = ∅ := by ext x; simp [bitsToSet]
      rw [this, Finset.image_empty]
  have hR_card : R.card = 87 := by rw [hR_eq, card_bitsToSet_169, popcnt_K0]
  -- 2. Construct f x := g (perm7.getD x 0)
  let σ : ℕ → ℕ := fun x => perm7.getD x 0
  let f : ℕ → ℕ := fun x => g (σ x)
  have hσ_mem : ∀ x ∈ D, σ x ∈ D := fun x hx => Finset.mem_range.mpr (perm7_lt x (Finset.mem_range.mp hx))
  have hσ_inj : Set.InjOn σ (↑D : Set ℕ) := fun x hx y hy hxy => by
    have hx' := Finset.mem_range.mp hx
    have hy' := Finset.mem_range.mp hy
    rw [← inv7_perm7 x hx', ← inv7_perm7 y hy']; exact congrArg (fun z => inv7.getD z 0) hxy
  have hf_bij : bij f := by
    constructor
    · rw [← hg_bij.1]; ext q
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨σ x, hσ_mem x hx, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        have hy' := Finset.mem_range.mp hy
        exact ⟨inv7.getD y 0, Finset.mem_range.mpr (inv7_lt y hy'), by simp only [f, σ, perm7_inv7 y hy']⟩
    · intro x hx y hy hxy
      exact hσ_inj hx hy (hg_bij.2 (hσ_mem x hx) (hσ_mem y hy) hxy)
  have hrow_f_eq : ∀ i < 175, (row i).image f = (bitsToSet 171 (permRow7.getD i 0)).image g := by
    intro i hi
    have hσ_eq : (row i).image σ = bitsToSet 171 (permRow7.getD i 0) := by
      ext y; simp only [Finset.mem_image, bitsToSet, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [row_eq i hi] at hx
        simp only [bitsToSet, Finset.mem_filter, Finset.mem_range] at hx
        have hlt := perm7_lt x hx.1
        refine ⟨hlt, ?_⟩
        rw [permRow7_bit i (σ x) hi hlt, inv7_perm7 x hx.1]; exact hx.2
      · rintro ⟨hy, hb⟩
        rw [permRow7_bit i y hi hy] at hb
        refine ⟨inv7.getD y 0, ?_, perm7_inv7 y hy⟩
        rw [row_eq i hi]
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (inv7_lt y hy), hb⟩
    rw [← hσ_eq, Finset.image_image]; rfl
  refine ⟨hR_card, f, hf_bij, fun j hjR => ?_⟩
  rw [hR_eq] at hjR
  have hj : j < 169 := Finset.mem_range.mp (Finset.mem_filter.mp hjR).1
  have hK : jrK0.testBit j = true := (Finset.mem_filter.mp hjR).2
  let mBit : ℕ → ℕ := fun i => let v := base7.getD i 0; if v.testBit j then v ^^^ jrK0 else v
  let m : ℕ → Finset ℕ := fun i => bitsToSet 169 (mBit i)
  have hmBit_lt : ∀ i < 175, mBit i < 2 ^ 169 := fun i hi => by
    dsimp only [mBit]; split_ifs
    · exact Nat.xor_lt_two_pow (base7_lt i hi) jrK0_lt
    · exact base7_lt i hi
  have hm_spec : ∀ i ∈ I, m i ∈ masks ∧ matchRow f i (m i) := by
    intro i hi
    have hi' : i < 175 := Finset.mem_range.mp hi
    have hVm : m i ∈ masks := Finset.mem_powerset.mpr (bitsToSet_sub 169 _)
    refine ⟨hVm, ?_⟩
    simp only [matchRow, cut_eq (m i) hVm, hrow_f_eq i hi']
    have htb : toBits (m i) = mBit i := toBits_bitsToSet (hmBit_lt i hi')
    rw [htb]
    have hM_eq : xorSelect169 mCols (mBit i) = xorSelect169 mCols (base7.getD i 0) := by
      dsimp only [mBit]; split_ifs
      · rw [xorSelect169_eq, xorSelectRange_xor, ← xorSelect169_eq, ← xorSelect169_eq, xorCols_K0, Nat.xor_zero]
      · rfl
    rw [hM_eq]
    rcases base7_match i hi' with h1 | h2
    · left; rw [h1]
    · right; rw [h2, bitsToSet_xor_ones171 _ (permRow7_lt i hi'), ← hg_bij.1]
      ext q; simp only [Finset.mem_sdiff, Finset.mem_image, D]
      constructor
      · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
        refine ⟨⟨y, hy1, rfl⟩, fun ⟨z, hz, hzy⟩ => hy2 (by rwa [hg_bij.2 (bitsToSet_sub 171 _ hz) hy1 hzy] at hz)⟩
      · rintro ⟨⟨y, hy, rfl⟩, hnot⟩
        exact ⟨y, ⟨hy, fun hm => hnot ⟨y, hm, rfl⟩⟩, rfl⟩
  have hm_inj : Set.InjOn m (↑I : Set ℕ) := by
    intro i hi k hk hik
    have hi' : i < 175 := Finset.mem_range.mp hi
    have hk' : k < 175 := Finset.mem_range.mp hk
    by_contra hne
    have hmi := (hm_spec i hi).2
    have hmk := (hm_spec k hk).2
    rw [hik] at hmi
    have hf_sub : ∀ t < 175, (row t).image f ⊆ Q := fun t _ q hq => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
      rw [← hf_bij.1]; exact Finset.mem_image_of_mem f (Finset.filter_subset _ _ hx)
    have hrow_eq_or : (row i).image f = (row k).image f ∨ (row i).image f = Q \ (row k).image f := by
      rcases hmi with a | a <;> rcases hmk with b | b
      · exact Or.inl (a.symm.trans b)
      · exact Or.inr (a.symm.trans b)
      · right
        have h1 : Q \ (row i).image f = (row k).image f := a.symm.trans b
        rw [← h1, Finset.sdiff_sdiff_eq_self (hf_sub i hi')]
      · left
        have h1 : Q \ (row i).image f = Q \ (row k).image f := a.symm.trans b
        rw [← Finset.sdiff_sdiff_eq_self (hf_sub i hi'), h1, Finset.sdiff_sdiff_eq_self (hf_sub k hk')]
    have huniq := row_unique_mod_comp i k hi' hk' hne
    rcases hrow_eq_or with h | h
    · apply huniq.1
      apply bitsToSet_inj (rowBits_lt i hi') (rowBits_lt k hk')
      rw [← row_eq i hi', ← row_eq k hk']
      ext x; constructor
      · intro hx; have : f x ∈ (row k).image f := by rw [← h]; exact Finset.mem_image_of_mem f hx
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp this
        rwa [hf_bij.2 (Finset.filter_subset _ _ hy) (Finset.filter_subset _ _ hx) hyx] at hy
      · intro hx; have : f x ∈ (row i).image f := by rw [h]; exact Finset.mem_image_of_mem f hx
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp this
        rwa [hf_bij.2 (Finset.filter_subset _ _ hy) (Finset.filter_subset _ _ hx) hyx] at hy
    · apply huniq.2
      apply bitsToSet_inj (rowBits_lt i hi') (Nat.xor_lt_two_pow (rowBits_lt k hk') (by unfold ones171; omega))
      rw [bitsToSet_xor_ones171 _ (rowBits_lt k hk'), ← row_eq i hi', ← row_eq k hk']
      ext x; simp only [Finset.mem_sdiff]; constructor
      · intro hx
        have hxD : x ∈ D := Finset.filter_subset _ _ hx
        have : f x ∈ Q \ (row k).image f := by rw [← h]; exact Finset.mem_image_of_mem f hx
        exact ⟨hxD, fun hx2 => (Finset.mem_sdiff.mp this).2 (Finset.mem_image_of_mem f hx2)⟩
      · rintro ⟨hxD, hnot⟩
        have hmem : f x ∈ Q \ (row k).image f :=
          Finset.mem_sdiff.mpr ⟨by rw [← hf_bij.1]; exact Finset.mem_image_of_mem f hxD, fun hm => by
            obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hm
            exact hnot (by rwa [hf_bij.2 (Finset.filter_subset _ _ hy) hxD hyx] at hy)⟩
        rw [← h] at hmem; obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hmem
        rwa [hf_bij.2 (Finset.filter_subset _ _ hy) hxD hyx] at hy
  have hm_card : ∀ i < 175, (m i).card = lenAt j i := by
    intro i hi
    show (bitsToSet 169 (mBit i)).card = lenAt j i
    rw [card_bitsToSet_169]; unfold lenAt; dsimp only [mBit]
    split_ifs
    · exact pop1_ok i hi
    · exact pop0_ok i hi
  have hbud := col_budget_ok j hj hK
  refine ⟨m, ⟨hf_bij, hm_spec, by rw [Finset.card_image_of_injOn hm_inj]; simp [I]⟩, ?_, ?_, ?_⟩
  · intro i hi hjm
    simp only [m, bitsToSet, Finset.mem_filter] at hjm
    have hb := hjm.2
    dsimp only [mBit] at hb
    split_ifs at hb with hbit
    · rw [Nat.testBit_xor, hbit, hK] at hb; cases hb
    · exact hbit hb
  · intro i hi
    have hi' : i < 175 := Finset.mem_range.mp hi
    rw [hm_card i hi']; exact hbud.1 i hi'
  · change ∑ i ∈ Finset.range 175, (m i).card ≤ 13942
    rw [Finset.sum_congr rfl fun i hi => hm_card i (Finset.mem_range.mp hi), ← sum175_eq]
    exact hbud.2
