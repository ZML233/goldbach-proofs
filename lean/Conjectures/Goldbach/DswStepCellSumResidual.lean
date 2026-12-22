import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-
  DSW grid certificate, Residual. We follow the frozen grid in the
  Goldbach task DswStepCellSumResidual (Du, Shen and Wang, §7).
  This bounds the retained cells only. The analytic estimates used to
  discard the other cells are separate from this finite assertion.

  The 299 entries are 56-bit digits of scaled, shifted row corrections.
  table_checked verifies every digit against the original rational floor.
  corner_ok clears denominators with scale 4320000000000000.
  b_ok uses a positive common denominator. ceil_dom rounds each cell
  upwards using the natural quotient plus one. row_bound restricts the
  sum to an enclosing interval by linear arithmetic. Each subtotal is
  checked by the kernel and the intervals are joined without gaps.
-/

namespace DSWResidual

def entry (k : ℕ) : ℕ :=
  if k+1 < 2700 then
    (Nat.shiftRight 0xf38f32505b8000f38ac7f4526300f3865d98494600f381f33c402900f37d88e0373180f3791e842e1480f374b42824f780f37049cc1c0000f36bdf7012e300f367751409c600f3630ab800a900f35ea05bf7b180f35a35ffee9480f355cba3e57780f3516147dc8000f34cf6ebd36300f3488c8fca4600f3442233c12900f33fb7d7b83180f33b4d7baf1480f336e31fa5f780f33278c39d0000f32e0e6793e300f329a40b8ac600f32539af81a900f320cf5378b180f31c64f76f9480f317fa9b667780f313903f5d8000f30f25e3546300f30abb874b4600f306512b422900f301e6cf393180f2fd7c73301480f2f9121726f780f2f4a7bb1e0000f2f03d5f14e300f2ebd3030bc600f2e768a702a900f2e2fe4af9b180f2de93eef09480f2da2992e77780f2d5bf36de8000f2d154dad56300f2ccea7ecc4600f2c88022c32900f2c415c6ba3180f2bfab6ab11480f2bb410ea7f780f2b6d6b29f0000f2b26c5695e300f2ae01fa8cc600f2a9979e83a900f2a52d427ab180f2a0c2e6719480f29c588a687780f297ee2e5f8000f29383d2566300f28f19764d4600f28aaf1a442900f2897341470000f2884789427100f2872c267aa900f286214e162680f2852736237000f2843e159d5380f2836624705200f2829f9b7fc000f281eab4ab5680f28147aad40880f280b6b9e29a80f280381ecc5280f27fcc179a0000f27f72e36cf700f27f2cc2866300f27ef9f64cb280f27edac1530f80f27ecf675f6100f27ed82d71e900f27ef559cbb680f27f2733f6b400f27f6e04cc8a00f27fca167ed300f2803bb49eb980f280c32c259c80f28160cb7cf880f28214e2873180f282dfc2a8a800f283c1bed0ce00f284bb2b833c00f285cc5ee1cc80f286f5b0b69200f288377a7d5c80f28992176f7180f28b05e48d5c80f28c9340aa5c00f28e3a8c788a00f28ffc2a93d880f291d87f8e5f80f293cff1fdb180f295e2ea86b900f29811d3ebc880f29a5d1b1a5f80f29cc52f38a480f29f4a81b4c680f2a1ed86533280f2a4aeb33f4680f2a78e8119f780f2aa8d6b0b6580f2adabeed2f880f2b0ea8cd9fb00f2b449c844bd80f2b7ca2705c700f2bb6c31f0e000f2bf3074cfba00f2c3177e754580f2c721e0d44100f2cb5031142b80f2cfa307a86980f2d41b00680000f2d8b8baa4b980f2dd7cd945cf00f2e26802e03900f2e77ae1d28480f2ecb6245fec80f2f21a7ccd5b00f2f7a8a17f0000f2fd614d16a400f303453e93e200f309553974ac80f30f9205d7ba00f315fc709f3c80f31c954b95f100f3235d6d947a00f32a55b2a91200f3317efc3fae80f338da314ca080f340683e781600f3482a164b3800f35020b15fc600f3584d0e904780f360b0332ae080f3694b2b267e00f3721f09584d80f37b2ce7ade480f38475e766f780f38dfb31532b00f397bdf6121700f3a1bf6e549c00f3ac00db227780f3b6838621e580f3c148c1e19a00f3cc51ea26d480f3d7a0643e1680f3e3359f4ec800f3ef1314b3b180f3fb3a48555d80f407acc909c000f4146c30f7ad00f4217a25fd6280f42ed85a1d3980f43c888bee2600f44a8c8710e700f458e624ab1280f467974be74200f476a1f27a8500f486081d312680f495cbe0804800f4a5ef611f1a80f4b674d4a6fa00f4c75e823b7200f4d8aec3386900f4ea6803eb4880f4fc8cc4520100f50f1f98e5c600f522232b6dd880f5359a3bdd7380f54987a13c6a00f55dee4a9b3200f572d140136300f58833a3d4f300f59e18b3413880f5b483c8146d00f5cb78599e6b80f5e2f9fe0c2200f5fb0c6bc1b600f613b37ac7d980f62cf3264c5080f646cf8e36d300f6614cf8d47e00f67c6fd49aff80f6983cba048400f6b4b86d85dc80f6d1e7e1a26100f6efd0391c6380f70e76c9480f80f72de11c7ece80f74e14f4b9c900f76f184e517700f790f162ea2900f7b3a6ac8ba200f7d73ee8ea3480f7fbc11ce47600f8213498370000f847a0f96e0200f86f0e32166680f897848b33d100f8c10caa019c00f8ebaf95044280f91776b970c600f9446bf0f18980f9729987cfcf00f9a20a438aa180f9d2c969e20e00fa04e2c8634480fa3862bc7d8a00fa6d563c2cdf80faa3cadf482300fadbcee97df200fb157155127780fb50c1de6dd200fb8dd1108dac00fbccb0526fda80fc0d71f58af400fc502945710000fc94ea98b41f80fcdbcb6331f300fd24e249e22900fd704738539100fdbe1377ff8b00fe0e61c9a61200fe614e80e51080feb6f7a248f580ff0f7d04195600ff6b00722c0500ffc9a5d513e301002b935d0bed810090f1b1089c8100f9ec226abf810166b0e5ddb18101d77151fe8201024c62247de80102c5bbce8957810343bac963b20103c69ff438e781044eb0fc5df38104dc38d15e8801056f88266ee5010608f603177d8106a8e0653d6301074facf7027a0107fdc9db60c60108b3ae94e4b8810971dd0a8023810a38e2af2377810b0959d1a689810be3eb1b9007810cc94f468bda010dba5111e657010eb7cf834000010fc2c07ffb438110dc33cfbaf9011205569bd25001133f7783f36301148c0b65f3018115ecb2fd83320117634189b0bd0118f1c4b16ab1811a9a8def194a011c603dde8829011e45d1e18dbb81204eb4b11e4f81227ed29cd7d28124dab276bedb012767947a20b1812a2b98ec2c77812d2df0d030328130771be442240134113853d1c50138086a52fec6013c6b6471b9b801414c1d5fefb18146c0c5d8d42a014ce51ac668290153dc3ea66863015bd35dd1598a8165058ae25fa1816fc189530000017c72c0c8f00e018baf8f2c2e77819e5126cbd52901b59d531e8b6301d3940aba330081fb8a934344c6023380d07b670002877689e5e5b183136b3bb51d77842b5d5a8024290773452d3a66630 (56 * (k-2400))) % 72057594037927936
  else 4320000000000000

def rawG : ℕ → ℚ :=
    let c : ℚ := 391/1000
    let r : ℚ := c*c - 1247157000031/4320000000000000
    let g := fun k : ℕ =>
      let t : ℚ := ((k : ℚ) + 1)/7200
      let m := min (9/20) (max (1/3+2/7200) (1/3+7*(t-1/3)/2))
      if k+1 < 2700 then (⌊7200000000000 * (t-c)*(m-c)/(m-1/3)⌋ : ℤ) / (7200000000000 : ℚ) else 0
    g

def checkG (k : ℕ) : Bool :=
  decide (rawG k = (entry k : ℚ) / 4320000000000000 - 1)

def checkN (p : ℕ → Bool) (a : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => checkN p a n && p (a+n)

def subtotal (f : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => subtotal f a n + f (a+n)

def dist (u v : ℕ) := (u - v) + (v - u)

def corner (a z s t : ℕ) : ℕ :=
  let u := s * 600000000000
  let v := t * 600000000000
  dist (u*v + 659198762999969*4320000000000000 +
        (u+v)*4320000000000000 + (a+z)*1440000000000000)
    (1689120000000000*(u+v) + a*v + z*u + 2*1440000000000000*4320000000000000)

def bnum (i d : ℕ) :=
  if i+1 ≤ 2*d then 7200*125*d else max (7200*125*d) (511200*i)

def bden (i d : ℕ) := i*125*d

def tops (j i : ℕ) :=
  let d := 7200 - 2*(j+1)
  let b := 7200 - 2*(i+1)
  let F := corner (entry i) (entry j)
  10^23 * 6 * 71 * bnum i d * bnum j b *
    (F i j + F (i+1) j + F i (j+1) + F (i+1) (j+1))

def bots (j i : ℕ) :=
  let d := 7200 - 2*(j+1)
  let b := 7200 - 2*(i+1)
  bden i d * bden j b * 4320000000000000^2 * 125 * d * d * (if i=j then 2 else 1)

def cap (j i : ℕ) := tops j i / bots j i + 1
def first (j : ℕ) := j
def last (j : ℕ) :=
  min 3420 (min (4*(j+1)-7200+1) (min ((21600-2*j)/5+1)
    (max ((64800-14*j)/8+1) ((21600-j)/6+1))))
def row (j : ℕ) := subtotal (cap j) (first j) (last j - first j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem table_checked : checkN checkG 2400 299 = true := by decide +kernel

theorem checkN_apply (p : ℕ → Bool) (a n i : ℕ)
    (h : checkN p a n = true) (l : a ≤ i) (u : i < a+n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [checkN, Bool.and_eq_true] at h
    by_cases hi : i = a+n
    · exact hi.symm ▸ h.2
    · exact ih h.1 (by omega)

theorem raw_ok {k : ℕ} (hk : 2400 ≤ k) :
    rawG k = (entry k : ℚ) / 4320000000000000 - 1 := by
  by_cases h : k+1 < 2700
  · exact of_decide_eq_true (checkN_apply checkG 2400 299 k table_checked hk (by omega))
  · simp only [rawG,entry, ite_eq_right h]
    norm_num

theorem subtotal_sum (f : ℕ → ℕ) (a n : ℕ) :
    subtotal f a n = ∑ i ∈ Finset.Ico a (a+n), f i := by
  induction n with
  | zero => simp [subtotal]
  | succ n ih =>
    rw [subtotal, ih, ← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right a n)]

theorem sum_subtotal (f : ℕ → ℕ) (a b : ℕ) :
    ∑ i ∈ Finset.Ico a b, f i = subtotal f a (b-a) := by
  by_cases h : a ≤ b
  · rw [subtotal_sum, Nat.add_sub_of_le h]
  · have e : b ≤ a := by omega
    rw [Finset.Ico_eq_empty_of_le e, Finset.sum_empty, Nat.sub_eq_zero_of_le e, subtotal]

theorem dist_q (a b : ℕ) : (dist a b : ℚ) = |(a:ℚ) - b| := by
  unfold dist
  rcases le_total b a with h|h
  · rw [Nat.sub_eq_zero_of_le h, Nat.add_zero, Nat.cast_sub h, abs_of_nonneg]
    exact sub_nonneg.mpr (by exact_mod_cast h)
  · rw [Nat.sub_eq_zero_of_le h, Nat.zero_add, Nat.cast_sub h, abs_sub_comm, abs_of_nonneg]
    exact sub_nonneg.mpr (by exact_mod_cast h)

def constC : ℚ := 391/1000
def constR : ℚ := constC*constC - 1247157000031/4320000000000000
def kernelVal (j i s t : ℕ) : ℚ :=
  let u := (s : ℚ)/7200
  let v := (t : ℚ)/7200
  |u*v-constC*(u+v)+constR-rawG i*(v-1/3)-rawG j*(u-1/3)|

theorem abs_scale (a : ℚ) :
    |a| / (4320000000000000:ℚ)^2 = |a / 4320000000000000^2| := by
  rw [abs_div, abs_of_pos (by norm_num : (0:ℚ) < 4320000000000000^2)]

theorem corner_ok (j i s t : ℕ) (hj : 2400 ≤ j) (hi : 2400 ≤ i) :
    kernelVal j i s t =
    (corner (entry i) (entry j) s t : ℚ) / 4320000000000000^2 := by
  unfold kernelVal corner
  dsimp only
  rw [raw_ok hi, raw_ok hj, dist_q, abs_scale]
  simp only [constR, constC, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  congr 1
  ring

def realB (i d : ℕ) : ℚ :=
  if i+1 ≤ 2*d then 7200/(i : ℚ) else max (7200/(i : ℚ)) (71*7200/(125*(d : ℚ)))

theorem b_ok (i d : ℕ) (hi : 0 < i) (hd : 0 < d) :
    realB i d = (bnum i d : ℚ) / bden i d := by
  have hbase : 7200/(i : ℚ) = ((7200*125*d:ℕ):ℚ) / (bden i d : ℚ) := by
    simp only [bden, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  have htail : 71*7200/(125*(d : ℚ)) = ((511200*i:ℕ):ℚ) / (bden i d : ℚ) := by
    simp only [bden, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
    ring
  by_cases h : i+1 ≤ 2*d
  · simp only [realB,bnum,ite_eq_left h,hbase]
  · simp only [realB,bnum,ite_eq_right h,hbase,htail,Nat.cast_max]
    exact max_div_div_right (by positivity) _ _

def weight (j i : ℕ) : ℕ :=
  let d := 7200 - 2*(j+1)
  let b := 7200 - 2*(i+1)
  let F := kernelVal j i
  ⌈(10:ℚ)^23 * 6*71 * realB i d * realB j b * (F i j + F (i+1) j + F i (j+1) + F (i+1) (j+1)) /
        (125 * (d:ℚ)^2 * (if i=j then 2 else 1))⌉₊

theorem ceil_dom (x y : ℕ) (hy : 0 < y) :
    ⌈(x:ℚ) / y⌉₊ ≤ x / y + 1 := by
  have h : x < (x / y + 1) * y := (Nat.div_lt_iff_lt_mul hy).mp (Nat.lt_succ_self _)
  apply Nat.ceil_le.mpr
  apply (div_le_iff₀ (by positivity : (0:ℚ) < y)).mpr
  rw [← Nat.cast_mul]
  exact_mod_cast h.le

theorem rational_product (a b c d e f g h s u : ℚ) :
    10^23 * 6*71 * (a / b) * (c / d) * (e / s + f / s + g / s + h / s) / u =
    (10^23 * 6*71 * a * c * (e + f + g + h)) / (b * d * s * u) := by
  rw [← add_div, ← add_div, ← add_div]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem cell_bound (j i : ℕ) (hj : 2400 ≤ j) (hi : 2400 ≤ i)
    (uj : j < 3420) (ui : i < 3420) : weight j i ≤ cap j i := by
  have hd : 0 < 7200 - 2*(j+1) := by omega
  have hb : 0 < 7200 - 2*(i+1) := by omega
  have ip : 0 < i := by omega
  have jp : 0 < j := by omega
  have pos : 0 < bots j i := by
    unfold bots bden
    dsimp only
    split <;> positivity
  unfold weight cap
  dsimp only
  rw [b_ok _ _ ip hd, b_ok _ _ jp hb,
      corner_ok _ _ _ _ hj hi, corner_ok _ _ _ _ hj hi,
      corner_ok _ _ _ _ hj hi, corner_ok _ _ _ _ hj hi, rational_product]
  apply le_trans _ (ceil_dom (tops j i) (bots j i) pos)
  apply le_of_eq
  congr 1
  unfold tops bots
  dsimp only
  split <;> simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] <;> ring

def keep (j i : ℕ) : Prop := i ≤ 4*(j+1)-7200 ∧ 5*i+2*j ≤ 21600 ∧ (14*j+8*i ≤ 64800 ∨ j+6*i ≤ 21600)
instance decKeep (j i : ℕ) : Decidable (keep j i) := by unfold keep; infer_instance

theorem row_bound (j : ℕ) (hj : j ∈ Finset.Ico 2400 3420) :
    (∑ i ∈ Finset.Ico j 3420, if keep j i then weight j i else 0) ≤ row j := by
  obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hj
  unfold row
  rw [← sum_subtotal, ← Finset.sum_filter]
  refine le_trans (b := ∑ i ∈ (Finset.Ico j 3420).filter (keep j), cap j i) ?_ ?_
  · apply Finset.sum_le_sum
    intro i hi
    obtain ⟨hji,hi'⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1
    exact cell_bound j i h1 (h1.trans hji) h2 hi'
  · apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
    intro i hi
    obtain ⟨h,h'⟩ := Finset.mem_filter.mp hi
    obtain ⟨lo,up⟩ := Finset.mem_Ico.mp h
    unfold keep at h'
    rw [Finset.mem_Ico]
    unfold first last
    omega

theorem to_rows :
    (∑ j ∈ Finset.Ico 2400 3420, ∑ i ∈ Finset.Ico j 3420,
      if keep j i then weight j i else 0) ≤ ∑ j ∈ Finset.Ico 2400 3420, row j :=
  Finset.sum_le_sum row_bound

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem cert0 : subtotal row 2400 56 = 6932666729115410035 := by decide +kernel

theorem block0 :
    ∑ j ∈ Finset.Ico 2400 2456, row j = 6932666729115410035 :=
  (sum_subtotal row 2400 2456).trans cert0

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem cert1 : subtotal row 2456 24 = 7547789014925381962 := by decide +kernel

theorem block1 :
    ∑ j ∈ Finset.Ico 2456 2480, row j = 7547789014925381962 :=
  (sum_subtotal row 2456 2480).trans cert1

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem cert2 : subtotal row 2480 18 = 7746399905487012862 := by decide +kernel

theorem block2 :
    ∑ j ∈ Finset.Ico 2480 2498, row j = 7746399905487012862 :=
  (sum_subtotal row 2480 2498).trans cert2

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem cert3 : subtotal row 2498 15 = 7517388555251457674 := by decide +kernel

theorem block3 :
    ∑ j ∈ Finset.Ico 2498 2513, row j = 7517388555251457674 :=
  (sum_subtotal row 2498 2513).trans cert3

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem cert4 : subtotal row 2513 14 = 7681323533782321429 := by decide +kernel

theorem block4 :
    ∑ j ∈ Finset.Ico 2513 2527, row j = 7681323533782321429 :=
  (sum_subtotal row 2513 2527).trans cert4

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem cert5 : subtotal row 2527 12 = 7011797186652934836 := by decide +kernel

theorem block5 :
    ∑ j ∈ Finset.Ico 2527 2539, row j = 7011797186652934836 :=
  (sum_subtotal row 2527 2539).trans cert5

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem cert6 : subtotal row 2539 11 = 6748539050897146278 := by decide +kernel

theorem block6 :
    ∑ j ∈ Finset.Ico 2539 2550, row j = 6748539050897146278 :=
  (sum_subtotal row 2539 2550).trans cert6

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem cert7 : subtotal row 2550 11 = 7071306307652268195 := by decide +kernel

theorem block7 :
    ∑ j ∈ Finset.Ico 2550 2561, row j = 7071306307652268195 :=
  (sum_subtotal row 2550 2561).trans cert7

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem cert8 : subtotal row 2561 10 = 6680478829446760456 := by decide +kernel

theorem block8 :
    ∑ j ∈ Finset.Ico 2561 2571, row j = 6680478829446760456 :=
  (sum_subtotal row 2561 2571).trans cert8

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem cert9 : subtotal row 2571 10 = 6895506389040826430 := by decide +kernel

theorem block9 :
    ∑ j ∈ Finset.Ico 2571 2581, row j = 6895506389040826430 :=
  (sum_subtotal row 2571 2581).trans cert9

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem cert10 : subtotal row 2581 9 = 6372942945453754499 := by decide +kernel

theorem block10 :
    ∑ j ∈ Finset.Ico 2581 2590, row j = 6372942945453754499 :=
  (sum_subtotal row 2581 2590).trans cert10

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem cert11 : subtotal row 2590 9 = 6523353326475293339 := by decide +kernel

theorem block11 :
    ∑ j ∈ Finset.Ico 2590 2599, row j = 6523353326475293339 :=
  (sum_subtotal row 2590 2599).trans cert11

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem cert12 : subtotal row 2599 8 = 5927827947983151459 := by decide +kernel

theorem block12 :
    ∑ j ∈ Finset.Ico 2599 2607, row j = 5927827947983151459 :=
  (sum_subtotal row 2599 2607).trans cert12

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem cert13 : subtotal row 2607 8 = 6057784521956317511 := by decide +kernel

theorem block13 :
    ∑ j ∈ Finset.Ico 2607 2615, row j = 6057784521956317511 :=
  (sum_subtotal row 2607 2615).trans cert13

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem cert14 : subtotal row 2615 8 = 6046414418346822001 := by decide +kernel

theorem block14 :
    ∑ j ∈ Finset.Ico 2615 2623, row j = 6046414418346822001 :=
  (sum_subtotal row 2615 2623).trans cert14

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem cert15 : subtotal row 2623 8 = 5560478337166837233 := by decide +kernel

theorem block15 :
    ∑ j ∈ Finset.Ico 2623 2631, row j = 5560478337166837233 :=
  (sum_subtotal row 2623 2631).trans cert15

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem cert16 : subtotal row 2631 8 = 5085503361377561211 := by decide +kernel

theorem block16 :
    ∑ j ∈ Finset.Ico 2631 2639, row j = 5085503361377561211 :=
  (sum_subtotal row 2631 2639).trans cert16

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem cert17 : subtotal row 2639 8 = 4666701162252281319 := by decide +kernel

theorem block17 :
    ∑ j ∈ Finset.Ico 2639 2647, row j = 4666701162252281319 :=
  (sum_subtotal row 2639 2647).trans cert17

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem cert18 : subtotal row 2647 8 = 4285964901157772576 := by decide +kernel

theorem block18 :
    ∑ j ∈ Finset.Ico 2647 2655, row j = 4285964901157772576 :=
  (sum_subtotal row 2647 2655).trans cert18

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem cert19 : subtotal row 2655 9 = 4386602795721133964 := by decide +kernel

theorem block19 :
    ∑ j ∈ Finset.Ico 2655 2664, row j = 4386602795721133964 :=
  (sum_subtotal row 2655 2664).trans cert19

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem cert20 : subtotal row 2664 9 = 3949299976257025157 := by decide +kernel

theorem block20 :
    ∑ j ∈ Finset.Ico 2664 2673, row j = 3949299976257025157 :=
  (sum_subtotal row 2664 2673).trans cert20

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem cert21 : subtotal row 2673 9 = 3537390844710327075 := by decide +kernel

theorem block21 :
    ∑ j ∈ Finset.Ico 2673 2682, row j = 3537390844710327075 :=
  (sum_subtotal row 2673 2682).trans cert21

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem cert22 : subtotal row 2682 9 = 3158023074478900501 := by decide +kernel

theorem block22 :
    ∑ j ∈ Finset.Ico 2682 2691, row j = 3158023074478900501 :=
  (sum_subtotal row 2682 2691).trans cert22

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem cert23 : subtotal row 2691 9 = 3856698432919184216 := by decide +kernel

theorem block23 :
    ∑ j ∈ Finset.Ico 2691 2700, row j = 3856698432919184216 :=
  (sum_subtotal row 2691 2700).trans cert23

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem cert24 : subtotal row 2700 9 = 11768068645053770304 := by decide +kernel

theorem block24 :
    ∑ j ∈ Finset.Ico 2700 2709, row j = 11768068645053770304 :=
  (sum_subtotal row 2700 2709).trans cert24

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem cert25 : subtotal row 2709 10 = 12437817961059959504 := by decide +kernel

theorem block25 :
    ∑ j ∈ Finset.Ico 2709 2719, row j = 12437817961059959504 :=
  (sum_subtotal row 2709 2719).trans cert25

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem cert26 : subtotal row 2719 10 = 11754562615810059745 := by decide +kernel

theorem block26 :
    ∑ j ∈ Finset.Ico 2719 2729, row j = 11754562615810059745 :=
  (sum_subtotal row 2719 2729).trans cert26

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem cert27 : subtotal row 2729 10 = 11059588497792717857 := by decide +kernel

theorem block27 :
    ∑ j ∈ Finset.Ico 2729 2739, row j = 11059588497792717857 :=
  (sum_subtotal row 2729 2739).trans cert27

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem cert28 : subtotal row 2739 11 = 11349786588154118891 := by decide +kernel

theorem block28 :
    ∑ j ∈ Finset.Ico 2739 2750, row j = 11349786588154118891 :=
  (sum_subtotal row 2739 2750).trans cert28

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem cert29 : subtotal row 2750 11 = 10483744224439889567 := by decide +kernel

theorem block29 :
    ∑ j ∈ Finset.Ico 2750 2761, row j = 10483744224439889567 :=
  (sum_subtotal row 2750 2761).trans cert29

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem cert30 : subtotal row 2761 11 = 9601359824061821285 := by decide +kernel

theorem block30 :
    ∑ j ∈ Finset.Ico 2761 2772, row j = 9601359824061821285 :=
  (sum_subtotal row 2761 2772).trans cert30

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem cert31 : subtotal row 2772 12 = 9458618115598302877 := by decide +kernel

theorem block31 :
    ∑ j ∈ Finset.Ico 2772 2784, row j = 9458618115598302877 :=
  (sum_subtotal row 2772 2784).trans cert31

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem cert32 : subtotal row 2784 12 = 8388983037254604197 := by decide +kernel

theorem block32 :
    ∑ j ∈ Finset.Ico 2784 2796, row j = 8388983037254604197 :=
  (sum_subtotal row 2784 2796).trans cert32

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem cert33 : subtotal row 2796 13 = 7798382612262745556 := by decide +kernel

theorem block33 :
    ∑ j ∈ Finset.Ico 2796 2809, row j = 7798382612262745556 :=
  (sum_subtotal row 2796 2809).trans cert33

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem cert34 : subtotal row 2809 14 = 6674452568271199680 := by decide +kernel

theorem block34 :
    ∑ j ∈ Finset.Ico 2809 2823, row j = 6674452568271199680 :=
  (sum_subtotal row 2809 2823).trans cert34

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem cert35 : subtotal row 2823 16 = 5702495835992013525 := by decide +kernel

theorem block35 :
    ∑ j ∈ Finset.Ico 2823 2839, row j = 5702495835992013525 :=
  (sum_subtotal row 2823 2839).trans cert35

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem cert36 : subtotal row 2839 18 = 4475462746343130102 := by decide +kernel

theorem block36 :
    ∑ j ∈ Finset.Ico 2839 2857, row j = 4475462746343130102 :=
  (sum_subtotal row 2839 2857).trans cert36

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem cert37 : subtotal row 2857 19 = 2972227325372871875 := by decide +kernel

theorem block37 :
    ∑ j ∈ Finset.Ico 2857 2876, row j = 2972227325372871875 :=
  (sum_subtotal row 2857 2876).trans cert37

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem cert38 : subtotal row 2876 21 = 2694481955870373911 := by decide +kernel

theorem block38 :
    ∑ j ∈ Finset.Ico 2876 2897, row j = 2694481955870373911 :=
  (sum_subtotal row 2876 2897).trans cert38

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem cert39 : subtotal row 2897 24 = 4214223297374666809 := by decide +kernel

theorem block39 :
    ∑ j ∈ Finset.Ico 2897 2921, row j = 4214223297374666809 :=
  (sum_subtotal row 2897 2921).trans cert39

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem cert40 : subtotal row 2921 28 = 8594137610962155892 := by decide +kernel

theorem block40 :
    ∑ j ∈ Finset.Ico 2921 2949, row j = 8594137610962155892 :=
  (sum_subtotal row 2921 2949).trans cert40

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem cert41 : subtotal row 2949 35 = 17829359355631056206 := by decide +kernel

theorem block41 :
    ∑ j ∈ Finset.Ico 2949 2984, row j = 17829359355631056206 :=
  (sum_subtotal row 2949 2984).trans cert41

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem cert42 : subtotal row 2984 55 = 37494890872714228494 := by decide +kernel

theorem block42 :
    ∑ j ∈ Finset.Ico 2984 3039, row j = 37494890872714228494 :=
  (sum_subtotal row 2984 3039).trans cert42

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem cert43 : subtotal row 3039 381 = 19975119418412284801 := by decide +kernel

theorem block43 :
    ∑ j ∈ Finset.Ico 3039 3420, row j = 19975119418412284801 :=
  (sum_subtotal row 3039 3420).trans cert43

set_option maxHeartbeats 0 in
theorem bound :
    ∑ j ∈ Finset.Ico 2400 3420, row j ≤ 3560000 * 10^14 := by
  rw [← Finset.sum_Ico_consecutive row (show 2400 ≤ 2456 by decide)
    (show 2456 ≤ 3420 by decide), block0]
  rw [← Finset.sum_Ico_consecutive row (show 2456 ≤ 2480 by decide)
    (show 2480 ≤ 3420 by decide), block1]
  rw [← Finset.sum_Ico_consecutive row (show 2480 ≤ 2498 by decide)
    (show 2498 ≤ 3420 by decide), block2]
  rw [← Finset.sum_Ico_consecutive row (show 2498 ≤ 2513 by decide)
    (show 2513 ≤ 3420 by decide), block3]
  rw [← Finset.sum_Ico_consecutive row (show 2513 ≤ 2527 by decide)
    (show 2527 ≤ 3420 by decide), block4]
  rw [← Finset.sum_Ico_consecutive row (show 2527 ≤ 2539 by decide)
    (show 2539 ≤ 3420 by decide), block5]
  rw [← Finset.sum_Ico_consecutive row (show 2539 ≤ 2550 by decide)
    (show 2550 ≤ 3420 by decide), block6]
  rw [← Finset.sum_Ico_consecutive row (show 2550 ≤ 2561 by decide)
    (show 2561 ≤ 3420 by decide), block7]
  rw [← Finset.sum_Ico_consecutive row (show 2561 ≤ 2571 by decide)
    (show 2571 ≤ 3420 by decide), block8]
  rw [← Finset.sum_Ico_consecutive row (show 2571 ≤ 2581 by decide)
    (show 2581 ≤ 3420 by decide), block9]
  rw [← Finset.sum_Ico_consecutive row (show 2581 ≤ 2590 by decide)
    (show 2590 ≤ 3420 by decide), block10]
  rw [← Finset.sum_Ico_consecutive row (show 2590 ≤ 2599 by decide)
    (show 2599 ≤ 3420 by decide), block11]
  rw [← Finset.sum_Ico_consecutive row (show 2599 ≤ 2607 by decide)
    (show 2607 ≤ 3420 by decide), block12]
  rw [← Finset.sum_Ico_consecutive row (show 2607 ≤ 2615 by decide)
    (show 2615 ≤ 3420 by decide), block13]
  rw [← Finset.sum_Ico_consecutive row (show 2615 ≤ 2623 by decide)
    (show 2623 ≤ 3420 by decide), block14]
  rw [← Finset.sum_Ico_consecutive row (show 2623 ≤ 2631 by decide)
    (show 2631 ≤ 3420 by decide), block15]
  rw [← Finset.sum_Ico_consecutive row (show 2631 ≤ 2639 by decide)
    (show 2639 ≤ 3420 by decide), block16]
  rw [← Finset.sum_Ico_consecutive row (show 2639 ≤ 2647 by decide)
    (show 2647 ≤ 3420 by decide), block17]
  rw [← Finset.sum_Ico_consecutive row (show 2647 ≤ 2655 by decide)
    (show 2655 ≤ 3420 by decide), block18]
  rw [← Finset.sum_Ico_consecutive row (show 2655 ≤ 2664 by decide)
    (show 2664 ≤ 3420 by decide), block19]
  rw [← Finset.sum_Ico_consecutive row (show 2664 ≤ 2673 by decide)
    (show 2673 ≤ 3420 by decide), block20]
  rw [← Finset.sum_Ico_consecutive row (show 2673 ≤ 2682 by decide)
    (show 2682 ≤ 3420 by decide), block21]
  rw [← Finset.sum_Ico_consecutive row (show 2682 ≤ 2691 by decide)
    (show 2691 ≤ 3420 by decide), block22]
  rw [← Finset.sum_Ico_consecutive row (show 2691 ≤ 2700 by decide)
    (show 2700 ≤ 3420 by decide), block23]
  rw [← Finset.sum_Ico_consecutive row (show 2700 ≤ 2709 by decide)
    (show 2709 ≤ 3420 by decide), block24]
  rw [← Finset.sum_Ico_consecutive row (show 2709 ≤ 2719 by decide)
    (show 2719 ≤ 3420 by decide), block25]
  rw [← Finset.sum_Ico_consecutive row (show 2719 ≤ 2729 by decide)
    (show 2729 ≤ 3420 by decide), block26]
  rw [← Finset.sum_Ico_consecutive row (show 2729 ≤ 2739 by decide)
    (show 2739 ≤ 3420 by decide), block27]
  rw [← Finset.sum_Ico_consecutive row (show 2739 ≤ 2750 by decide)
    (show 2750 ≤ 3420 by decide), block28]
  rw [← Finset.sum_Ico_consecutive row (show 2750 ≤ 2761 by decide)
    (show 2761 ≤ 3420 by decide), block29]
  rw [← Finset.sum_Ico_consecutive row (show 2761 ≤ 2772 by decide)
    (show 2772 ≤ 3420 by decide), block30]
  rw [← Finset.sum_Ico_consecutive row (show 2772 ≤ 2784 by decide)
    (show 2784 ≤ 3420 by decide), block31]
  rw [← Finset.sum_Ico_consecutive row (show 2784 ≤ 2796 by decide)
    (show 2796 ≤ 3420 by decide), block32]
  rw [← Finset.sum_Ico_consecutive row (show 2796 ≤ 2809 by decide)
    (show 2809 ≤ 3420 by decide), block33]
  rw [← Finset.sum_Ico_consecutive row (show 2809 ≤ 2823 by decide)
    (show 2823 ≤ 3420 by decide), block34]
  rw [← Finset.sum_Ico_consecutive row (show 2823 ≤ 2839 by decide)
    (show 2839 ≤ 3420 by decide), block35]
  rw [← Finset.sum_Ico_consecutive row (show 2839 ≤ 2857 by decide)
    (show 2857 ≤ 3420 by decide), block36]
  rw [← Finset.sum_Ico_consecutive row (show 2857 ≤ 2876 by decide)
    (show 2876 ≤ 3420 by decide), block37]
  rw [← Finset.sum_Ico_consecutive row (show 2876 ≤ 2897 by decide)
    (show 2897 ≤ 3420 by decide), block38]
  rw [← Finset.sum_Ico_consecutive row (show 2897 ≤ 2921 by decide)
    (show 2921 ≤ 3420 by decide), block39]
  rw [← Finset.sum_Ico_consecutive row (show 2921 ≤ 2949 by decide)
    (show 2949 ≤ 3420 by decide), block40]
  rw [← Finset.sum_Ico_consecutive row (show 2949 ≤ 2984 by decide)
    (show 2984 ≤ 3420 by decide), block41]
  rw [← Finset.sum_Ico_consecutive row (show 2984 ≤ 3039 by decide)
    (show 3039 ≤ 3420 by decide), block42]
  rw [block43]
  decide +kernel

end DSWResidual

set_option maxHeartbeats 0 in
theorem Conjectures.Goldbach.DswStepCellSumResidual : (by
  classical
  exact
    let c : ℚ := 391/1000
    let r : ℚ := c*c - 1247157000031/4320000000000000
    let g := fun k : ℕ =>
      let t : ℚ := ((k : ℚ) + 1)/7200
      let m := min (9/20) (max (1/3+2/7200) (1/3+7*(t-1/3)/2))
      if k+1 < 2700 then (⌊7200000000000 * (t-c)*(m-c)/(m-1/3)⌋ : ℤ) / (7200000000000 : ℚ) else 0
    let B := fun (i d : ℕ) =>
      if i+1 ≤ 2*d then 7200/(i : ℚ) else max (7200/(i : ℚ)) (71*7200/(125*(d : ℚ)))
    let W := fun (j i : ℕ) =>
      let d := 7200 - 2*(j+1)
      let b := 7200 - 2*(i+1)
      let F := fun (s t : ℕ) =>
        let u := (s : ℚ)/7200
        let v := (t : ℚ)/7200
        |u*v-c*(u+v)+r-g i*(v-1/3)-g j*(u-1/3)|
      ⌈(10:ℚ)^23 * 6*71 * B i d * B j b * (F i j + F (i+1) j + F i (j+1) + F (i+1) (j+1)) /
        (125 * (d:ℚ)^2 * (if i=j then 2 else 1))⌉₊
    (∑ j ∈ Finset.Ico 2400 3420, ∑ i ∈ Finset.Ico j 3420,
      if i ≤ 4*(j+1)-7200 ∧ 5*i+2*j ≤ 21600 ∧ (14*j+8*i ≤ 64800 ∨ j+6*i ≤ 21600)
      then W j i else 0) ≤ 3560000 * 10^14) := by
  exact DSWResidual.to_rows.trans DSWResidual.bound
