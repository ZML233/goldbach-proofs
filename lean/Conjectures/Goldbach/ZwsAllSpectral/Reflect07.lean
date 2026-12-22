import Conjectures.Goldbach.ZwsAllSpectral.Reflect03

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint
open Real Finset SpectralChen.Intervals.Rows.Ordered
variable {z y d j w v n H N q r s : ℕ} {c : Cell}
def total (z n H : ℕ) := vec 1 (fun i => raw (z+i) * atN R H (n-1-i)) (n-3)
structure Frame (c : Cell) (z y d w v H : ℕ) : Prop where
  box : GridBox c z y d 1
  upper : d-z-y ≤ 834
  sieve : Sieve y w (d-z-2*y+1) H
  checked : Verified w v
variable (h : Frame c z y d w v H)
structure Within (N d : ℕ) : Prop where
  low : (d:ℝ) ≤ 64*log N+4
  high : 64*log N ≤ d
  pos : 0 < N
lemma shift (hh : Within N d) (hq : q.Prime) (hr : r.Prime) :
    ∃ e : ℕ, e ≤ 5 ∧ ∀ s : ℕ, s.Prime →
    (↑(bin q + bin r + bin s + e : ℕ):ℝ) - d ≤ 64*log (arg N q r s) ∧
    64*log (arg N q r s) ≤ (↑(bin q + bin r + bin s + e : ℕ):ℝ)+2-d := by
  let u := (d:ℝ) - 64*log N + (64*log q - bin q) + (64*log r - bin r)
  have hu : 0 ≤ u := by unfold u; linarith [hh.high,bin_log hq,bin_log hr]
  have hu' : u ≤ 6 := by unfold u; linarith [hh.low,bin_log hq,bin_log hr]
  have hu'' : ∃ e : ℕ, e ≤ 5 ∧ (e:ℝ) ≤ u ∧ u ≤ e+1 := by
    by_cases he : 5 ≤ u
    · exact ⟨5,by decide,by simpa using he,by push_cast; linarith⟩
    exact ⟨⌊u⌋₊,(Nat.floor_lt hu).mpr (show u < (5:ℕ) by push_cast; linarith) |>.le,
      Nat.floor_le hu,(Nat.lt_floor_add_one u).le⟩
  obtain ⟨e,he,ha,hb⟩ := hu''
  refine ⟨e,he,fun s hs => ?_⟩
  have hn := hh.pos
  have hq' := hq.pos
  have hr' := hr.pos
  have hs' := hs.pos
  have hx : log (arg N q r s) = log q + log r + log s - log N := by
    unfold arg
    rw [Nat.cast_mul,Nat.cast_mul,log_div (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
  unfold u at ha hb
  rw [hx]
  push_cast
  constructor <;> linarith only [ha,hb,bin_log hs]
include h
lemma Frame.prime (hr : r ∈ c.long) : r.Prime ∧ y ≤ bin r ∧ bin r < 834 := by
  obtain ⟨hp,hy,hu⟩ := h.box.long_spec hr
  exact ⟨hp,hy,hu.trans_le h.upper⟩
set_option maxHeartbeats 1800000 in
theorem Frame.pair (hh : Within N d) (hq : q ∈ c.short N) (hr : r ∈ c.long) :
    (∑ s ∈ c.long, kernel (arg N q r s) * test N (q*r*s)) ≤
      (N:ℝ)/q*((Cmp.unit:ℝ)/E^2) *
        (1/(r:ℝ) * Cmp.lane (curve y w (turn (turn N q) (cls r)))
          (d-bin q-2*y-(bin r-y))) := by
  obtain ⟨hq,hz,-⟩ := h.box.short_spec hq
  obtain ⟨hr,hy,-⟩ := h.prime hr
  have ht := (turn_spec N q r hq (prime_seven hq (h.box.zlow.trans hz))
    hr (prime_seven hr (by have := h.box.ylow; omega))).2
  obtain ⟨e,he,he'⟩ := shift hh hq hr
  let k := d-bin q-2*y-(bin r-y)
  let t := turn N (q*r)
  let A := c.long.filter (fun s => pass N (q*r*s))
  have ha (s : ℕ) (hs : s ∈ A) : s.Prime ∧ y ≤ bin s ∧ bin s < 834 ∧ pass t (cls s) := by
    obtain ⟨hs,hs'⟩ := mem_filter.mp hs
    obtain ⟨hp,hb,hb'⟩ := h.prime hs
    exact ⟨hp,hb,hb',ht s hs'⟩
  have hk : k < 512 := by have := h.sieve.len; unfold k; omega
  have hm := h.sieve.inner (turn_lt N (q*r)) hk he A ha
  rw [← turn_mul]
  have hp : ∀ s, kernel (arg N q r s) * test N (q*r*s) =
      if pass N (q*r*s) then kernel (arg N q r s) else 0 := by
    intro s
    simp only [test,mul_ite,mul_one,mul_zero]
  simp_rw [hp]
  rw [← sum_filter]
  have hn := hh.pos
  have hq' := hq.pos
  have hr' := hr.pos
  have hE := E_pos
  have hm' := mul_le_mul_of_nonneg_left hm
    (show (0:ℝ) ≤ (N:ℝ)/q/r/E by positivity)
  refine le_trans ?_ (hm'.trans_eq (by unfold k; ring))
  rw [mul_sum]
  refine sum_le_sum fun s hs => ?_
  obtain ⟨hs,hb,-⟩ := ha s hs
  have hh := h.checked.win (by unfold arg; have := hs.pos; positivity)
    (he' s hs).1 (he' s hs).2
  rw [show d-(bin q+bin r+bin s+e) = k-e-(bin s-y) by unfold k; omega] at hh
  have hs' := hs.pos
  rw [arg,Nat.cast_mul,Nat.cast_mul] at hh
  field_simp at hh ⊢
  rw [arg,Nat.cast_mul,Nat.cast_mul]
  linarith only [hh]
set_option maxHeartbeats 1800000 in
theorem Frame.short (hh : Within N d) (hq : q ∈ c.short N) :
    (∑ r ∈ c.long, ∑ s ∈ c.long, kernel (arg N q r s) * test N (q*r*s)) ≤
      ((N:ℝ) * ((Cmp.unit:ℝ)/E^4) * ((score N:ℝ)/15)) *
        ((E:ℝ)/q * atN R H (d-z-2*y-(bin q-z))) := by
  obtain ⟨hp,hz,-⟩ := h.box.short_spec hq
  have he : d-z-2*y-(bin q-z) = d-bin q-2*y := by omega
  have hk : d-bin q-2*y < d-z-2*y+1 := by omega
  have hm := h.sieve.outer (turn_lt N q) hk c.long (fun _ hr => h.prime hr)
  rw [turn_score N hp (prime_seven hp (h.box.zlow.trans hz))] at hm
  refine le_trans (sum_le_sum fun _ hr => h.pair hh hq hr) ?_
  rw [←mul_sum,he]
  have hE := E_pos
  refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq ?_
  have := hp.pos
  field_simp
set_option maxHeartbeats 1800000 in
theorem Frame.net (hh : Within N d) :
    (∑ q ∈ c.short N, ∑ r ∈ c.long, ∑ s ∈ c.long, kernel (arg N q r s) * test N (q*r*s)) ≤
      ((N:ℝ) * ((Cmp.unit:ℝ)/E^4) * ((score N:ℝ)/15)) * total z (d-z-2*y+1) H := by
  have hz := h.box.zlow
  have hhi := h.box.qhi
  have hs : Above (c.short N) z := fun q hq => ⟨(h.box.short_spec hq).1,(h.box.short_spec hq).2.1⟩
  have ht : ∀ q ∈ c.short N, bin q-z < d-z-2*y+1-3 := by
    intro q hq
    obtain ⟨_,hp,hu⟩ := h.box.short_spec hq
    omega
  have ham := mass_fiber hs ht 1 (fun i => (atN R H (d-z-2*y-i):ℝ))
  simp only [feeAt,ite_self,Nat.cast_one,mul_one,one_mul] at ham
  refine le_trans (sum_le_sum fun _ hq => h.short hh hq) ?_
  rw [←mul_sum,ham,total,vec_one,Nat.cast_sum]
  have he := E_pos
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) (by positivity)
  rw [Nat.cast_mul,Nat.add_sub_cancel]
  exact mul_le_mul_of_nonneg_right
    (mass_bound (by omega) (by have := mem_range.mp hi; omega) hs) (by positivity)
end SignedReflection.Reciprocal.Micro.Joint
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Sharp
open Real Finset SpectralChen.Intervals.Rows.Ordered
variable {z y d j w v n H N q r s C : ℕ} {c : Cell}
def total (z n H : ℕ) := vec 1 (fun i => raw (z+i) * atN R H (n-1-i)) (n-1)
structure Frame (c : Cell) (z y d C n w v H : ℕ) : Prop where
  zlow : 152 ≤ z
  ylow : 256 ≤ y
  short_spec : ∀ {N q : ℕ}, q ∈ c.short N → q.Prime ∧ z ≤ bin q ∧ bin q < d-2*y
  long_spec : ∀ {r : ℕ}, r ∈ c.long → r.Prime ∧ y ≤ bin r ∧ bin r < 834
  qhi : d ≤ 2*y+834
  sieve : Sieve y w n H
  lim : d-z-2*y+1 ≤ n
  checked : Verified C w v
variable (h : Frame c z y d C n w v H)
include h
set_option maxHeartbeats 1800000 in
theorem Frame.pair (hh : Within N d) (hq : q ∈ c.short N) (hr : r ∈ c.long) :
    (∑ s ∈ c.long, kernel C (arg N q r s) * test N (q*r*s)) ≤
      (N:ℝ)/q*((Cmp.unit:ℝ)/E^2) *
        (1/(r:ℝ) * Cmp.lane (curve y w (turn (turn N q) (cls r)))
          (d-bin q-2*y-(bin r-y))) := by
  obtain ⟨hq,hz,-⟩ := h.short_spec hq
  obtain ⟨hr,hy,-⟩ := h.long_spec hr
  have ht := (turn_spec N q r hq (prime_seven hq (h.zlow.trans hz))
    hr (prime_seven hr (by have := h.ylow; omega))).2
  obtain ⟨e,he,he'⟩ := shift hh hq hr
  let k := d-bin q-2*y-(bin r-y)
  let t := turn N (q*r)
  let A := c.long.filter (fun s => pass N (q*r*s))
  have ha (s : ℕ) (hs : s ∈ A) : s.Prime ∧ y ≤ bin s ∧ bin s < 834 ∧ pass t (cls s) := by
    obtain ⟨hs,hs'⟩ := mem_filter.mp hs
    obtain ⟨hp,hb,hb'⟩ := h.long_spec hs
    exact ⟨hp,hb,hb',ht s hs'⟩
  have hk : k < 512 := by have := h.sieve.len; have := h.lim; unfold k; omega
  have hm := h.sieve.inner (turn_lt N (q*r)) hk he A ha
  rw [← turn_mul]
  have hp : ∀ s, kernel C (arg N q r s) * test N (q*r*s) =
      if pass N (q*r*s) then kernel C (arg N q r s) else 0 := by
    intro s
    simp only [test,mul_ite,mul_one,mul_zero]
  simp_rw [hp]
  rw [← sum_filter]
  have hn := hh.pos
  have hq' := hq.pos
  have hr' := hr.pos
  have hE := E_pos
  have hm' := mul_le_mul_of_nonneg_left hm
    (show (0:ℝ) ≤ (N:ℝ)/q/r/E by positivity)
  refine le_trans ?_ (hm'.trans_eq (by unfold k; ring))
  rw [mul_sum]
  refine sum_le_sum fun s hs => ?_
  obtain ⟨hs,hb,-⟩ := ha s hs
  have hh := h.checked.win (by unfold arg; have := hs.pos; positivity)
    (he' s hs).1 (he' s hs).2
  rw [show d-(bin q+bin r+bin s+e) = k-e-(bin s-y) by unfold k; omega] at hh
  have hs' := hs.pos
  rw [arg,Nat.cast_mul,Nat.cast_mul] at hh
  field_simp at hh ⊢
  rw [arg,Nat.cast_mul,Nat.cast_mul]
  linarith only [hh]
set_option maxHeartbeats 1800000 in
theorem Frame.short (hh : Within N d) (hq : q ∈ c.short N) :
    (∑ r ∈ c.long, ∑ s ∈ c.long, kernel C (arg N q r s) * test N (q*r*s)) ≤
      ((N:ℝ) * ((Cmp.unit:ℝ)/E^4) * ((score N:ℝ)/15)) *
        ((E:ℝ)/q * atN R H (d-z-2*y-(bin q-z))) := by
  obtain ⟨hp,hz,-⟩ := h.short_spec hq
  have he : d-z-2*y-(bin q-z) = d-bin q-2*y := by omega
  have hk : d-bin q-2*y < n := by have := h.lim; omega
  have hm := h.sieve.outer (turn_lt N q) hk c.long (fun _ hr => h.long_spec hr)
  rw [turn_score N hp (prime_seven hp (h.zlow.trans hz))] at hm
  refine le_trans (sum_le_sum fun _ hr => h.pair hh hq hr) ?_
  rw [←mul_sum,he]
  have hE := E_pos
  refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq ?_
  have := hp.pos
  field_simp
set_option maxHeartbeats 1800000 in
theorem Frame.net (hh : Within N d) :
    (∑ q ∈ c.short N, ∑ r ∈ c.long, ∑ s ∈ c.long, kernel C (arg N q r s) * test N (q*r*s)) ≤
      ((N:ℝ) * ((Cmp.unit:ℝ)/E^4) * ((score N:ℝ)/15)) * total z (d-z-2*y+1) H := by
  have hz := h.zlow
  have hhi := h.qhi
  have hs : Above (c.short N) z := fun q hq => ⟨(h.short_spec hq).1,(h.short_spec hq).2.1⟩
  have ht : ∀ q ∈ c.short N, bin q-z < d-z-2*y+1-1 := by
    intro q hq
    obtain ⟨_,hp,hu⟩ := h.short_spec hq
    omega
  have ham := mass_fiber hs ht 1 (fun i => (atN R H (d-z-2*y-i):ℝ))
  simp only [feeAt,ite_self,Nat.cast_one,mul_one,one_mul] at ham
  refine le_trans (sum_le_sum fun _ hq => h.short hh hq) ?_
  rw [←mul_sum,ham,total,vec_one,Nat.cast_sum]
  have he := E_pos
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) (by positivity)
  rw [Nat.cast_mul,Nat.add_sub_cancel]
  exact mul_le_mul_of_nonneg_right
    (mass_bound (by omega) (by have := mem_range.mp hi; omega) hs) (by positivity)
end SignedReflection.Reciprocal.Micro.Joint.Sharp
end
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Ext
def row834 : ℕ := (Fold.box 19 0x74fcad41497e494f89b7f4c8feb45a960afc4e7f3a2aa1a9fdac3a4fb6a248ea0a1a812c518174d04d41197e7b2fc1b7f3fcd439dfce644f7489fbafe9f5d2c92a81f74ae6fee0a27a6afb5a5f8b6e9c3252b444fb074e1afe3a6529d354965fd6294b6a287da507b9f52513b162877b4fbc)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band834 : Band 834 row834 :=
  ShortMask.certified (n:=456455) (m:=463645) (by decide +kernel)
def row835 : ℕ := (Fold.box 19 0xa71debc4fe1f253eb3d7d198bbdedf4b8beb5e7d72f39c79cb7dc912387db6e65064a9743eda72d450fa869c7bb459f92406a7489a1cd43c1c7d7a4e59b5f5693ecd8923bf0fe15a275345435dce6a76054f1c43ed69258b0f96649b64e6fcc673924511cbcfb96bc7d476e5aa1a1163eccb)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band835 : Band 835 row835 :=
  ShortMask.certified (n:=463643) (m:=470947) (by decide +kernel)
def row836 : ℕ := (Fold.box 19 0x85a16cd7be163d3882a712a0e228a9264b89ea85a9ce234669b4388e48feed0bb05ee09c7fdf85b8eb8fcded9cc8117717090c3adc49b3374d90366b91f148adcd266b964ecdcfd72d8c2e3d8ff9ea4905ee0747ee99002e7bd4dc4f73da148fed6cddbd1ff3bdc0f66d373484dc494c2efb)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band836 : Band 836 row836 :=
  ShortMask.certified (n:=470945) (m:=478363) (by decide +kernel)
def row837 : ℕ := (Fold.box 19 0x797d91bc31bd6046e429819ab62863730b2c3a65790dec356bb8c6ee551160ca701bd6a4c0045b2752f9b1948c32b8f97e908e3b9bd74b7c6b6f6a158a265f74ada2d5b48f1bd3a37d3b7b40654fb44161964a37b7f6539958121e58732b9d5108b1c039e66237d7479ad8dec0a0e82b2a57)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band837 : Band 837 row837 :=
  ShortMask.certified (n:=478361) (m:=485897) (by decide +kernel)
def row838 : ℕ := (Fold.box 19 0x6dad73f0c5b67f3bd9663eb4db3be06f7bbe30b393703b55de9440bf78b89f2b5793f813be3e8187f175d5de91c5d189589f171622eca36e5c77874db69a2ea34ad646da20dad722eefb6f013ba48b2e8a067c45cd38ba28dab6d8f0fb20389f940ef832f586bbc0f81bc6ef0c18f0b27e6f)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band838 : Band 838 row838 :=
  ShortMask.certified (n:=485895) (m:=493547) (by decide +kernel)
def row839 : ℕ := (Fold.box 19 0x7fe7f12b8dfea1449b7933a6eb801afe12c1f8932a1268fdb075babad7fc3ad7ece254944a66933772724ac1c53603f6219d39f05d78935f74a6eacff621af7ab602175bb8eba829bfb44b8889664d7de5fdfbbfbc744b5c9d2b988804e9e0a6d5ab13b9614b5864c75b409d289feb8c4b46)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band839 : Band 839 row839 :=
  ShortMask.certified (n:=493545) (m:=501321) (by decide +kernel)
def row840 : ℕ := (Fold.box 19 0x60862ade65cfddb9fc5740390e4c66a9fb0598609a6c12b5f74239f60876e0fba2da9313ecee87422fb9c21c43a6a187d96c870f5cee7ba0be7dc0cfb2198292b9fc356ce8fb2424400b9f63a437ce844e1dc539ebd73f2934d49f69dab82a6a2c0c15d61d6b43bdd7dd2873cf9f5f643979)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band840 : Band 840 row840 :=
  ShortMask.certified (n:=501317) (m:=509215) (by decide +kernel)
def row841 : ℕ := (Fold.box 19 0x852050ac01c80fc2a417bebce48417cbfc2a0084f8ed1aa9c922c760fa1c14be375ee9ec299f42c27439023a38af9e38530cbe5863b283dcc1852caf700d56bcaab337b878ab3fe14ffb916268966be15661f150d2f7bb354317e151dbdcc768a811d26dc86342a6e723d50aa59eed42f80a)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band841 : Band 841 row841 :=
  ShortMask.certified (n:=509213) (m:=517233) (by decide +kernel)
def row842 : ℕ := (Fold.box 19 0x95a0ce072176433cde566f52f3b0de72338297830aea8865c1faa0d676719cce37176e2aef50834033eacaa299544c879f6ee11763206c1965707c7192720bca4176895d6919252313ac62f666fdf18ff232d8bce997089c8323231564f9f35daeaf391a31c04186f672bb192d65851a57bc)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band842 : Band 842 row842 :=
  ShortMask.certified (n:=517231) (m:=525379) (by decide +kernel)
def row843 : ℕ := (Fold.box 19 0x811cd5e3d99605c9cc9657acdd1bd961632ae19375edd67a04f44083e938730289a98473be4d6e914caee50230b2c867809d01d9604a7dc1eb52fc9398f9bb78451ef77ddd39ba9df77376c86ec1901ec9ba4932c216e98b14b09b9d8298f549dbcb8a26047e375c3814a127439e0213740e)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band843 : Band 843 row843 :=
  ShortMask.certified (n:=525377) (m:=533653) (by decide +kernel)
def row844 : ℕ := (Fold.box 19 0x6cf2ad9f1ab298ad6168849ca37c220aabb0458828afe6d58ef63b0958821eda1e9d86fc8aed6cf1cebba2207c3f9dd9179f222b9fc742d65e5ac58d9cfa205cd1b567f2f2b57f56b5e44079882f8fe3b18ece31e8e75d78c79b669723f9019141ca34d1d87ac89ba51b2cb5cd54788b672c)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band844 : Band 844 row844 :=
  ShortMask.certified (n:=533651) (m:=542057) (by decide +kernel)
end SignedReflection.Reciprocal.Micro.Joint.Ext
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Ext
def row862 : ℕ := (Fold.box 19 0x96d60cd83e76c73358088e5ea47119b2ab6d9a6d9b8e91e5ed4a335d659153049429270b35ea7b36aa47dded0ec483089062db475d29a3a4667b88ccdbb276bcc12cf66ddb04b71d153c482a82250b235cf6f4412a852378f6c1640c03db44823c2cdac17ffb3a3105919911d9dd21f33718)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band862 : Band 862 row862 :=
  ShortMask.certified (n:=706973) (m:=718107) (by decide +kernel)
def row863 : ℕ := (Fold.box 19 0x650c51bcfe00f2b955f6be2d1b4c1afa4360497951f0dd75951ebcb847990f36bcd94d12be2172acae558daf91a876c65433003155f2eb5f8f57a70e5661e5b9329c1794f50db26523fb94dd9484550f2a1b503ca1e8035528e4de651bca0a8041300705b047af3b079762ca8557a0b54588)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band863 : Band 863 row863 :=
  ShortMask.certified (n:=718107) (m:=729417) (by decide +kernel)
def row864 : ℕ := (Fold.box 19 0x7e3b4d4521a8953869a778a31719d59f3bf1b284d6a9f285a8e2bf1c56a51cfc8262e26bf1eb8ba04ef549de69b528c7793eac8edf90c351b763b9eef28d8e41a13ac7102109c55dddb31e0d638a2e1a25de93bf21b77766fc319de7abbd8898bc2ef0c67d22c26b0776af1718df948bbb3f)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band864 : Band 864 row864 :=
  ShortMask.certified (n:=729415) (m:=740903) (by decide +kernel)
def row865 : ℕ := (Fold.box 19 0x82bacd131df0b9aa7e16f508f86fd890dbe1d875b00d0f4624aec7e996f3f0c3fb63ee92731a894e8eaf81f111be1bc82e1ed1452257cc14d0897131ffed888e44afd6f25ad110df0fcb10f0620ea9d30a0b731d62368c34eb0cdf0733ad0d5b6beb7099f0d73457d7c3b8c43120b57344f0)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band865 : Band 865 row865 :=
  ShortMask.certified (n:=740901) (m:=752571) (by decide +kernel)
def row866 : ℕ := (Fold.box 19 0x9a6cae7a81b579c056766feec153db51cc6cfa7a59f01bd168793d3805a422f49de026e36af980bd0b43edd0a6b043073c5cdae0e35de39f3f7a70f0ebc602e12d0bb6d8d7015821c1d39e9d6d768f4709cfe33375b9a820c1281e92339e028daa7017358293406a38da34cddd9cfe239ec0)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band866 : Band 866 row866 :=
  ShortMask.certified (n:=752569) (m:=764421) (by decide +kernel)
def row867 : ℕ := (Fold.box 19 0x5f0d0e4291af2dbf50b852d349a4995cf292fb657d93cf062dd63f6e96bcc2fdb2daedd428ee788a30a459e228b9024525a716a5614542f8e97eb331717dafd9c5b5991a9eb168116b62c660721bad75017c8cbc3d878620caccd62bdbf5bb72420f0c8e2d7dc2a0e8b832cad621416b5e79)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band867 : Band 867 row867 :=
  ShortMask.certified (n:=764421) (m:=776459) (by decide +kernel)
def row868 : ℕ := (Fold.box 19 0x7689ced41e3d6ac19ad4ae78f97f1da4fb82326a100a217df3243e51b5d9071f27a0bf3351778959ca21e58f2f34fbb95c791267976453516463c12ed2b5c1d7350ff830973835dda2ec7c0f7ce07128ce57aab821563e46f98c18e943818995bfaf98063dffb51c170628f979d8f513e6b6)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band868 : Band 868 row868 :=
  ShortMask.certified (n:=776459) (m:=788687) (by decide +kernel)
end SignedReflection.Reciprocal.Micro.Joint.Ext
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Ext
def row869 : ℕ := (Fold.box 19 0x5c2aae966e34f5311dd6eafcb8749895bc070474a63022ce1c8db42877ad9cd0ca5895db732a7ac2cdd0c189a0cfd736e784f59721c7149ac0810d6f5c15a2923d760684d51aaae1cb83743587324abe9203d5b75a499c2edd4821c72c9afa4fc6926a35d212c395e49bb30e2b5d32340872)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band869 : Band 869 row869 :=
  ShortMask.certified (n:=788687) (m:=801107) (by decide +kernel)
def row870 : ℕ := (Fold.box 19 0x5abc8cd799b3b4457b25acb10a3456ae8ad7497f263223822c91c58877ec5d2e661b2f9396c566d50c17c9b35f2d59f850a8f19b9cb3ebf7e0911b51685e13af4285c60b60b5c1dfc464ea455ae1ea94656b48428467f13291579e424b363666c36d97cd82ed396246cc78cdcd5b2923f6f8)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band870 : Band 870 row870 :=
  ShortMask.certified (n:=801107) (m:=813723) (by decide +kernel)
def row871 : ℕ := (Fold.box 19 0x88e70f9c4dac82b5a477700acab81c4eec770d7ce70fa24dac2f2ca826b548ee2f20c59cd5fd6b2c4be8f5dc493b8905f320d67f9dbcc417cf89110a6eb9c423c769688fb529a65ac5b3b89d7d010b26f60b5bca6206b1faee5c20bc23e86b7113cb2a75dc1dbb8495f6e2f9f5194aed362c)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band871 : Band 871 row871 :=
  ShortMask.certified (n:=813721) (m:=826537) (by decide +kernel)
def row872 : ℕ := (Fold.box 19 0x5de8adec71ec08c07d67b39ef5f115f47c94c86f764ea6cd601bc941f75204bb8b97721b4bbe520ccea3960472a6172755ecea255a5e831d2e86ed13c899777cbd8d380e42deb7a033d4086a86d1af6669bccec085f698ff194d9a5c1b7aad7b22ef62fda64037ac25803d02159ecf92eeba)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band872 : Band 872 row872 :=
  ShortMask.certified (n:=826535) (m:=839553) (by decide +kernel)
def row873 : ℕ := (Fold.box 19 0x623d0fe1cd2bf14b0a7620a4f241e41b348207794a0f266da00fb3f426db78f22e9fb2536d407908ac4255b63ab9a7a8a656c43e59f624541356934f26f5cdc22e2996216ce6bddb650b6dca73756fe121fc6c39c9a9026914fcdce0639b897360ee692db69e39bf579346c43ede4ca39adf)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band873 : Band 873 row873 :=
  ShortMask.certified (n:=839551) (m:=852775) (by decide +kernel)
end SignedReflection.Reciprocal.Micro.Joint.Ext
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Ext
def row874 : ℕ := (Fold.box 19 0x77378fa2560aa935edf8df8ab637221aeb8eea6be58e363a385238d4e7cdc4ee7a1547d4708d7d062d7b7df43ca7b0d6bea4c0f959852c704d93ca3055460a803ba5a66542d7ffd6bf1360cf8863af9b79548c3608d7ce610567e4edd38c7f77204ee4fa213338d266be4710d49990133134)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band874 : Band 874 row874 :=
  ShortMask.certified (n:=852773) (m:=866203) (by decide +kernel)
def row875 : ℕ := (Fold.box 19 0x6a4a0f5ee992c5babfb5f076bde09a984431d67b10ef5f2e192c431f28bec8f64e60254c04af80af2dfb2566633ac6764db4f6119d5f23ac085efc2c99bdec64350fc916d0862aa02953abdf7b142f5db5bf994052864bb09c63d7c5645d8e7b09f0c7f1ec51b240c8bf86dfaf20285c0453)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band875 : Band 875 row875 :=
  ShortMask.certified (n:=866203) (m:=879845) (by decide +kernel)
def row876 : ℕ := (Fold.box 19 0x7e896bb291cee1abfd1632a108835a271aedcd73c42e7691cde93193e68712dc3922688ac0b07950adc4c9e521479c7792d6fd74d4af4370987ec08d12923c5bc20c7793f50886dfa9db70ac89824c61de3c71295d8899192966a1094bc8cc6e1a0f22d5605f39f157ea64dc22a10592c02e)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band876 : Band 876 row876 :=
  ShortMask.certified (n:=879843) (m:=893699) (by decide +kernel)
def row877 : ℕ := (Fold.box 19 0x56b62e39219b9f43c1051452f913dc790466ab7204cc30a9dd17be51371a64ee30db1843b92c6c76af983ddd93b62966c6f2f966db1a3b64aa5c26aee455dd1fb38a48cdf8d92c1dca3c0fb571ce2d9276495d410ba7cbd6d8d15c7813bb0f8d023043e59c4cab5bd879b0e36c99c0139071)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band877 : Band 877 row877 :=
  ShortMask.certified (n:=893699) (m:=907773) (by decide +kernel)
def row878 : ℕ := (Fold.box 19 0x75874f555e157eb2b5165464d560a15823808f658d32af49d5b3b821e8578aca8ed95ec3d64f5ae62aae31d5f53814e801eb000a5c085b55df701a2d563daac0b54f8655a100635c03e32b019006520215eb92c012a75546e01bdd60cb55ef65790cabf1ff7ec802d6acace011940164acc4)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band878 : Band 878 row878 :=
  ShortMask.certified (n:=907771) (m:=922069) (by decide +kernel)
def row879 : ℕ := (Fold.box 19 0x88a94dc669a43fb72e478e051bbd5b9fbbf15663dd8fc14e0dd341ae0692ab06ae64cc8af555932f0fc6a1e39f348216e4a6d21297a283ef875951ad21c1f8bfcc25b6e5aefc3cda401c449f78cf0f1db1ceecaca485e94efc1f5ce5faf49d88912c78098f5f3c76a79068b2ce57a863f13b)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band879 : Band 879 row879 :=
  ShortMask.certified (n:=922067) (m:=936589) (by decide +kernel)
end SignedReflection.Reciprocal.Micro.Joint.Ext
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Ext
def row914 : ℕ := (Fold.box 19 0x646eef924da9b9be5af5828cdb3a5a96a3cdfa7379adb0a1f2c936bb8550e0f97fd850e384676139eed482234533b3e7fbc2f9575ff5fb846f7fd3ae0de1cec9c2dd5769cee72e5f2b03fdb57fd9117bb62315323217fc40f36a1b5d2af318706d505a420afa446b6981151de75c23eb3bf7)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band914 : Band 914 row914 :=
  ShortMask.certified (n:=1593191) (m:=1618281) (by decide +kernel)
def row915 : ℕ := (Fold.box 19 0x65cecd764da351375e45fd1b07a2df6b6bee1e68b20dd7f95bc9c4e5e74c58ef8c5df69ab6d47ad06d1912035dbbd7371da3018bdaf803467d74d47197f1df08c364d77c74e9a8dd33dc05628ca64e978226b5346236bd08fb749d2fc4f5ed71baee366daf1bbbdc471be4dda0deb893ee6c)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band915 : Band 915 row915 :=
  ShortMask.certified (n:=1618279) (m:=1643765) (by decide +kernel)
def row916 : ℕ := (Fold.box 19 0x8a9b6e01564d97b977a8a7cf15435a83dbf7335e54915301fb4f368c07ec22f177a06bfc54fd6ff9efd61a127ac0d2775ce6e5d71b4513aecc72eb4ce5a5d79e37f9275ce8e5b799c44c3c3778e46dfde590f2adb3e907f0e596de38c3ae716a288ebeede36bbae777305ec8a4db486bde27)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band916 : Band 916 row916 :=
  ShortMask.certified (n:=1643765) (m:=1669651) (by decide +kernel)
end SignedReflection.Reciprocal.Micro.Joint.Ext
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Ext
def row917 : ℕ := (Fold.box 19 0x6e4e110c81c48142bac658e2f989e15af389af8b500ff395738c3896979eb0b3b62389e3fcd979f0ae253da1efba0376e470c561e21c63cf216e43f1c5a1e7c83a0aa7fb0affa25a1b237227713270ad79d0a93724e741f6e24a9b970be5f46b64acaf75c5193ce1e6b5130b011e7e935ba0)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band917 : Band 917 row917 :=
  ShortMask.certified (n:=1669649) (m:=1695943) (by decide +kernel)
def row918 : ℕ := (Fold.box 19 0x7d9e4f0121a725b1f3e8c040deecdebb14603380970d8ea9f6da3ee387807afb5d5f6893d7187238317eba2fef37ad9838e2f0079b230ba9a972572efd05c91336408724d0fb7599b6e449197ae34fb59578ff3edff6c8c6cdcc5d485b0928864dec7f65d464bd76172352dea7de03a3bfc0)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band918 : Band 918 row918 :=
  ShortMask.certified (n:=1695943) (m:=1722651) (by decide +kernel)
def row919 : ℕ := (Fold.box 19 0x70614db3aa058fb5718654c0ec1b9d8a1c2112842bcec471eee033fa387084db355ef2d3debc653ded5df5cd143ddd268110bf301fa493de29735ecd5fe9cd3bbf4726db0cfd259c21fafc8f79044e6a5e276947b947333ae1006053dafc7a760d8fd1e1e3a936cbd7079913bc5cd5a39a11)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band919 : Band 919 row919 :=
  ShortMask.certified (n:=1722649) (m:=1749779) (by decide +kernel)
end SignedReflection.Reciprocal.Micro.Joint.Ext
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Ext
def row929 : ℕ := (Fold.box 19 0x7d11b0889dcdd634e7f75eb2fa601ba62bc2a57f81ef0ab9fe2ebc27f7aac4ebbf5e165bfc9a78524dd3a1cd9040f267aafafa2c15a7133c567f928ebdb9b12fb74e67111f124e5e101c48a87aa90fa351ba7d3fcc77f8e303dddeb02b75e26ea4eebd219dee3c2207a938e6f3d943b3e8b6)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band929 : Band 929 row929 :=
  ShortMask.certified (n:=2013977) (m:=2045699) (by decide +kernel)
def row930 : ℕ := (Fold.box 19 0x766eafff39d9953550071b90e38e5b427ba0c47b256b8c8db3b8ba04e5ec6eecf95ff5a3ec7b7fd5af18fdd00f3552e71ad4ffcb5d00bc373565db8d071dc696c37a78258312ad5d9ca470788491cff9a5f61a3ec2378d0ee80f5fff545e3a78d54e80f225ce31bd0683fcf650167fcba01f)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band930 : Band 930 row930 :=
  ShortMask.certified (n:=2045691) (m:=2077913) (by decide +kernel)
def row931 : ℕ := (Fold.box 19 0x7e02ad6779e4f0427cc68fe9007b1c8feb353a749131c901ad5237f9c7ba94f2789a39c36d1f7df70e4805dc0742725899e6c862a1cc33b628829b9053ddd23a37eff723eaf71fe1cf2bc97868f22dfdfdf7aeb918f76ebaf70bdbfe744ca0749f0edd899a533920b7df490068a0099426b8)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band931 : Band 931 row931 :=
  ShortMask.certified (n:=2077905) (m:=2110643) (by decide +kernel)
end SignedReflection.Reciprocal.Micro.Joint.Ext
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Ext
def row954 : ℕ := (Fold.box 19 0x6009cd3ba586ecb82066356cb97fda09934efc7a2b8cd33999f1b4ed07d588da2498d59b4e5169e94dd541c7fc375dd8244cc9fe58d39ad9006eb7ecd2c5a0d934dd16b68cea7e9c163341b270600d3a799a53bd0af6827cc007d6c79334316b6eeed9edc169300456ec36c9e29b41535beb)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band954 : Band 954 row954 := by
  apply Pure.certified (n:=2976473) (m:=3023347)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 2992473 (Fold.box 17 0x82e9d51a659e51ff0968d311860bef546bcaf0cb4ddf12b200fa398480265a1b05e4a3a93e2fb11592d0dbddd51c823fe2b73aa395cb3ea5a62d18b82f2d857aa8b32cf79d1cc8016260547437c6c345ddbd14eb978ffd4e8aa8e7af8cd968ac7fda25ef88aa) 3612656 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 3008473 (Fold.box 18 0x78d0a58c8961be314a85e0defdf85d4672c5b05363eb07f3f67299b3726588a8c5fa245ea337a4b55a0016b3a4b6cce659b8c565efcda328658748fa6617038917e8cda996fe31869ff6a3193891de99c47f579fcfa78ba6312d92dca7fa8a66d60a2fa9b56316385dc658d7) 7235984 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row955 : ℕ := (Fold.box 19 0x5ce30b029e013aae79a7372ae6b49a06ebb4c1702ccd6b1dc777ab4365683add3b193f233493735b8cd2718d52b752e6d008e3cf9c758b0dea5e8b4c9ff17a28ba7fd6e964d9eb5ad873412d69beed69a9ad93328936b6bcc6bf5a0dfb27825ce48b9ba1d40fb81c57d0f0ed3c1671eb67d5)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band955 : Band 955 row955 := by
  apply Pure.certified (n:=3023345) (m:=3070957)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 3039345 (Fold.box 17 0x60aaad19eebb6db34bae0cd505cfbf5bf0944b39fdab81af4ed53c7da33e1d471b929a9e43a7db63b4f2bbada63e828460f4d380dd4075d9c555bf98dc1d3c129e073550873db6cb250f5355c9aa7c3ab2510b0ec7672429e3a8453422ac159cd5821d791b7a) 3520499 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 3055345 (Fold.box 18 0x73a0da801c0d85e877a3f1a427e86e5276048d6f24227a3f45b52276d3e82bc8d65628c093d2628ae907d276128d81aa9b4a3e6a0ec77a206426683aa6691c93d1628e48a3c1f5a9908920ede90a1275e19d75e1bed8d75ddbf96d43db4c4a70f24f8db0cca8f8f73c6a5bff) 6989669 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row956 : ℕ := (Fold.box 19 0x69b08dceb5746fb4d9b6b536b3d3da6aaaf5cd70032d3769d2fc3667769d22ec981e65134ddd66896b3b41a0b3ba6d96ce96d3595ad2d340c86b4e4efdb9f8acbf1c366992d9a2587b82ceec69c66ec9c9b3a1424876691ec6d7dc62a327c266882e0035ad4f367087199ed6abd8102bbf51)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band956 : Band 956 row956 := by
  apply Pure.certified (n:=3070957) (m:=3119319)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 3086957 (Fold.box 17 0x853f42a522e18fddf9e9eb2bbe14e923d68ba345c9293e4f10e9ea03f746f9550a758b9eaf965fba5896dab44bf6d2477d0a8ba4e74f55a93bd7006984c3c456c6b8b19891ef4c216611f70188548bf729e22f0a5c78913f7a2ad43307c8b95cf525c8e15696) 3531146 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 3102957 (Fold.box 18 0x84e8639967b68a2cea91941f9d481b822cef97dae2ce997e8245aea489691b2ae1562cf47b73994fc97d6a9f0e94c1a1ff38b3c9fa64918d66c459e2ea6c7a881fa2c858b57dae1b9e2fa530194c4eabba8e60a20398b2da06f381bd22d01919c62d1094b022d2f84d6a5faa) 7005309 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 3118957 (Fold.box 19 0x69b08d9c99746fb4d9b6b536b0b219a242f5cd6e724d3769c675b667769d22e9769e6513415766896ad70d9a7039a526ce96d3595a6ea340c86b4e4efdb9f8acbe53c66992d9a2587b82c26669c66e97b1ad5e424876691ec6d7dbfe7327c266882e0035ad4f367087199ed6abd8102bb2ca) 10535192 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row957 : ℕ := (Fold.box 18 0xdfc03e263c6d839791d97df5910e8fb30f14c3b1b7226c06df3443ec4f759e4e90630f52c6c17721dd009b7233c3b9f58a1dcbf77231d674f7259dc762dcdac707ad072c080759d7cffbb8b1ad967eddd8dfb0be246adebf977adfb3b4048d652f33d6cd12ed139e5ec35972)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band957 : Band 957 row957 := by
  apply Pure.certified (n:=3119317) (m:=3168441)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 3135317 (Fold.box 17 0x9c205db1a0cbb1f658964c1939f3d70640831fc4b618fbb0652d45cce13a25d312e663e8c7d79f3c912d37cf0b50dabbb91f4d9c2d47e25dab0d458a266b1fc5c1df5dbd76b2d12ae578f2bdeaed7d77158fbf2be1896fb512a7074e0d476bb419d23ea90656) 3396349 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 3151317 (Fold.box 18 0x98a2a883282d6e49cf9265617a19580a495882cd63d2969e5e55dba84f2562b958c6246685d52244e76636498282d19fe8198bd63d229270e30fb85e95c07098b21c0706d0d6310d702b2246482dd217fe892426f3b7335a30d7957c5feb582df9e5e582dedf29d98a5a3d05) 6740438 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 3167317 (Fold.box 18 0xd9957d60ec0adb8b3cd35374066e5e5af669c09c7597bb418b1b99e624b59e4e5f0f02fcc3ac34d1dc9df35989c0a4b3ff7dcbf765dcd04a759afd960ed085c0dcec41db740b4d82cce677ec5d967eddd8d985fd5f0aad677ed0dc9e733f2d028333d6c9fdad139dfc174d1d) 10203778 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row958 : ℕ := (Fold.box 18 0xeb89b33bcee7df2794c6b474bcdc6c5b5879d60b7641bd5ff32726d605f89c1e86872803e56af647edc2d79598ab4af3fd6f4c7f6483ebb3733cddc3377076d30237151cce133fffd311f4c81f1abf5853c6e6bba8bd00efeaf0d311f57afc9c4ff71dbdb8327acd61776480)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band958 : Band 958 row958 := by
  apply Pure.certified (n:=3168439) (m:=3218335)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 3184439 (Fold.box 17 0x939d3d80e35a3024974d8c094a04a30257874334451ec00e9959395cce0a66b1272899c643a6a048f3fbd5c42c3a4efaa1272fb250c08c21d2702506eadc3ab1d38702578130d612e670af60e9397cce227f591afe9399343f9bafd3fc1938d46b4a36092725) 3387928 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 3200439 (Fold.box 18 0x9961e0f7c932d61bca77999eabf779f2408c7dc260f457dbe5f6ce7dc9e5939933664ce3964f21bca86ef24cfc74809f7279f9160fb2a5af6341a8d1620f8c8d03e71a87ab4627f786fde34a59c70227fe86fd2a28a8d17e592d83ee5f6a37aa9a8a0a83e7e344286fd24071) 6812078 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 3216439 (Fold.box 18 0xdf6532798e25930324ba8f72760c0b2f4031d30234bd2cce3ef694ccea77d9ddf4d31bdedf58f4010d61b358e2a22ff3fd6eeb574016e8aa327a8c9fc74c09c3d474ce3c0bcb3fffccfff1befeb997400bc0d43ae67c6f3bba5dc9f6b271dbda07c68ab7a5f0f64c6e9b33ed) 10203682 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row959 : ℕ := (Fold.box 18 0xdbc33574dcfd2726fedbc1b3efee1c5fabebc6c431a98d8cab26fbc3be3abb8d8d371aade4e233f10c9bbb6f37d8c22c6b2e7d730e3aedd0302eacf99f93bcdbd975705c6b4be7c5dbdd3573de4d834b23e7f1b7b5adbdaeeb1dcca97e81cc39df02d6b4b1b635dc0d633f19)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band959 : Band 959 row959 := by
  apply Pure.certified (n:=3218335) (m:=3269017)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 3234335 (Fold.box 17 0x8b3d48aca450f167e7916bc8d5fc815301852bb97ce2cf916838538cbafe14c6c1af975ec59f5fc9cda0c790d3983a7584c1be853a3f965e407471e8b4d4eb3de4452eb8975b45a5a5d6f22ac9d6dbf95e7594e60a73095ddcd6b40e6096cf73f99a75990a7f) 3307598 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 3250335 (Fold.box 18 0x7edea1fc18ae7def6187dbe1f658ddea683281de9d6f090e59ef6178d8a50008deae070893fe6077e7ed0a5b9587d8dcaff93f898ea590ef1e36775b9e382e8df49e37178cba803090f1613a690f3e07af9704e2baa8df02135378c6e8c9a72b1def2b7ec0e37bb87ed1e35f) 6592882 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 3266335 (Fold.box 18 0xccd17277bc6db2f72bcfcd71b20d8ce39ff5bacf2eac6c9d8f1b07b4cc387d8ccdef02c2d5efef751c3c174b58d2c7aa2d3d5e7ede67e1daec721c6a2f63ebcce770f47bac03abfdcceab1b75d5e5f0364dbfd3577bd5e06c73cc3b23b847baa62c70fb1b47338bb4e170f47) 9883381 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row960 : ℕ := (Fold.box 19 0x63514c0aad818faa3c16f14cc6c59d4962f6bd605c2e7431812fb1a7a6ab3ad2761b6993561064cbadb595bc933ccf061df4d871d9924385d170a52d28ade63b2d2e0664bcdb329aaf52eb0172232b7e919900b495f63570c6aea09c5b9d0e69224cc9cdab5b379b66c29ec9809ce5eb1a82)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band960 : Band 960 row960 := by
  apply Pure.certified (n:=3269017) (m:=3320497)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 3285017 (Fold.box 17 0x7146bb9ba247ccab26550c48d66c2ee27a7738596fd9556fa65772938a3ddcf14dd0713ac48ee0ca965a78f09448c9f4f759a99af74d7b26c00ee717d2d3e969f49f06258f0b448e9f486d69d8323c7862542b124c3b9e448be9bbf1e287d3332af23c4d064a) 3241268 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 3301017 (Fold.box 18 0x85bbdb81479f5988937fc622f0c97ae9cfba76ed2238370f2de7b185bf9ff4882cfe0bab82c4e173b7fd8ea60585cde23307fe16824285d760b7a9a9dd7cc688be1c3f98baf5ac418bc49dc097cd95db9982d0dff90a96f646d679c220b599aaae46de7cde9b80f88c9e170e) 6430453 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 3317017 (Fold.box 18 0xbdcf2df59b502e68e4c99030388db942d36abad633edcb7c36d3d5c9a271ac2c9a430f6cc0c2b328bd284f864db7f9f3e75bddbb336bcfa271b16e466a9805c3c3b31eecca66df3dd29dabc53c0bb2f6f9bdd96dfdbf62bf6df5c67e70f23c9e7b4a9dc6aaaf6eadb6a2bc56) 9694744 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row961 : ℕ := (Fold.box 18 0xd50636ba8d519b496bd20ef4886bdccb8306c0aaf2597b7cab542dc370af6eabab433ca4daf4b30ced8063a676dae7f5498e68ef6b38c0aeaa4d4ec83b5f8dcf15b6043d80b7601fc395fe080d7f5330c3d20936b2bd7c3f4866d7e4b7755e3abf4954cf3e2f769e674f3d56)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band961 : Band 961 row961 := by
  apply Pure.certified (n:=3320495) (m:=3372787)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 3336495 (Fold.box 17 0x7b42cc4924ac96bf68121c08c1d581257175673ab058f0af68a754d3d9f97796f67298ab31e1a1c11546792bec6756622af6848127a917e6276def663c64670a338319c7755d551e5d58eb00d7b36b4d7577acf6996f7bc379e4b0d544e86f746725a69b312c) 3173287 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 3352495 (Fold.box 18 0x83b760f2086aa6328d75225ebeb80d16267180c72031c6388a0ee26c525e0286f309e01886bf5eb9a8c8a66cc380e0a26788995df7797afa1a557a0ff202f477f4a3234899e60f2480c8a61188c70deb7577ff603216f345e04480c42264a86b42499183b92036c869ee1ae1) 6376207 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 3368495 (Fold.box 18 0xbdd73261ec69bb0f77badff0e92af5073d76b22eaf73aa94e30307a675abcf4a9512eb82c0dfed415bb0af5551c69ef2639daf730e82b231e5f48db2032598b7e731ab9c98d31a91b7feb9af1c9776eb39bad9b0e72c6616f745c967f3d62d52e33227bddaebd76cf4670361) 9489195 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Ext
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Ext
def row970 : ℕ := (Fold.box 18 0xcff7749e5be2b2e4f5dc973a537b92cf2131da2370c78cfcfb8706be2f7cd1fcd76f20f1c5e3f3525caf27af48b68aae3ebaef8f5e45c5c237cabd51b3402aee7039130e19d73f8ee6c13173ee94e70d3ed260b53a0d796b2162d282753fcd4feed037d79fb2149cd6fb5e81)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band970 : Band 970 row970 := by
  apply Pure.certified (n:=3821863) (m:=3882055)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 3837863 (Fold.box 17 0x7f7f3aa61c0e0cc0970403aa85ac84c1dd89bba8cb9c0bd093b60ea28d01e9a6b7a784a926421fe11137356b2a64415afeeaba6608bfbd5e9c7136c7f8842505ac66b7a084a4ade5dd544e07960ef2de79d542c1cb7a65381a5e99cb79d89b5b589e128afef5) 2739556 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 3853863 (Fold.box 18 0x75145d42a6345dd4277515a0711634858d1277a916e5060b95fd0e60b85b58b7514982de68715970875131e8d0633b54fda5405de8a960be1e89677a55f3018968e07546ff71d4017cbe5c9e781c71abad65cdda14175139d422779e1ca0b6fff99724751adab7b6867a071c) 5496340 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 3869863 (Fold.box 18 0xa520a9e8a985fa8a38a7abef9d79d74a89fdacc766b309d6a2efd49ff43037eaa2f66b87a018a7fb9aa2f6dbad9343638888e392a8d29864ac732b1d0e7685c8a52d1a6b440a75f3aa4829e53b6e768a39a504a9e37af4328024a7aaaa892a7a323906b1d1a75dca7a26bd46) 8205438 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row971 : ℕ := (Fold.box 18 0xe32832992d439f32c9bb25b6e9ac7c7b0ad8dbab32923ef82714a7eac678c42cf3a73cfaefafbaa8cc51ff46bfe5b7382c3e34e6e2c9d6b0396bad44a700fdc7c073caad42e732cee81034696bdb2778fed43f75ab5ccc8f3cbed427f6489b12d7330ac53bf5134c7b9b32ea)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band971 : Band 971 row971 := by
  apply Pure.certified (n:=3882047) (m:=3943187)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 3898047 (Fold.box 17 0x7375c147d91dabee55f6bbc4221e30dce8737b3ec5d7dc4e6f391a732355ce10dcea9bab2fb79b9c6b4cd8c9b373d1ce1aa0af5f65c14820a4ed2f38293b74116994b4c65f6834be19198fb1473843c3fa0a34bed6697139c1969a2fb06647843cb5f620dd09) 2769103 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 3914047 (Fold.box 18 0x733e5d72c6e3f5b8de5537daf1a6bc7586f77abedaf3070bed86ff89d31aed86e4b5b9047d59deb085a385aedd75d1de107824415ec2783a5eb467acb97d0f6bcb1a4f670bc19acf6e369aedc64355ff2770ca5b9036e4b5b8d26bbd5a51955359b918643a1eb336bc99c30e) 5419337 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 3930047 (Fold.box 18 0xb8f7abc5eb17ce94028e79eb210a017a582eaa0da9441b17d23066b9262c5d09d9ba9e2eb1a72da1e95fba9df8b68feda03ca7fa57d2a50feb270b1916623d989c28a04a50a2b1c2b8ece93f58c10ebc71a794eb201aa0c29df6a9fe280487f8da8a53a27ce9e85939d67660) 8173494 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row972 : ℕ := (Fold.box 18 0xe96bee169c253eb02fc98f73a06d8272cdbbc70f388e7e4a639ba5b358f1c3dbfb8b574eebfaf571bc48b72674cc01f08c3d5db7573bbd48f3026e991b57a6d361eeb1cd35eb4422d35670957dfc733a6fce6d743c4c71473024d356f125bcc0337e2fd0e530870d347f5683)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band972 : Band 972 row972 := by
  apply Pure.certified (n:=3943179) (m:=4005283)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 3959179 (Fold.box 17 0x71bca78b1da96b1fb71b03dcf177aed97a71bdc2bfa15fecfaa4a2a3664d9f6ae3818a713b5518b52cfc262e3317358b98e3695dea3b541c7210120808bac821b2fce36a76a5bb55a023d14ca62e7b17296416ed6067da38d859f3cd98671b9aef8963e68a6e) 2660567 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 3975179 (Fold.box 18 0x78e419e3873f456d11652bdbc3e62a7580e55b561e3ac7b621c5cf5b3cd8acd5dcb19e8978eada8735dbe1bc206a1219e7273eada8516797d94c07b5ddbc3e6c99d77006eff5ed516c909d9b787ad9d9c26c8a5cfb060391bc257174194987175da84b717e16d2d679216cf3) 5285019 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 3991179 (Fold.box 18 0xa02324504a772e13ce9d93a7698a26aa140a91502d8feb3c9a93d8876124efd98a229d94bb20e62d49620e7689a278a6c71ac51aa75798a468039c008ab1829da124ec6a27f6bb519d9969417b15b2b1a59639e93db9ffda804aa00ce4eee9d9b693a396456316aa4de66bf8) 7851429 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row973 : ℕ := (Fold.box 18 0xc8e8bc80fe35b39787c8cb3103bba5cbb4f5ba81b7097b569f7a89d7593234aabcaf8d9cba5e32ce5cd9c7540be115f2d2edea8b707bed10336d6dc3bafc76cdbb3a0d9c1a0f3674dc46770aec3f0f3687e0f1b196fdc1d74006cdc7336e2cdadb7a3edc3c35df5fba5b19ef)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band973 : Band 973 row973 := by
  apply Pure.certified (n:=4005275) (m:=4068357)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 4021275 (Fold.box 17 0x74d4c1b7198ecdff15c7ec1b71ac5f06e879b0bcd795e6acc6f663a35894fd14c2ca6633ae3ad377cd6256b1d358e9ac62f34679ae37fadfa4ab9075c82358a54b04d6367e9ab7fdd2438b8fc79b5abd2598c2cc7a79b63f42dbfe4e9a06fed3f44dac34d62f) 2631862 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 4037275 (Fold.box 18 0x749a1ef8a68715e5c35c511984e6adda0cb377049ab9954fe5d247722158e5b5c399a1cf63965b50c611e1d2446fc05982476ff5ab8774991ab8b7230971376fb71d24565fed7afd72325b5575c4a98e4b660f571366adad7b146fc55a1ec6ae79b55079689ef8080ae9ab87) 5302873 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 4053275 (Fold.box 18 0x98d071148ac0beba489b17e46298ca8ef48e98d2e801887b5eb076a26de761e8c85ab9ec964d645ef9fe46b077b0f5e899cb5c567ffda9b5e8008a9b6632689d9aeb9f4a25ca6c6bb0f8e9370963ce62cfa004245b8a267a45e7a014a6ccd9d9627681a9b72c40cc91ea89ab) 7965876 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row974 : ℕ := (Fold.box 18 0xc82e333b6d3d7b3da3d67535965cf5fb6bfae987b59cbebd4f0394ca6933d10c36bf2087ccd93cbe0c372f466fb77e3892fcf47b0413c8117209bbe8f733bad65b333a6cf3077fe4ca86f3d4ac0fb359d5ca8bb6c46ca7d2ca76c5c6b3c9cd8c5b5972d1b178996ca6bb630e)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band974 : Band 974 row974 := by
  apply Pure.certified (n:=4068347) (m:=4132425)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 4084347 (Fold.box 17 0x73023bec57f52efab7c9aab225f27ca2f781663be69cc00bfbb64a4ad8897f6ea2f75b11bbe85df0ad2dd6968324f9b8f2c9515fe0bbe856c1ad2d25fd9397e5591edc6e5fddbe4d97f4b0c58696a2b219f26099616977afebda598c938697640b29591f02ce) 2596011 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 4100347 (Fold.box 18 0x7064d9b8c58805e7df6e0a5a4dd72d2d61e87c5ddc19a79f056b97620c9ae6f6b9b99b4066d0dd4bc693bd91d564731d47b693bd9b545fae19b725adc1b8046931dc18e620a9face646f1a51f587fd9b8e6dfa19b3b694214ec6647b97e9f6b97db7e2778fa0e205d46191f5) 5181882 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 4116347 (Fold.box 18 0x98cf27fcd8f2c68995a97ba630ba4c1e62bdb3106af55ae3e60d408a76e6cab9d88e6c819d7c2e8839fec26c898cdeacbb59d8ba62fc8cdca6c99918c67fb5a6ffe893996596c27ba4a1e895b965369c599fe9275f991a85fa00966ae5951a969e6c9a98d92a6458cd4e9c31) 7738179 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 4132347 (Fold.box 18 0xc5d1333b6d3d7b3da3d41835965cf5fb6286e72ab59cbebd4f0394c80c33d10c36bf2087ccd93cbe0c372f466fb77e3892fcf47b0413c8117209bbe8f733bad65b32a32cf3077fe4ca86f3d4ac0fb35061ca8bb6c46ca7d2ca76c5c6b3c9cd8c5b4ffed1b178996ca6bb630e) 10202103 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row975 : ℕ := (Fold.box 18 0xc76677172e105f55a9ea82f7b6acc3779775b716f5eb3d0c6b8431ce5a31433decb70ab3ea74f010cd090742ffcc14fa05bc9adb301ac74af7151c755b1db0d7b574beacbfe784e5d325b4bd3ce6174304b932af7f3e13b3bcb7c9a534c52bdfa70acfc9a5b68f2d572f0a9d)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band975 : Band 975 row975 := by
  apply Pure.certified (n:=4132411) (m:=4197517)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 4148411 (Fold.box 17 0x5e59af2c97976bcbf631a3afb2105ad91667c8acd19c50eb3475e5f33ed5c510d901713e318792dfed90767d2b18cd40c2a9e35e5c281a1667ee2756315a81998c4eebe184182f2cd9f2cbcc054e7b1889eabb08304b83b8a017974bca359a8420b1c4e2c623) 2490551 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 4164411 (Fold.box 17 0xdd4469ed316f9cd58e1fe75bdfd39bc424dd486084b3d1dba7ac11160927883b822bd8a45e2eab8d9950aca876ea8b16c38b8aae46dbc8f16e1a7e2cf2e5e26b29dbd6d6e6cfe537b4f7b9e58a97edbd7b9b1bd6efb7a3e7a07044194cac1147cce7628394e3) 5101503 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 4180411 (Fold.box 18 0x98c52504ba211e6c84b4e567f94a23eea4eb967127eda942067f2098b8e50509fd663d77a6d920e948f48275cb9fca66c8a965ce759791a9e9181965c259cb9d6ae62ba8d06aca46968723d6a98c0e7f22838f246baadecea4e198b0e6c7c8d01662d48f5a27fb49fcf6340d) 7585014 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 4196411 (Fold.box 18 0xc512b5ed4deb2339bce387b5f7dc9e3b84d7b4c334c15d0c6b7193c9b2b0ae4d57c70ab3e8212e51fcbe8f42ffcc14fa05bc9adb26cbc4f735eb3c2ae30b12ce667429bc50337b96ce7e32697c9b9f3066b6deef7f3e13b3aa19c4fdb4c52bdfa70acfc9a5b68f2d31f3014e) 10145030 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row976 : ℕ := (Fold.box 19 0x66b50d20eda8b4b19df6599cd8f69759d3641e621ccd69a191b1b112e57c12d47119fbd364135c6b0cd8a5a87cb64b85fce4cd9897f27b2caa658f8dfe998d22b643463490d46598d45348326a322c1f2591dabae35781c4e257d91d836dfe658d0cb239e02e2b4c4712c0db6f57f8cc00fc)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band976 : Band 976 row976 := by
  apply Pure.certified (n:=4197501) (m:=4263615)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 4213501 (Fold.box 17 0x5ce2b31754e689dfa663330c84f188cc5f618c2e7018664c31c53a2ba0f9f5b0cc6c6f79b56e960fb04254efcbc6193bc4cc644a4eba0fd863adefa5ce32c215d066c31d6188b31d1bdece8428ff6bebb598a316bf4ef9ac201ab86a73274283a111e30cf183) 2516277 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 4229501 (Fold.box 17 0xc2b05cc0b2fcd6057c2c5e3aee51218ed6b978df046c1078ec3b96fe604b555f8ed2be26e164eae27e242a6f2f197ac0717c3fbe00e60732ff7a154cbeae3a4b1dbd97f3cbf6d82270b1dcfaaff05763fb1d57f4d2c74563ab37a4b8548f11cf887742cff4a3) 4982734 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 4245501 (Fold.box 18 0x8ad3a3df091c4618bb9419250627a87e7e8e863c646eb91c1659967aaf67e8e9b12e59c18d3266c138f6169aac8acc675888d1123ddf888426c2791c727ea1965aa7e49966ea50479aff2222a98b6ad1d0b6d3e9a9a9afe29ac18f6be3ddeab3adf3edab40aa3bb94266ed8f) 7425688 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 4261501 (Fold.box 18 0xcb1f72cbccd7a2ec0ac453b3f30af59b3649bd5973ee8c443eec84aaecf3644c8fef5ae9b68bb2cfecb13f5264bb07711b9bafeb1129c8d4b6426bfb1b51e0c447b486cbfc2b2388cfcf2f575c20d792b5e958f6ddfc456b527dc1ef6ec65e257a9944db7875b69bb313dc53) 9901822 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row977 : ℕ := (Fold.box 18 0xdc88783c9ca4873b29d59df0deab81933289dc69b4d79d12b33b7fdedab7196cca7b4d9bc804f5f5fc81430e0ec116ae9e3d5a5f5f88f59478447c13af324eceb632024d130f04e9d7fd28f4bda1db20a4aa777837bd7ecee036c5a93a8d0bef274465cc8b35704c80af3247)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band977 : Band 977 row977 := by
  apply Pure.certified (n:=4263601) (m:=4330755)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 4279601 (Fold.box 17 0x7b7c30015927a9259524fb24d56de0c943692fb4955b71ac92a8495a92a5a4c4adcb5b7626e256ddeb70156e632511803cadd09b79bb749b71ac018448cadbd5b70cadd176ea324f15b7aede2600529249a4ba925d56ecb6e3d125edb7b649d392915b94c022) 2411801 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 4295601 (Fold.box 18 0x6905d9aae5b5157f4c646916d355231da3fb5fdb9765a66b91bf336fda99187646ddaceb622316409646ad7f764fe496d445d9e18884821d5c88b590f19ab95b3799acb66b9d64146477d7f76621d5a4294da157f4366b4d489a4feadd19f5b42964315d991b63d622356d49) 4805288 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 4311601 (Fold.box 18 0xa1c4a6b7d8afbe47159410a22d27b0c6507b9897e503d9664e475fa41066b6d9f70a59718d422592191d1a472f7d47235069418a6270b409a873b86756595b8f6ba2c0c98aae501598af9fe93964d23e8c767826b469ae5e074481d86bdaa8f77a4723940d2901b8f88a5947) 7245621 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 4327601 (Fold.box 18 0xd381f4da3c14270502cc976e9d0af12f0569d36332059c824b0e5fda5774476ca65f3b8fba7b7444cc5d26e9f5b8106d7d6cc9f32960e5c973c12b5f2afc27c36def304c5e8efbe3d37a27437cc93ef384a3b274d54ca636bc1bb81f78dbcba6f33258bcbff32e9c14630e2e) 9674602 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Ext
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Ext
def row984 : ℕ := (Fold.box 18 0xc5b7f4f80cde0b4753c7aeb80a3da0976092cbcf74f7eb75db47b1cbd9f3f06cba433f1acfd8b3f1fcdc0f2f4ec7b1b2f2fcbd0f88b4c5b871eb9c1a4b7079c3926e5abd1e8726b6d9f732ed6c197ee55dcfdb76854c5a8b3726cdd1780c3cfdb33f87da1673f18b3567373e)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band984 : Band 984 row984 := by
  apply Pure.certified (n:=4756391) (m:=4831297)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 4772391 (Fold.box 16 0xac3cb469ac459bd1ac4ac4d5d53acd0ad531939db465e59aa40e7b0083359bc99bc8a3f9bc8ebca4a4089bc8bca6cd14d53aac30bca7c4dc8b758b64cd098b63ac32d5388b5ba3f8ccfbb46fc4dea404b477c4dfdd68bc9fb4778b7093a0cd13) 2179238 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 4788391 (Fold.box 17 0xbc4bda0e2c0315ff8b00f6032f01bf8917b840d1da28f1178a9b41dd5ec26e0f476caff94fd1e7eb380c6b8305c15e7ef39963bc53d1e0ec03180dc977c47a06f15757b2a7dbcfdbeaf61166cc478623c68f3f705aa7e1e0346f157789cd0be51db68ee9602c) 4338581 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 4804391 (Fold.box 18 0x82cd60b288f02e133980bf64c7386e9a755e80caa33a6706e22bd98f00612fd7c995f28d8ae8213097eade23ad82c6a1b6c8aeca1bb680c8a02dd7eb8654ac7ea86029c84dde02b984cd5d20f88d35b94d88eb2548f7aa320b2388e3244577ebf62bcd8f0f9faa4727261356) 6530256 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 4820391 (Fold.box 18 0xa9612bdbcb1876bdb3a547b0f50b9a5ef74dab6becdef94f72de6bb9a2ec597a735ed5e0b3826d5ddaf636d643a547ec5eeb3866ff16ab68aad5ea95a6deb9a535a8482b591ebd79b78caad44ad59e6be9ad7270f4aa74b2bdb8ad6d32fc9b3862ce2fbdbe2cdbd9d122ce06) 8681424 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row985 : ℕ := (Fold.box 18 0xd695b3aa7d28cf527dcc93f1220ce9c31227b874b3a7fcca83327fc481f829bdaab74271c68e37aa6c696b4a74e2b473269f0a4f62a3dad06da29cc9f32a45daba782e7dc99f72f2b88232232d0937527be8c476b19d6a5ba28dd2b5762d7d09e33323cc84efa66daccf2aa7)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band985 : Band 985 row985 := by
  apply Pure.certified (n:=4831293) (m:=4907377)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 4847293 (Fold.box 16 0xb1acc9e8914cb19e996b8945997379228948b9b7a982a995a992a179c1c2b1ab915fc1c4c1c18129b1a3b1a6c9dea993e226996ca9829149d1f1d1e7b9aad9fa81289963996bb1a6f230e21dc1c5996fd9fea99ba17dea249157b9aef244b1a8) 2176569 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 4863293 (Fold.box 17 0xa94fd6aea94bd62ae8d19d095ec5453a46890b58adec531428ca53e58a6ae5ad5a93a136dcb3e951f6287c16d52a1ac59572c0cda44a93eb51b5260cd9162bbab53b82f295165099694e35aadc98ee0c3ab5557abfc183dcb2aa51b93219921d2a5366cf82e4) 4321162 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 4879293 (Fold.box 18 0x7cc0a133a80b4a0b187eb29cab482c75e2b16a9da031d86c85fb0a66ac23b2c8cd52030576b26234d7cc0202f68ed4a03088cd8e2b4e92f11baa884c19f2ce90e463b6c86c465b816ea45ead87cb9e032698e7e3b9488caa433d88dda535e86c5a3b9a78af9caf692f0a0b41) 6462870 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 4895293 (Fold.box 18 0xb2b66cb19b4a7edaecb2aa69294a4c268a9c92962b2f8aec16b2f39ca5b1303b6cc2bae6a2aeaeb25a4b76cadbc6cd2aae5becf2d327c0e7e6a95b2b76b2b1b8db30b4cb6ba6fb5e96a0692b5acb2ecaf9c8e16f384b4c33031baad92e34ba8c0ec388a8a7272e4c0e5a9b2b) 8675279 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row986 : ℕ := (Fold.box 18 0xd14fb9436bfa0f262bbfafb4d6ccd46b5ce8e116ae661cd6f6def2c3632cf06cf49b4587cd68b2d59c194f4d3ddd33b6d10d947f3585df47b5d56c985ec70fbd9db8c99d741f5551f2ce74555db30b05fccf6038514cd5af3553c16f37c51bf73b5507d366f6cd5d345b555a)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band986 : Band 986 row986 := by
  apply Pure.certified (n:=4907375) (m:=4984657)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 4923375 (Fold.box 16 0xbec0c6b3ceaeceabc6a7aeec7f319efbb6d87f27bec2a6ec8723aedb6f44bec1aee79ef5a6f2b6dcaeeab6d4bebb96fed6b1becbb6ce773a8f18c6b69ee9b6d3aee8bec49ef97f38970dd6a78f239eff9ef2b6d35f649f01de85aee1aee7aedf) 2093939 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 4939375 (Fold.box 17 0xa6b45b46aca755562b6855b47a5af73d73ae9dc56daaaa74d4f8adfcd62e5ad36524ae9a4f5baca35456fba7bdd41eda1364fbc6785f3a2f9c34d1fa2abe139aba2984d1ae935d3deba41259ea69ee73123ba13d7186eed35964aef3d7bc26d5f3aeca45651a) 4215575 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 4955375 (Fold.box 18 0x7ad5612f076ebe1ad584b7a12f576cb60acd84b61d34488ab1e35d6ee55cb927cb760b027cd09b3e37ec8e1aac8c9de2aaf8e9a602f48eade22c386b3dcb7e76da63a968a9b622c78c98212dd8c971db4686a66526872e81f30f6ced5f33e6ce7212b588b5e0b187cd0a22ad) 6332387 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 4971375 (Fold.box 18 0xac056dfae9a592b065a62c6cfe0a6092cf9ab7e2a68ccaa1d6710e944b66122b3d22cfcfae036a00e9a562b81cbdd06dfc9b9e36a063bde9aef76aa1fe61059e35edff2b3f06c033c5acaa087ae0ea78b2aff970782adf42907a983a2cf9f9833ab80cb20b2b84aa622ad7c3) 8458490 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row987 : ℕ := (Fold.box 18 0xe38c3020dd7e1b3050c85af5f0ddf92ad3aed9c6f30e5df94f4821d01f776eace0db47dddf9275f31dbd37196bcc0fae31fc450728cce56836e5ed5e7f1171d3d03211dca3a7385ab6b1f4054df8c74078be7b776b5d603f4f8ccc13b4f95cc29b193ac271b19aab4be7292c)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band987 : Band 987 row987 := by
  apply Pure.certified (n:=4984655) (m:=5063153)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 5000655 (Fold.box 16 0xbbd29c80bbd194bacb7a9c85ac2ebbcdd3509c8dc3a19c85db1fc3af94bbac32a460a454d35cc3a794bc9c89ac28ac24a45b9c86b3fb9c8b8ce29c8794b2ac2b8ce9b3fdac29ac2b7d30d34cb4049c86850e8cdbcb6f9c83cb81bbd98ce8ac23) 2097674 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 5016655 (Fold.box 17 0xc351d3f9efdc328e4bf77d3fc2cebd57d3b7addfb26ee2d7ebbabf55fba2904b4061abe653fab0d7f407688c8ce26a42454ffebb7a4e25afda928f7908bd207a80ad389a80fa55f5abf2f86969850dbd3b4bab57b7908acc2a2a01b405ca429d9dde03cb5f8e) 4162609 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 5032655 (Fold.box 18 0x9050deb6c8a7a5dbc480c9202c78c609cc7f82b82128e82b6229c58886e398b7ccb9fb00868c21251905a5f3577118dcc606d38deb858e555d41b7ed15e39a76efdeb6b80b11f33a694f20ab380b96222a7309a1296924720a88711ba19f97ae1dcc4d6f3e21a4e6b3ba29bf) 6248854 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 5048655 (Fold.box 18 0xc4a267eb0b13ba9d899ddaeb511b1346504cad5829e10ad57eb545ab67ee41da19daad4ab50e2d413bafc27edb9f9d66f309bbb27ec4bae46bcaeb13428e1ea57369dbca771a9dc58a422ad7eb6fa69e2e93fb2eb9db71ae9dcfa37f6bcbfab51e8e219600e86d6884daad83) 8276891 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row988 : ℕ := (Fold.box 18 0xe1fff8f26b7cd7610cef4873360e3bdb3b04d47b77fc5da30f3ad9c909b0613c177349d4bd6c39e54ccc96fd59da4077f85d0ad3054dae2cf23c4c52cf0d34c70032bbae1f27689bbf76afd75d664351f4c9083144ad0bbb3abfd281b1c0bdc2db0595da2336154cebc70cdd)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band988 : Band 988 row988 := by
  apply Pure.certified (n:=5063153) (m:=5142887)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 5079153 (Fold.box 16 0xc0a6a97ca97f925dc84fc84da1beb139b8f2a1c39a1292699a18d7bdb8f08ab08300a1ce92619a12b8eca1d5b8e5c09ba1d18aa38ab9a1d29a1eb132b8e49a17a1d09268b139c09da1c89a12d00ca1bb9a1d8aaab137b1319a1aa984a1cb9269) 2045362 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 5095153 (Fold.box 17 0xc804de35e76cf4303c801d68e6b4155a3cbc7b5c47695753b5aa5635c566b47524548a76da612860505a1bc7250c76d323432d86ab4ce6676bf5a2782cfd4a0310833b68a18a472c6865b713fa18e4912ae2b94308a5634afc7109b7131a18cd4a22b43b3b63) 4111873 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 5111153 (Fold.box 18 0x9b85a21497709a026d91ef9ebae8c1d202ba7ec5e382d865c5dc2b7ccfe121d80ab5dc1171402199e78f55a665866c5eb8f7ec05ae596b879dc107709deb996f59deb9e95beddc3478f69bd7b828ddebbe7cd09bd7280b75d48078f95c50f84889e40e78f8a0a477ae79ccdb) 6130747 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 5127153 (Fold.box 18 0xb63d2ef619b472b1ffbfbae845ab24766d8da6d4ad0ccb4276aa40a6cbeaacba30567c6191aded879a8a3e652eb066ad824a6d326587845469336a6be28444a0f4ea2ccb819ec8cb9d3862ffcb057eaa8aa6ca26552aab22935ca10aa7c3fb06d65e2baa95ee002a4e365643) 8196018 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row989 : ℕ := (Fold.box 18 0xd4daf356ed2eaf4c3bbc6835391b6c46d40ede56f62ebb8c030fd7d8b5b2e6ad312ef17dc7b673d47e9bb2ea5bd8b636ab2c9bbf26b3cd717905ac3f63796dd8b334c6dd8a4f80ead6df34c27cb6af2dfcd12bef263cb8374c30cf47eae02cf37b6aa1cf48b816bde64344ff)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band989 : Band 989 row989 := by
  apply Pure.certified (n:=5142885) (m:=5223875)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 5158885 (Fold.box 16 0x901aae7d8889ae7471ca97ac902c901accd09f4b97b771c397b2bdaa97ba795c6a37a6e4c53a9f53b610bda1b61cae7dae72bd97bdaaa6e697baa6e6a6dbae70ae799f4a795c901ca6dfae73a6edd4669f47902597b1b610b612cccfc53c9027) 2009886 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 5174885 (Fold.box 17 0x8fe1cbc1e306345af8fd9534a621673e0bae405adca4ee12edeb1efd1762b8a51fbc9efa516cf049145b1ae31dcc8ac81d54d8a2d5dcc4230cb63eaa6a0d71ce6d196b79a2df534be305f366fa2d5dea727c6354f19b4447f3a6cf75c779f1bdccaed72b63e6) 4038703 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 5190885 (Fold.box 18 0x77105b6be6d9e9fa9e6bbb9dc5f67fb9be3a7cd0627e571701be15844f1ebb67ea95a76e7ad45faa18bed9af3e86352208680981eb9a7ea62280473519faa77ae61f337771a2023080901fa946da05eb597ea51fac571799d51b7adb990e5716e618f5735e24dc9827ca0245) 6009143 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 5206885 (Fold.box 18 0xa608a8925a0596985f96f2e9fbe8d90a72a3a807ea7a19ca6e88feabc168215abbf6363b98e469877b72624d16a4462c5d89ea7a72e2a61a701fb98e3ebe0fa9deaa012a4356d497ada9a98679c99e90aea438a6b88a071a6b6da7f36182ea2466cd4ca257ae417b172ab6a5) 8077383 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 5222885 (Fold.box 18 0xd4daf2678d10c344c0ba8975391b4e5acc93dc7835b70b6e17085cd8b5b26efd312edb0cc21a326d6e7dc6db65d4f8b6ab2c7dd31f38cb92b8164c3f63796dd4f5b44f2d4e7771f4d500744acc7ad72dfccf4d2e36dc7c5f44b5cd692a687c99b76aa1cd69f7275daa6b3d84) 10070237 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Ext
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Ext
def row1002 : ℕ := (Fold.box 18 0xd13c35156dd7e36fb7d76033890ce2a70d74cc89319b9cb0fb6fb2dd74f13a2d5da30d2cc7fcb63bce538f5708d2b077009d453344f1cb13763a8c982f2c21e09235d87bd1ef3284cfa632c33bebe6c9c9d752f6fc3dbeeaf49ee3b6b6feed75875117d12d34abdc988f4b39)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band1002 : Band 1002 row1002 := by
  apply Pure.certified (n:=6301195) (m:=6400425)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 6317195 (Fold.box 16 0x8e7794a375ae88429ad99ad6820a75ad75af631d8e718e7675a4820f883b6f7b94a48e82a73888438841b39d8e789ad6821094a66f7b8e6994a4a7385cea9ad875a97bd682127bde883d8e7075a39ace9add88408e76a1046f7a6f766f84b3a0) 1679049 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 6333195 (Fold.box 17 0x9475c40c6830f102991604bc6e38eaf13f7bb53dd8e456716597bb040f128322f12d8b2d4726e6a97102a7bba4a3e239213b787bb848aea13e909f5a3e547279a49d28ea8e37bdda9fb42deb288134721a0778e4f0a703c8ade457b22bf7bb042799fb313556) 3387033 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 6349195 (Fold.box 17 0xde6769057549f8b6bde67e7807545d979db63dd67ef16f9aa3cd1f4645d754b17291c5b4ea953c3a39190c2996a97b2f9baa62d51170b9f0a61852dcf07ea95ecc5fa423cbd567732ccc34777ceefe466360954db3f0f5e907b60f591abd1f55caaf609f97f3) 5021294 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 6365195 (Fold.box 18 0x84b62565d8c63237868deee00568f6c6001c8625e1eaf7e8822b4790ece18ac89521ffea831f64a25941da00318191650538de8a1f2a8acde3dd6862ea18b08dede2b6d7535a1f1387b86064a7e799dafb8945637868de0dc8a7929a63dc384b421f08862da1ec684aa21907) 6676628 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 6381195 (Fold.box 18 0xa4e72b87cac92ec48fab0da8d60ac8b26e7ba034e9951a0416a5eab5b6a80edae1b661ffa03deb881b5d66a5bda65bed734b2b1a99c2ac836b877a34be80efb2b82be938dbbe9391a65fea5b29b98a4f78ae0f6d0cfb120e4f86b761ee34bab04eac07a96ea9f89a1caebe97) 8283860 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 6397195 (Fold.box 18 0xcb20b38ead8e9738c2ccb0b0dd3c1f3efb21c05270d82c67b35d61d44c6f51bcfbf2e26dc36834b4fdf1d72c48cb0e3579dd145b204dc1eab4520c7fbf0d99d5e23451ab88a72033c67d713c7b71c6bd93ce2a34b20da67ee24ddd9b75780cfb67203dcb11b1ffec67b72696) 9930903 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row1003 : ℕ := (Fold.box 18 0xcaf132b70db8530da8e02137a4bcaec74409c7d9b4394d10076869e1a4efaedd714b5c05d89d3503ccc7932b8dc96137aa6cdff76e50c95035642db9db8667bd6536860c65f73d65d705b3183d7127197be02bb500cbbdbf5be7d289f5041c3516fb3fdb94f49e9eab177472)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band1003 : Band 1003 row1003 := by
  apply Pure.certified (n:=6400423) (m:=6501217)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 6416423 (Fold.box 16 0x862b8c3c8c3d8008862280066dbc800d73d88c419e8992528c41618b9e8f79f292539e87800d67a573da925479f286235b7e86289e8692528c3c9873800773e1862767a7986e862486239250800c80116dc1aac173d586248012925a800d9255) 1634299 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 6432423 (Fold.box 17 0x8c14be6de17e912019223c4801f3371e3573b23e6fe3c87245085fb385123c90ffc295304a9be240cf38c6da3c91560bb71207678a4912a610cffcb82f34f2b20bbacf1d860139d7648a0f9b6952e478d1ff90ffc388ffc7931daf305db85fcbceae60e92447) 3287934 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 6448423 (Fold.box 17 0xcbc4db3eaf2517927e102e76272ebda9c8b05cd9bbb0ad3bbfad4dcd6a6b5fc79d84d4e4e8ef6fe7966d7bc82ea74eda0dafc8ad4debf67781fa9add4d86a78ad9fd60b6cbc6d9b0f2f338b51daf3e5e3af2457311c5ace8f0ab55f6cfee0ff6150b77f5a9c7) 4912554 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 6464423 (Fold.box 18 0x811fdf21a8724e0a6b9047e22b2841b222d081079e6028427247288ebf9c78e8bbe216928a3a635008726604378291e472d87232410177f0222d1904ea3aeb811de22ef7e0bdf7f98426204208a36de61a9654a109c841b616778a2f622db7c805dff885ae610758ec5e28dd) 6578126 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 6480423 (Fold.box 18 0x9c4b65ec8a6d827d1eae756bfad9f4729b879f36e82f1a3d9ab3d3b78064656a86d6a775b2f9ea7b4ab5de7cfa9f3eede18ae62aadac9c27ec5d3a56f6bfbb9ac5eadcd9dbda7cc4a9dfa88f7ae70e64dcb788a9b759abfa953aae69aadb29aaf65ebcae6f6a768b6042cbe0) 8200900 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 6496423 (Fold.box 18 0xb8e76e94ccafc2fb9ed71c34a31c36870decc055b1379c378f324bd89febecdcb0db1fe4d41ab2625c1f3b0176bd5ab689dc7fc34a3bc1cbf2027d11876254b76233243bd5ab0748cafef0d70cc8cf016eda28b1ff2b2d733dd7ce07b3230bbcd6dd30ce0db0dc8e02bb5661) 9825832 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row1004 : ℕ := (Fold.box 18 0xdb27b3117c336b6105e298f9026db26b5ae4d6ae3489ed0b7b54d9d82cb18ebe101b6673cf4a354f4c7c9f2522d0d1778cacf4cf24fad3ab79072c0433310cd9a77194ad3bb3435bd0c835ae3cdc5b54cad69d74eb3d3da39088db3134ea0d82fb1ee8c645354a4d829f48f9)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band1004 : Band 1004 row1004 := by
  apply Pure.certified (n:=6501215) (m:=6603597)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 6517215 (Fold.box 16 0x90177e166c0f7e148412841184149015840d720c6c0d9c13780d600a6c0a78129017a816780f720f900aa219960b840f8a1796136c0b840b720a840f9016a217900ea2188a159c168a1778129c1b9011a2136c0c90187213720d78168a107e0a) 1638211 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 6533215 (Fold.box 17 0x8ce7c1f3d8bbb07d586e3437320fa107e198dd3bf31df9f13cf8cdcb5f45eb8efbc992e54c735c7c101c78ce3cc7523f88e3dd7df3c7f2dbbacfbce7de1c1f3df7c737cf89e64f7220fb11fd277f3c37227b9725d095e4bef1633a2e3d983e141f3a0fa0e9d3) 3267800 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 6549215 (Fold.box 17 0xd199e2cea62d1af13d48e674aee6a9a32dcba25fca74611a32bcb95d6ce6f2717f32d19f6754ae681793fd79068d3b2e815560c2a5eec6286d1971ecb8ce1507523b9d62d49368d56fe9faf2eb3b1dfd1b6a93d908d19edfccb466b6d3bb0abe5caf0a818526) 4899510 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 6565215 (Fold.box 18 0x851c60e51701c65be48c8ba203f850fe2649821fdf65b880a21a578219dfc1988026142a86976147d7c19608458b0fa38478814dea5b7c23e3249731e602618b0520261869562c658c8e20e978395dfca480946085989a16444b8b132024f851b9ea5e7a9adfc79868e22c0a) 6510465 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 6581215 (Fold.box 18 0xa74b679529544eccd9ad3debac2b1a5ea31ea153e8506a2c7e9734aa3ba6d07aa2fea8c9a8c5e9157a439a8519ad3f6d2d2a5cd27ef7a149ad8b793d067354abb727351a7456a34aa5d12915c9cdaa797ba144a9111b1c32c124ad43296e3a45265b5699d1a794eaa3a6b4c9) 8141839 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 6597215 (Fold.box 18 0xcae070d92b46972bbbd547754f4d53b34336c7e0f1356c1eab13b9cdd0ee98ecc4932553bf02b2599bbf2ef5c6cae674f5ac66b70d4cc4deb553eb176701aecdd0aefdac7e471fd6c1fb71fafc4e3f1996c94bb07a8cdeeb31cfcc64b136bc66daddc8b481f1971c7e231f88) 9752623 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row1005 : ℕ := (Fold.box 18 0xd074770e0d4fa3708bc9037359ed056b3012dc32b70c2dc1830cf3d7c2735e3c33334791e4fc747a3cd8232ffbdab1f5355d362b3c0fd072b531aca9537c0ac1bdb1e9ad65734192d64df4d61d36db99f5c1d9b1877d37537697c79a34183cd7f799a0d070729e7dc36335ed)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band1005 : Band 1005 row1005 := by
  apply Pure.certified (n:=6603595) (m:=6707589)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 6619595 (Fold.box 16 0x820ba57aa58093bd704a58ab87eb820793c299a887f3820799a487f2763182088dd793c37043820793c281fe820587ee87f0820399b25e8f820787eea5775e918dd7820987e5a57c93c3704d8dd793c07c1f81ff820687eb8205763482117c20) 1649157 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 6635595 (Fold.box 17 0x84d0ce35e7d971b55731c3b02dd8430f848db0c3e39e41ee64196853f761d8450f897eee426c60752e63d87c942672077509a881df3f7561f40e62a7321bb0b21364f1f97bfc3dfea1f0738e387c9b523a1353272c7bf63c819eff11b568da6b3a7a4288fdd7) 3196250 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 6651595 (Fold.box 17 0xc2906b9f768dd9cbbadefdb5b6b7d161d8ce5e6b9772d6f5606ce64dcdeedb13852ccb67de5c715d75be1bcb6e8a4b0a4396cec2905b652e73390beb6c0de553161f90c7d435dfd0f50e1ae86c299d6f6380039ccbb0e55e5330a479cc0cb68557b3398f6d93) 4792283 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 6667595 (Fold.box 18 0x818da29b1904fe0c33744e1d7107ba49eea688eae2995818c5e2d67ea8df49172d961201903f6006a83009f46c8308e120e85f52120d85f6606217bb520bf572d99fa7088e75fa658bd7206368d4f24717830a5dcf28a67e066777409dd0e7d2861dd47d2c5d7048ecc20049) 6367989 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 6683595 (Fold.box 18 0xa6232a49faf0aa7b6f947f64c279771a7549ac0a6aa5da334e80df9edc67554901f27584b7c1e8ce5a79626f5aa628e8145a62768cfe9d6267b359a70298739481e63d2a91aa75509ede28cd1ac096d96da04ce4c29aa98ab0249a60280f19be42c7909be7e6959ad8766f7d) 7948921 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 6699595 (Fold.box 18 0xc356330c3cac6b1918b49c70129bbf02f5c4d08a32acfc3522e425c4d12ea1fb615ef5f5d66a701b0bc062f5b0cd9430d61c6456fbf3c1e0eea2fb9183249ab1b56de7ac7c530174c072b0198c4d9f3cb2b631aefa9c7cc33c49b906efb8eba8d74ddbbef2ae3f4c943efba2) 9523046 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row1006 : ℕ := (Fold.box 18 0xe46031dbbd477f402fde9d38078d8b6b62a3d2e4b5d15c1a4f5787d5d57579eda3b3349fdff337480ca4c72924d5f8f464bd45d77466d756b7a11db7cf068fc8da751fdceb2b4c40c31d70c36dba7b1d84b9023630ad8d3b7a18da39f4643d18eb8b5eda28f3458ca50734d8)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band1006 : Band 1006 row1006 := by
  apply Pure.certified (n:=6707587) (m:=6813217)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 6723587 (Fold.box 16 0x7a3297477fff8009a2ecae936e8d746374617a27745c9179745e91747a337a2b91797ffe85cf85d291769d217a317fff6e8d85d45d1b85d385ce97559746974c85ce6e94974c51756e92745e8bac8004974285d26e917a2d80026e8c9d198ba9) 1607237 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 6739587 (Fold.box 17 0x9429c44a616b1112b9150d4475d0e8f41b7a0ac15e5f3bf112f771fc164a16a0e8728899472e5dc96f413971a47365f3bb0b50888bbb961ae00e2ba7a0a4b90a2df4f9fa7cf4bb90e399edccb6b86bd07a45370b5a889744499ff50f410772435bfdf3f8ee5d) 3177987 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 6755587 (Fold.box 17 0xdf765e5b3210b739cd6ccf2ae709af5688b3f2db6dab8a9796fbf8469ed3721367ddbcb9eb5facfcb67dcce20642b6fe23964ace05dfc76a1415c56b9be642cb0a07908bb6dddb6c7214361fdab39e704366b59c1ecb2e62aff3803b32bbca252b3ad005738a) 4767208 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 6771587 (Fold.box 18 0x8f839d5e08b1f5d5d58e0ee4f9680fbde134784e1fe2373f72041f854f60fb08c96de134855c2325f7b31df28189badfe7379c421b308b1d626a6727eddb6e7850215917b3fe325278535c458810a5e6dd73f1e09da8b2b61b378109a1b2e855762c80826bdcfad7b3ae03f7) 6334976 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 6787587 (Fold.box 18 0xaf36a435ea680a4ed9af336bd1ba50166b88951f28881968ca82e89dcfa82fca685a6b88a680e8ea09c55a6006a96fe6bf49c5a6ab46a50d2ab3d9c4825a369803a88dca0b72b1209ae864320a7f125a24923428e6ca7fc68e83a7f1671aaa0b86ab4aa67065fbf952927740) 7872476 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 6803587 (Fold.box 18 0xd048ad31cc0606ea19d043b3b99c1c170c8dbd5f7127db1dc312a7bee0f0d00c1d5ede87c62032424b635ae444ca7eef035b91a32f85c8fd723f8c317ac1b3b7a2b189dc1c870d21b0772b061c621ede63ad86b12b1c79bf12c7c7932ea6dbc08f40c4c7822de42b639eeffc) 9440186 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row1007 : ℕ := (Fold.box 18 0xcb67f4fbdd56df1cf8db06f1cc0d9a93a53ace51f77d2e50fb3f25d9b176ccfcfa9b1744d99334493d28f366a3c5c1b27e5d570f4a77cfb77221be66e34fccd57578e72e7e272dfcd123b5017dc9174470d3f8f1c6ae67ef2d92db16f3392d844b38c6e0b96f4f0d6be76636)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band1007 : Band 1007 row1007 := by
  apply Pure.certified (n:=6813215) (m:=6920509)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 6829215 (Fold.box 16 0x784c7e0978506cdb784f8f3a94ed9aaa83c194ea7e088f3d7e068f3a785072945ba5671783c083bd5ba76cda83c5a069729155e89ab08f339aab7e0a9aa9a065897d897aa61e78498f39671e94f25bab729483c183c25ba883bc784f55f06cd3) 1563290 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 6845215 (Fold.box 17 0x72723c15219defbc2782bbef3e030b01898677c4a962542fbd68950c7865d53712a17544baa3a02fd129b726abaa5230c518707b00b4e8e256ae4eb867e3ef1e5e8523d37b06c4aa6532cf6047b0c337ee5320df1678253c13df78ad3a680b7bd849d512df20) 3118556 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 6861215 (Fold.box 17 0xae505b71b14bb7eeabf72de4f2fdebb24ac53164047592b8a5ec806eb282e6d57ef5b9afde46709399002b3fbda02320438a78b40452d7f14e36dc5d09c5fbab205f7957bc9a6572f09a76dc4bf774d26b5975511ec7f9dfb732b694b67c24755bf708f55c8f) 4693478 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 6877215 (Fold.box 18 0x766fde5408076201cb7c2bdd9f281e162f6f7c31e29a684bfe01d581e12519877de9e5597c20df6417c2d212db79465c8c083539fc407efa5d99284bf9fbff7f1062f4d862c9dfc17951e01e38799de54183491c886890dde50684b3212be878d9ce3d861c5c8be7ab7de516) 6244468 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 6893215 (Fold.box 18 0x987da7325a282a67f59b63a3a6da1182c2fd9b68a9b28ab0fe8fb6a3f02c31495aba5c8b9e2de95259fa527eaa987d24597a289273729f9ce566ba28ba73339fb3aac27b22825ca09fa22846ca565267c99cd2a4b09a843a72e1a995a733aa284e61c9a27c63fec9717672f7) 7816477 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 6909215 (Fold.box 18 0xb4cd2e463bed2acddcc02fed34abed1b2e92b7b871217cd0aafb4ec5e9f1db2ba78ecdccbbe970667ba8b311e0b6372c7d4ba99af007c1962cd54c8c32efbfc481739afcba1ededfbd5cb00f9ca33edeb3b7b72de3eca3cade72c8b8ed380c47dad8b1ca1ee94dcc023afad8) 9344270 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Ext
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq.Project
open Finset
open Multi.Third (diff diff_eq)
variable {k u t w v : ℕ} {a b : Stage} {f value : ℕ → ℕ}
structure Link (a b : Stage) (w v : ℕ) : Prop where
  current : Cash a w
  former : Cash b v
  zero : lane32 v 0 = 0
  q : a.q = b.q
  earlier : a.earlier = b.earlier
  low : b.y ≤ a.y
  high : 976 ≤ a.top
  monotone : ∀ i : Fin 128, lane32 v i.val ≤ lane32 w i.val
lemma due_small (h : Link a b w v) (t : ℕ) : Cmp.Small a.width (due a b t) := by
  intro k hk
  unfold due
  by_cases hl : k < 128
  · rw [splice_low _ _ _ _ hl]
    exact h.current.small t k hk
  rw [splice_high _ _ _ _ (le_of_not_gt hl)]
  by_cases hu : k+(a.y-b.y) < b.width
  · rw [truncate_read _ hu]
    exact h.former.small t _ hu
  rw [truncate_high _ (le_of_not_gt hu)]
  decide
lemma monotone_weight (h : Link a b w v) (k : ℕ) : W v k ≤ W w k := by
  unfold W cutoff
  split
  · rename_i hk
    exact h.monotone ⟨k,hk⟩
  exact le_rfl
set_option maxHeartbeats 2800000 in
theorem covered_in {D : ℕ → Prop} (h : Link a b w v) (hz : lane32 w 0 = 0)
    (hu : u < a.q-1) (hf : Good a.earlier f) (t : ℕ) (hk : k < a.width)
    (hd : ∀ p ∈ atom a.toBook t u 0 0, D p) (hd' : ∀ p ∈ atom b.toBook t u 0 0, D p) :
    ∃ A : Finset ℕ, (∀ p ∈ A, Witness a t u f p ∧ D p) ∧
      Cmp.lane (due a b t) k ≤ ∑ p ∈ A, claim a.toGrid w k p := by
  unfold due
  by_cases hl : k < 128
  · rw [splice_low _ _ _ _ hl]
    refine ⟨_,?_,h.current.cash hz hu hf t hk⟩
    intro p hp
    obtain ⟨hp,hf⟩ := mem_filter.mp hp
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := atom_spec h.current.toSound hu hp
    exact ⟨⟨h₁,h₂,h₃,h₄,h₅,hf⟩,hd p hp⟩
  rw [splice_high _ _ _ _ (le_of_not_gt hl)]
  by_cases hj : k+(a.y-b.y) < b.width
  · rw [truncate_read _ hj]
    have hu' : u < b.q-1 := by rw [←h.q]; exact hu
    have hf' : Good b.earlier f := by rw [←h.earlier]; exact hf
    let B := fresh b.toBook t u b.earlier f
    refine ⟨B.filter (fun p => a.y ≤ bin p),?_,?_⟩
    · intro p hp
      obtain ⟨hp,h₄⟩ := mem_filter.mp hp
      obtain ⟨hp,hf⟩ := mem_filter.mp hp
      have h₅ := atom_height h.former.toSound hu' hp
      obtain ⟨h₁,h₂,h₃,_,_⟩ := atom_spec h.former.toSound hu' hp
      unfold Witness
      rw [h.q,h.earlier]
      exact ⟨⟨h₁,h₂,h₃,h₄,h₅.trans_le h.high,hf⟩,hd' p hp⟩
    refine (h.former.cash h.zero hu' hf' t hj).trans ?_
    rw [sum_filter]
    refine sum_le_sum fun p _ => ?_
    by_cases hy : a.y ≤ bin p
    · rw [ite_eq_left hy,claim,claim]
      have hi : k+(a.y-b.y)-(bin p-b.y) = k-(bin p-a.y) := by have := h.low; omega
      rw [hi]
      exact Nat.mul_le_mul_left _ (monotone_weight h _)
    have hi : ¬ k+(a.y-b.y)-(bin p-b.y) < 128 := by have := h.low; omega
    rw [ite_eq_right hy,claim,W,cutoff,ite_eq_right hi,Nat.mul_zero]
  rw [truncate_high _ (le_of_not_gt hj)]
  exact ⟨∅,by simp,by simp⟩
set_option maxHeartbeats 2800000 in
theorem covered (h : Link a b w v) (hz : lane32 w 0 = 0)
    (hu : u < a.q-1) (hf : Good a.earlier f) (t : ℕ) (hk : k < a.width) :
    ∃ A : Finset ℕ, (∀ p ∈ A, Witness a t u f p) ∧
      Cmp.lane (due a b t) k ≤ ∑ p ∈ A, claim a.toGrid w k p := by
  obtain ⟨A,ha,hb⟩ := covered_in (D:=fun _ => True) h hz hu hf t hk
    (fun _ _ => trivial) (fun _ _ => trivial)
  exact ⟨A,fun p hp => (ha p hp).1,hb⟩
set_option maxHeartbeats 3200000 in
theorem apply_credit (cash : ℕ → ℕ) (small : ∀ t, Cmp.Small a.width (cash t))
    (payable : lane32 w 0 = 0 → ∀ {u k : ℕ} {f : ℕ → ℕ}, u < a.q-1 → Good a.earlier f →
      ∀ t, k < a.width → ∃ A : Finset ℕ, (∀ p ∈ A, Witness a t u f p) ∧
        Cmp.lane (cash t) k ≤ ∑ p ∈ A, claim a.toGrid w k p)
    (prev : Paid a.toGrid w a.earlier value) :
    Paid a.toGrid w (a.q::a.earlier) (fun t => diff a.width (value t) (cash t)) := by
  have hz := prev.zero
  have he (t k : ℕ) (hk : k < a.width) :
      Cmp.lane (diff a.width (value t) (cash t)) k = Cmp.lane (value t) k - Cmp.lane (cash t) k :=
    diff_eq ((prev.raw t).lim.small (by decide)) (small t) hk
  refine ⟨prev.base,hz,?_,?_⟩
  · intro t
    refine ⟨fun k hk => (he t k hk).trans_le ((Nat.sub_le _ _).trans ((prev.raw t).lim k hk)),?_⟩
    rw [he t 0 prev.base.width.1,(prev.raw t).zero,Nat.zero_sub]
  intro f t k hf hk s hs
  have hg : Good a.earlier f := fun q hq => hf q (List.mem_cons_of_mem _ hq)
  have hu := hf a.q List.mem_cons_self
  obtain ⟨A,ha,hi⟩ := payable hz hu hg t hk
  have hd : Disjoint s A := disjoint_left.mpr (fun p hp hq =>
    (hs p hp).2.2.2.2 a.q List.mem_cons_self (ha p hq).2.2.1)
  have hm : (∑ p ∈ s ∪ A, pay a.toGrid w k p) * E ≤ (Cmp.lane (value t) k:ℝ) := by
    refine prev.bound hg hk _ ?_
    intro p hp
    rcases mem_union.mp hp with hp|hp
    · obtain ⟨hp,hl,hh,hy,hb⟩ := hs p hp
      exact ⟨hp,hl,hh,hy,fun q hq => hb q (List.mem_cons_of_mem _ hq)⟩
    obtain ⟨hp',ht,_,hl,hh,hf⟩ := ha p hp
    exact ⟨hp',hl,hh,ht,hf⟩
  rw [sum_union hd,add_mul] at hm
  have hc : (Cmp.lane (cash t) k:ℝ) ≤ (∑ p ∈ A, pay a.toGrid w k p) * E := by
    refine le_trans (Nat.cast_le.mpr hi) ?_
    rw [Nat.cast_sum,sum_mul]
    refine sum_le_sum fun p hp => ?_
    have hp' := (ha p hp).1.pos
    rw [claim,pay,Nat.cast_mul,mul_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self E p
  have hp : 0 ≤ (∑ p ∈ s, pay a.toGrid w k p) * (E:ℝ) :=
    mul_nonneg (sum_nonneg fun _ _ => by unfold pay; positivity) (Nat.cast_nonneg _)
  have h₀ : Cmp.lane (cash t) k ≤ Cmp.lane (value t) k :=
    (Nat.cast_le (α:=ℝ)).mp (by linarith only [hm,hc,hp])
  rw [he t k hk,Nat.cast_sub h₀]
  linarith only [hm,hc]
theorem progress_reuse (h : Link a b w v) (prev : Paid a.toGrid w a.earlier value) :
    Paid a.toGrid w (a.q::a.earlier) (renew a b value) :=
  apply_credit (a:=a) (due a b) (due_small h) (by intro hz u k f hu hf t hk; exact covered h hz hu hf t hk) prev
theorem progress (h : Cash a w) (prev : Paid a.toGrid w a.earlier value) :
    Paid a.toGrid w (a.q::a.earlier) (advance a value) := by
  refine apply_credit (a:=a) (take a) h.small ?_ prev
  intro hz u k f hu hf t hk
  refine ⟨_,?_,h.cash hz hu hf t hk⟩
  intro p hp
  obtain ⟨hp,hf⟩ := mem_filter.mp hp
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := atom_spec h.toSound hu hp
  exact ⟨h₁,h₂,h₃,h₄,h₅,hf⟩
end SignedReflection.Reciprocal.Micro.Joint.Seq.Project
end
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq
def row1042 : ℕ := (Fold.box 18 0xd1fdb9a63d630f624dd137b5bb9d6ecb3411d61df47cfd6f275855dfffb8a1fe0df37948d88e76fa4dd9a75f31dbd7b975be0def8d0de1a8f7959e013772f4ca94744a6cc3bf6c51e35337d29d6f7f340de4eef5f00dbe9b5f4fcb6075f17d06af8d2cd8a0758a8dcabb521b)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band1042 : Band 1042 row1042 := by
  apply Pure.certified (n:=11772183) (m:=11957569)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 11788183 (Fold.box 15 0x91fd313a62852f0ac8d313e7d0c5af7775314a480c5a9ac873e8697931c484b5313ab21cc4f84b95916b20c25aa5e33136628e0397e10eee62d74c50b327591ab214fa284b52402b22425c98a159167d2f77391ff66527d0c8ff) 952149 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 11804183 (Fold.box 16 0x87f2a274988691e7a91e9f2698877e03952f91e691e787eea5c89f269bd87dfb8b40a277a2789bd587f3b30c9f26a5c39f278b449bd8b30d91de815087f595349f27a91eafb78b4691de95379f2b9bd18b449f2fa5cbc057a277a27b8b4591e5) 1884387 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 11820183 (Fold.box 17 0x685ebd4b1dd20cd7970afb9fc5aecec0316efdb4315c2a4d0bb7f8fbfc71ea62e1426a0638561f100ee8f759d4318dea5ed416774ab4309f102fbdb6368b1b35a822e7ed72533e225d694c6d76d55b505ddd2af52966b9b92b9f10af1fa73fabad21b562eb3d) 2804372 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 11836183 (Fold.box 17 0x8968cf7768f8d162d90134a81e2c5f02498cbac23ce5aa9196c9d4d52c6e6e8f372a8b104cfcaaa0933f1984e56eca826323659d4a4c25696394b2787c1c65aa46bd2365a3e2d7bde542902519b99c9ace8f9d3dd984774809e753930c3a0964cfea4029373d) 3717940 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 11852183 (Fold.box 17 0xac0ddff7b3b236211af6bde4e6c4275eadb7a152bd6d179654fc33fe8397065d7fc1b103df22b41d18670b60169e632dfb7296cb7dde4b7349f7ff2adb357adacab97fcbc9d56ab7af9254102c332daff2ffd18d0ba8c35b02eec05795dc33c5b04ac4297c87) 4622663 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 11868183 (Fold.box 17 0xd54177dbfb859b474e27dec503552999ffe0d2e82936917be4aeacb7a59bab25cb8bdd80f06f7bf0dc50cd3aafdabfbf03c4faec7272e47f3bfcbbdcb5ce827b5523d22eefbafe7db7cf38ccee919ed1eb90cde606c9b8ef9b38399c871e28a6f9d76257d57f) 5557412 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 11884183 (Fold.box 18 0x8004a35058925a002381b3df65b82809d8898283dec5780e19f9868507a3bac8c6de10a87e6261de0878361a9d7f39a48f2885560d628507a13f88fbea10db7a3fde5bb7b18a174d8b9ce42627e6d5df138ac3a0a0a836161df876246038b80e72176c81b92140681af22e5b) 6471533 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 11900183 (Fold.box 18 0x8fa0e7a0997efa66059711641f29566e2421907b6315a92f524bb09576e83fca0f9258f9921b26cc39db3e590e914da948a9cdfe69689b37262d8a376a592889dc2450b8910e700d9e8228aae9642a1a3fa020658ec94a32699186932526b93cd66ce29644255c393c325c5c) 7396231 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 11916183 (Fold.box 18 0xa352ac23ca9fc6a463a504a8a26a5d066c57a6a3a7cd8a502e8d56a6b1ecf7cb162eae52a69f2bed4b2372a145a775ed2eaafbfabb77b08c6a135b30dea7ee9e5fe93d59befaa7dab2342dcbba50866c4fb22e290baa9f96a7f097cfe9deba5db2bba8ac6b6a48aa9192a490) 8306266 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 11932183 (Fold.box 18 0xb7cfb1e07bc03aefc9b3c4ae2a9b7d7eb475b97ceb7d8b7dc2d574be767110dc5e06e954bbedb03acc510eecacb8ab70decc5e071dcec0f02f670c371ef9e1aec3ed21db20faf9cec9f7f1b02b8b3abe43c5d9adc1dbe76aecc9a833ae607b56cafd35be72af335bbf32e2d9) 9225174 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 11948183 (Fold.box 18 0xc9d1379b1cabf73142c69773138c83630306cc4ef103acc5232405d21a762e3d71033e6ecc4bb41ded3cb734b0cec3b6cdad7e135f47d494f5becd715b4873c267f20afbff933e8bd98434f63cb866fc78d7daf313ad21ab3189bf1db2e0cc5cab5252d073f37f6d13a32e24) 10145327 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row1043 : ℕ := (Fold.box 18 0xdd51b7ef7dd4e388cdd941f6ba5d53db9598de3274169d53439973d600b61f1cab972af6d53ef61ecda267723ed2d3b5bb4dd6037847e64275851d883f7ed9c91bf6bd6d7a0b5f2ed520b6bc4da1f388d9d1357623bd45d751a9d7ba75809de2173b01d955b3b02cf8bf687b)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band1043 : Band 1043 row1043 := by
  apply Pure.certified (n:=11957567) (m:=12145873)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 11973567 (Fold.box 15 0xa353055e591c15589311261d65c7e0a35960ca0aa54ef688b126a24e4b229647399ef5e3e0f8fbf53bf0ff41568932eb3e732c7dfa3592c91f08620161ff60d2c19c7df893346ba0ab47dea3531f79d664b239ccb1f7e590c7df) 904847 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 11989567 (Fold.box 16 0x85dd9cb1891e92e492e48c5e8f9e9ff6a9c185de7f51bd5685d392e88297996d92ea92e9a33e8f9e996ea33a9cb6962696268c5d996d8c62997499728918b38f723e9cb6962e962b996da67e85d7891ea67d9cb2829185db962c8fa492e7996e) 1824362 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 12005567 (Fold.box 16 0xddd2e45dca47ee1bd74dda8fda8cd416fb34c3c4b6b3fb3dd747e79dd0c9e117cd8cf165e123e452ee21ee2aeae5ca48f4a1ead7e79dc3c2e463ee27ca41fb3ab9eae11fda9af162e45af4afc6fed74de462d0d2d402c3c2eae0d40fbd41d414) 2715914 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 12021567 (Fold.box 17 0x91114a2b630b935ad8f70c6e8a51411ee99ae2c205e10135cd888eaca2be3dc1326b8f714e3ea57f1256591184d6f25e6f11dda7dc4d6b271e50b548f7a4fdf216a74c8d88e0cafce57db2bf1a15a4e3fe169d28a2a2fec6196512f0b569e1ac8889fca91ba9) 3627899 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 12037567 (Fold.box 17 0xb32ddc09eccaf8065ab0fde76ed9bb6ce4c85ed313eac0daad3ab095e79ea5b769a6be8ddc0d2e6e16ce0b33661bdb0de55618cb98dda9f00d35c90b336628d6a59f8708a7bee01c300cf83aabb5761be69217699cc37dd4b7afa215c93c51957f7ab29976a1) 4526193 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 12053567 (Fold.box 17 0xd6e0ede1f6875cb05d53f711ef7575c47fe3f3682a747cbff30c83d6f82f2e05bac6df006eb579c95c47bd6e971f6fbd1db0f4ea6c6d143829fb0ebc84cf60532de1d824c9d0760339c8fd189d3af77a5f1a5dadbde3f165c0f7be9a738e72ce9cff47dfbe06) 5425808 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 12069567 (Fold.box 18 0x7ee1a0889814fa18cc7e1160bc6848e61242863a9ee6f7d39649b5785fdfed977935fb9580836089c8565628f07ba8e15a588a75e18f83cb5fb9e81575fb777ad6a1f5f7e0a2395d751c60be483c5a29047adb61c2776bcdf5048708de803821f5f83b83c9de80d7b9e60f07) 6344151 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 12085567 (Fold.box 18 0x93eaa52f6924da633d8fdde5cac93eca5ff094cb62bef9173a90e88e38e49498bce235d590b1a3fa1999fa735f8e44a60159c11a3f679a7264c8a93f3e49238965e669090a5a7a1687b8656539661663468d76e69d28bc5e32819667a2bfa93ec638f394c7e2c028afda52ff) 7230633 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 12101567 (Fold.box 18 0xaa8aa9d4ba5b22ad94a274296daa4156a70aac3a27ff8a33aedb3b9fffa8d28a0d0a6312a278a86bcac352ba78a0daaa72eaa9ca89bbab6a69a1da7576903d98c02a0bea40aababc971269a32a7592b74e9da06aa779e5ba89c3a5c228679a68167996a5c0276599fff2aa44) 8120088 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 12117567 (Fold.box 18 0xbc4baeac5b8416fe43b434ee78eb29baf7bebf97ecd6fb4fbf1f05b42c6d767b0256ad51b4396c74cbd2770178b438adad3b785ad733c46e2e459bd20ef44aab4eaeafbb69ab0b6caa70aeae5b9e83018cae92ef7ecb356ad3ffb782ad3f2bf85ab3afb84febd5cae852f7bb) 9034819 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 12133567 (Fold.box 18 0xced4b3822cd3535211cac5724cec5f33451ccee7b0aafc6b7362b8c8523218dbf752edcac2bbf116fce13b452bc456b2b6acbab32e3bd7c5b24cfce0d74e8ebc3b3351cc923f2ee2c03333eb2ca0674205c11c72847c9e731e24cc75b1e16ced5f077fca0ab0780c1ddb2b4f) 9921120 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row1044 : ℕ := (Fold.box 18 0xd1e9b3e25df7db6a9cdc6237797d9e035ac7ddf43612ed912ba473d91bf3e54d85234e01dd1934480d9ee36464dabeb5452dddfb6782d37eb414ddd2937466d85df8b13e535f6189cb8d39457d843f5e28e2ab34e23dab43514dd2baf3e6bd6c0357aadabcb6e1ecc67b813a)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band1044 : Band 1044 row1044 := by
  apply Pure.certified (n:=12145871) (m:=12337143)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 12161871 (Fold.box 15 0x7a36e78e834c38793f51afe1c4bd1ca73941a1e8e438c7a34daadcf343879a6527e2833438c87150e2ed06c05273c327de9cdd39e8d834e7f03eda0d73c78ec1e8e405180a727e29cf36ab80a55b5a9d0c9f79a5d34ba1c5607c) 893291 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 12177871 (Fold.box 16 0x8a3286f687038d6487018d6686fb8d68a3ea83ca86fd86fe909b909a86f983c38d6d80909a458d6986ff7d5b9d7e86f8808b8d68a3e69a479a43a3eab402a7257d539d8083c586fb970b970da3e9808a8d67a7219d837a24aa549a4193d8a726) 1783752 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 12193871 (Fold.box 17 0x66c7b02cdae6ecd8c6d34b8339ae52c3f07207b5cc587e0f0d86ecb34301a7e8bd7e6ecfb1c81b4dcda646ecdb3625ce88d72a685db0fb9e1c4e7407539bea121ba0edb560573b6c55af0c3ec6ecdb9025b4deca5269fc39d21c826da60753db9cedae68ea83) 2677975 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 12209871 (Fold.box 17 0x8a04c432e41cd0d9d9d41c8382481304029d45c69da1b3b3dba9207c902e3b4513fc9540c0ffa61d520de9070c50164ead173b8d35bf65e7b891db593a7d3736a22b3a9881facea51ee4f1a6b953e4b6da2e991d9c93a0c83c66851240d9547483924e952a94) 3568579 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 12225871 (Fold.box 17 0xad34d764708234a65bed8da9d2d4d553fcc20fd69cab4cb9418b06bd7686d4cf53f6b87257646db675a72b6d4d1006db6f5a68b065d697301e9674ab6d7e50b728898760ab9161d6e8e436a64ba07db6c6bb5f60cab86ad9d4ef51560d5ba11dc376d4f17dc1) 4454689 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 12241871 (Fold.box 17 0xc85d6a8ff818b9713ed2bf02db47d793e3e6ce68fb33493e3f8d9f4ecf8b748baa38e062e9c335b33a3ece1f5e35f76199971ccebfeb5af8e7dba5ae05ff836bdb73c746d84bf50232e01bd75db93ea99787d7aa47d9f66b6737b43aa50db9d6e96367e3c0d9) 5369892 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 12257871 (Fold.box 18 0x7a841e6e080f0de0748b53a107a79bb1f39c88249ed4d8019623c97cee5ed507db9df6cb7cf45e3ab80245fa1185b89d6e07e8bdea137753dea07868da06ed842161d7a90f7a0d757c19a13d67c15a06d780eede0a37f561ed4879be5f3ce7f5cdf0827dc320a197b58a03d9) 6250415 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 12273871 (Fold.box 18 0x8c0ae2cfc940f6301c9da6653678cd96434498df639c58f3ca737290d92435a91a4a335591ab233559013a39cc9b3aa2cec8daee39be88d9a30219747e4d0695a827384a4e2a43a08b3ba56c38e68a501f91a9a337c9010e39c288e1243798e7fe39ce94dd250338a7b65384) 7145299 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 12289871 (Fold.box 18 0x9bf46762ea72867c7eacc36963c9e5a282e9a7fe28c879ff1ad61ba32568c8ea3f166ca0a4c22762aa4c2e82fdaa57a82d89ffb692da9a5a67c81a7fe68fdba7f4ac971b598289a29cbca9ff3a180e9621a7246797ea3f3a894e9e5ba7cc09c06e862ea1986a94f9a6529658) 8033313 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 12305871 (Fold.box 18 0xb09d2b291b640ed251c16b6d5cfb237acf33bbdb6c8ebb3033258db56bac8f3b703ec26eb7d3ac272b63e6d8ccb8a4abc0eb241adbf1ad6c2bc14b9792d8f4b8a430901c57c6e8fdab09ae90fb2fc2e597bc992bf6ab56eacc0ead742bf82afe3ac8ebb6422f266b3072d5e8) 8925883 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 12321871 (Fold.box 18 0xbe1a70518ca17b318cce1db2eb2cad131b64cc85311edc478b6836c941f0ec8c7adb0514c94970845c949b24fac8837083dc879f1840c2d9b01e6ca2332b7ac883b487ed8877254dbbb3b386acaca72b6ed39cb053cc6e3b183dbfb4f0885c61bb0ebfc882f3b67bfb9731f8) 9833548 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row1045 : ℕ := (Fold.box 18 0xcc5a37fefd820f50bed828b53e9e1947733ed2ab35d73e24cb5a0de4b4b53e0d4f6379b0cdf436050dffe77331db39f82faceb338fafd504f7379d2a23668ed10b795ead04a366d7d9b1f53cfd5c635d18d1c8f764eda7eb66d1d8e97994ce0c237cc3d686bb272db5a759f4)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band1045 : Band 1045 row1045 := by
  apply Pure.certified (n:=12337141) (m:=12531425)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 12353141 (Fold.box 15 0x919cf0aa46a525197f8f0ae92a4f2784fd3006468c27e8b51495213e4bfdb14b09f2469c8d37ea7234e13f5ef984fb234dfa948d297f52ff62d4bf558b4cbdfa5ff3c267eaae3f97c03f538b4b7be6abe427d9e4d55f6793bf52) 877808 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 12369141 (Fold.box 16 0x8b3697dd8b3c9e3397e17b69a7b297e0880e97e3880e880c9b0588119b03a15d97e384e39e328b3984e47b6d8b3aae05918a9b09918994b49b07a7ad9b0a84ea8e5f8b2d94b87e8e84ea8e5d84e094b1918cb78484e994b484e9b781b12f84e3) 1807083 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 12385141 (Fold.box 17 0x6857b5c119b18da3371d5342b9b470d3e1703e3821194c4da2a703eb42d1ae02e6da736b32971c106d0b1685631ce994c6f9cf6d16ba7eda166c73a66c6c0061a7c4da2d6ea8b4f45a7c0cd815bb8b5c05c0e2da2c71d44008dc0fada2d66c643fb5ed52bdbc) 2680999 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 12401141 (Fold.box 17 0x87e2cbd4a25e31945915ec7e16586d1c6d9ad2c9796193b22b88fc9c64fa193d291897b0c0c7a521928fe8fc1c3f1600013f2f92f04e3522c2d12eb89794ca4238d52c2e9615c3efe2c350fbe7cd6c7e3a77d119419618d1616457138c98328d7b1271ccfffa) 3552185 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 12417141 (Fold.box 17 0xac1c5c5eab6c964deb72c5544efc395b6ab404da032bd036804ba4e5defacfed7187bd7bd541ae3036b21adaf5869e7e01847ab729dd2bed6454b9ca8fa6054ebd2574a1bbe153b06bd1955099de95a00302657ae7b27064486e2eb813caa88ea967222d4547) 4442410 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 12433141 (Fold.box 17 0xd04af263b66f9aa14db59eb49b933baa0cd9c4f00838655a3cce333eb4df4127aa27d83869b3f9979a6e8d694eb49b219bc9aed9c4e9c1f541d971dc6dc7334734b5b38cdce961d8f349f971ac6cfec16f79f1c01edce87727f6d55c027d0487a513b2e59715) 5321036 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 12449141 (Fold.box 18 0x77daa11d3814a9df7b82e21ef22879c9ef2c7e2a6086583a45d2ed88615e29e7c909f8b17bd15df5b83addf24c7bc8a0b677968611ef7e2adfbd97b021e5aa74b6215167bcb9f8aa7fbbddc397eec9d91375785e2a07e2a1f5837ef2a2b2b83a8df8b477d9e37cf87a41ebe5) 6204948 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 12465141 (Fold.box 18 0x878b26369928ce27a59746e2de49b39a3a7a8ea3a472695af2216099a321e3b8b78a4d698c4b227869427634308dd2e50728dcd653d290fea56d88c44a2dd48aad253d68d0d6471d9034a2aab91c062460884ba34339034a3dae8f6b2735291c764a4989e4e7ff79c092340e) 7093348 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 12481141 (Fold.box 18 0x9b2168f47a237e6c95a3cfe72d7a88aa9238a2396794aa622656a6ad38a664e999369bc198d427f42a7bca7f68a168a9eca9f08e9f089fe16ab749befe79079d7a29f0a9cb8e88eea301a858ba16b66c75972d67605a87e68f27a2386b841aa10a8f3a9cb22c80baaeb65fed) 7954929 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 12497141 (Fold.box 18 0xa936ad420b36e6b16fb1e56cd99b9c1ed0d2b2a7ebe24ba7a6a807c0002bdf0adebee09ea6216c73eb763ad3eab0472f34eaeaeeea26b2a7ee0a9b046ec103ade7ee0c2ad26ec466af86ec102b36a6b793aabd2c446b5caed403b1deb09a0bb476d416b29ab0382b837ab46d) 8811436 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 12513141 (Fold.box 18 0xb80f72245c3d72ff93c56df0c1dca2b31598c0b830c49cf926e9acd2c1702b6bd8cf2ec6b75271247ca24b126cc6f0331d0bd87b320ac4a172badbe57b1246be50f2ee8ba6ff0f6cc3d7eff87c243afc55bcb670f48c6fbf1be8c24774b42cc77f255bc303b5b08c710aefd1) 9671632 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 12529141 (Fold.box 18 0xca02f7cd0d501f4a80d760f476ddf3d363a3cf8c35416dcd674a72e32534764d1d737053cad5350b5dcdf766b5d8e2f799dcd23b8972d37577379d112b636fcf7bf896ecdf2f6099d5cb34d91d117b4a5fd10136cf1d9b6f5d75d69238cd0de6af7048d4f73ac34d773b4d79) 10585069 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Seq
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq
def row1046 : ℕ := (Fold.box 18 0xd96439719da2b76ee7c9f7758e9d70cb5fa6c87236c5bd586b783ad27471500d710b5c5ddf9139410d8a478481d33533d60ded0b43aee74ef5000d271f6b81d70bf55f4e50a3408cdec5b8db1dc7f7b613d404f814ad967b7e46dc8c75c5bd4be3500bd968752f0dc7f36290)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band1046 : Band 1046 row1046 := by
  apply Pure.certified (n:=12531423) (m:=12728765)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 12547423 (Fold.box 15 0x9bd91ec9d9d510c7cb0ece9d9d542a89299b76249510a9bdcecea567be578929760e6f74493703950a5f2c5429767344318f034fe69fcd3fa3d941768928e0723d8d746a852ece9760bb3ac140f962567be578f6505d6567b81b) 852238 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 12563423 (Fold.box 16 0x85f498a3797d8c3182d66d0a890e958b82d8b4b176629bc2926c797e798085f17fbb9bc68f4d8c2c7fb698a692649bc285f082dc8c28765e7c99890cae6d95847c9e890e8912a51ba1fc85f082cf8c2b98aa85f38f4c797d8c2f92668f4c9263) 1715347 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 12579423 (Fold.box 17 0x700fb80999adecd7c719d2b95594b0e0285ef5c09b58202f2cf69dc2d2497bd0d9e35a4bb9995ada0d3af620eb74399aecd9f26847367ad9ae8b172639cb2961d936d9eb6210b1cf594bce6667014af799ad84c42371a434eb5884ebde46e8231099ad9ce01f) 2572589 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 12595423 (Fold.box 17 0x8c01ccffa428f14e98c023b1c2171d2dca8438d0222046f30ea875c3cab21d4b0eac88e0492023009246a82a9c603a2ff91b2993c0491ca2ff2ec728752c3aaa680d14ec8f16c2e3a2393340790afc6c36429311c39b904538a10f114d78f1dc6c623c771b1e) 3444638 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 12611423 (Fold.box 17 0xb76c61282d76d6bbfa3454db82a5c57520a7e262bda9f83818bac92c7862b85b5c33aafddd48ad77d750da654d1a4ac4d9627db8f7da2aeb2313d13ac89d19f6f08352f2a973d70c2c4d98191b2cc5a256ea09657fc2545647a9f9571e0afae54baeac1b5c3e) 4328278 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 12627423 (Fold.box 17 0xd03470a4f46efa9b2bf265f8774d05bc5ccd0d755370f05b001cea55a1bf46d39d40d1b5f3bd35993b930cd0c62adb724d90f3dfaeea6df2e198a84c55060557aa5da062cb85e9a1f5fb9d531d351e9a236c1fafd5e465ee48b2e0fb2ebdc97e5c434d27a061) 5187807 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 12643423 (Fold.box 18 0x76cbe007278559f70874749daec7dbbdf7237f4661f8b75fc5eac7791c5af977cf59edad7c30619317dc1e0057784f9cec57e871d81980149eaaf778cdce93778a1ceac864f1d4f979189ea9582646130f785adf6f68012e067481aa1fd3078515f0cb7c371d4ef7aa85edb7) 6068432 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 12659423 (Fold.box 18 0x895523b258df623e17857320f728ba323b1c8d2d6606c8c62628918ae05f6a88c6863aea9672e4db78ec0250ab8636618eb9110a286d9429e1f348950a282b863761be995c1a15db8adc64d748f85a5a1f8892e3e078f856475594f963afc894fa31ac8a1e20c8d8df7237dd) 6919467 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 12675423 (Fold.box 18 0x9c9de7f099d6428b3c966be5fad95aa282149a4a69e24a1fba7be19a4da2e339d60a81e3a51ae919a9e2de88339c95a538da2ce6693aaa892662b9983a754f98baa5cb6a90a666159e25ea0c2a2096a1199d6727ed49bdd28b36a216a72879b0de78a49ca1259b2a51b684ff) 7777324 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 12691423 (Fold.box 18 0xaccbedb7daf1cacbf4a699ea68fa827ad235a7636e1f1b09eecc01a8f127b3fac042c299b85d6dea4af212c5d6ad88a8b06b6d5ea3c7bc41aa6e1ad8bec25bae4cea9c1b9fdea6ccb22dee48eb6112fa78ae5a6c5b6afe4ecbedb244eaa01ad8b6bf84b0a8ea3a9b6d3ecbe1) 8646723 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 12707423 (Fold.box 18 0xc192734bfc56d30045b473eea46bcee30061b53d328bdc18cb1f1db919ebef6bcf230650c4ad3256fc0d3f222cbe766d7f9c888eeda6cd2f2ea96bb65b1262be752f08bcaeb6de33c62f73180c4af353bbbc34318d0bf48f12b7c26dafa08b915efd13c3206ea74c4adb0c84) 9492971 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 12723423 (Fold.box 18 0xd652384add4cbf5345c55c73d47cf5fb4a28c3d736013d1b035faacc506f95ed02834d03d96d3786ed0f7765cdd02331b9ad971324fae1ef73a82cdd6f5603d3f9f4076de21b2e20d9663720fd4d279d83cde0f5f84d27f35f92d66873a95cdd5b3469d408f3d72d96d34a00) 10381432 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row1047 : ℕ := (Fold.box 18 0xe2f6f2171d85476aa3ccf1b6741dda8f1843d78935e4cd796745f1e18ab5e7ce54a77ccddffb77fb3cdaf76d78d5f6b76a9e478f7c6dcff1f5865da9df48dfe861b6184db5473d00d9ea357d7e180b2aa6e3b8b583ce851b7ce5d90ff674ed916f4904dcedf82a8dc2273cd3)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band1047 : Band 1047 row1047 := by
  apply Pure.certified (n:=12728763) (m:=12929215)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 12744763 (Fold.box 15 0x997532de7e4c38099710e0e96e4cb96e7f704265bbd5f935126aa7e5c384b821703e037ba52623101d1d28469880e701c634a4693c47101c1d27c9a69f96f5821c452dd74a10e0a7e6cfc9749d01d1eb14695abdaf589eb1c385) 872052 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 12760763 (Fold.box 16 0x902883e37dc3aec996489021964b77a1684a9f7e902886ed9648964d99589643abc09c6d7aab748f717483e47aad8a0780d2964390219022be2980cd80cf86f09f7b717c964a933a8a0486f086fd995a7dbb86f389ff96449c6c83e38d178a04) 1730458 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 12776763 (Fold.box 16 0xdcaec11dca49f222d9a2d06adfc3c427c10fd9a7e2ceca46dfc0dcb4e8f0dfb8e5e9d695c732c737baedcd5ec423be10be0bd99ce5dbd379fb62d684c428ca4aec03aba6ec02d381d06cca48cd66d9a3baf5d06cd686d99bef14be0cd382ca4d) 2595620 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 12792763 (Fold.box 17 0x917fc29e62d7135678b65c1dc633b5045d86bfc73a639cb0a7a9491c73a264a122fb992cc367214ed13a682274736a2129076f80a8498363fe916bb9dca47f8e14f307719492bbbae64a91ce389d8c4ea23fe32f3d853b4737a39b310a28fff4362a2d870a84) 3442492 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 12808763 (Fold.box 17 0xb00854f0abfff6f6fae81d120ec6475ceaa854d67eeba0f4dacc0d858c8ed8a56937c0ded8032ad996c34a3be5d5a6a77f4a9ca9e15c98ac03150bdc26ed8c42a78959e0b4a3c978ae4e54dbda9e7d8c2eeae56943a6d2536decc4b56deb31dd7feeadc94aa8) 4302368 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 12824763 (Fold.box 17 0xdabae4f3b525fb288d192e67af465d8db2cced6438758a790c4e87cebd87773fa32adf5de742739e1bb7fc3c4eee374c319cf5c860eee4f27e57e7ce580ea4cf1555a927d93bdbc4f6b118dc7d312e80238363c1b6c9e4e67db402d99f7d322e80174c5d90cb) 5156472 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 12840763 (Fold.box 18 0x80661caa07a495f8987989ddffa7bd4dcda877fa5e31d7d5b1dcea880a9e94081f19f2607ca0def477739def4773666019c7c8f9dcec72a81ef5a7a4e9d0bb85069f55a77fcdf54d7c9bdbb38806bdcab47c931e30b812ce07c476761e0057bd25dcf97ee3de6147a4c9d3ce) 6023569 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 12856763 (Fold.box 18 0x8ed9613a38d4c2326585b4e25f28f9a5f5368978626088bcde22e19803e417a95b76417991296291686702384a811723b699360a19c584e8e417c8984a0a8a98cd247808b00a3b468f9f2043a936ea0da08bc96383995b624dbc84e8e19d08e13222f28e19a38368a45a28fd) 6877899 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 12872763 (Fold.box 18 0x9ecd64d5e9ec46723394e5e68c9a050238119c76675089aff268c2ab00e875ba66d28d6ca2a1a8134941c6750d910ae6f0fa4d9a568a9661e875d9d43e4a58ab082906b9c78e6be5a1daa687ea4e76507aa292e8124a7f1690949bb3262bd9d43e5fb7a055681219e05a5fad) 7731956 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 12888763 (Fold.box 18 0xb102a8d18ad2eabb07a34faae95aebaa7ddbaae06aeb0aa2beab86bc73ad032b352ecd27b352aca09a8976abada33f6b7e3b8936a267a6506bdfdad32a9c49ba346cd1eaa212aea8b1c9aa837b96328d2db70eebacab963ad357af6d2ae9baa29aa584b1c82c6efb0fce964d) 8550776 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 12904763 (Fold.box 18 0xc2702c9b5bf5e700bfb4bceeb33c1ac2bd81be932f15eba15ee824cb9b706c0cad071bf6c582309afb942efa7bb7b4b09b9c574efa4db577af791bea02e1ffcae0312d3bd122fd75c4bb6edeac7c8accd4c93e6fd78cad1712fdc320af14bb9516e529c27370faac1a7ed8fa) 9399614 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 12920763 (Fold.box 18 0xd6deef71dcdbf73a43c4a1336e1d2526f0f5cc32b36fecd01721a9d7b73372edcf9f6197d4a4f5e71c62074930c9deb586dd9e3f5825c862f3a29d24d72191e0113556cd0bf724d0d3de345b3d86eb157cdb68330eeddbcb589dcf3c74000ccfef2ac8d49d76166d3d1f188b) 10238111 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row1048 : ℕ := (Fold.box 18 0xdc7eb6007e4be36b9dc0c1395ffe043774f8d378f4517d435350efe02bb299cd804b89afcfb6f47dcd2b5b3ec9dba7f662ad5b078409eb81f7de3dbb178454dc7af1e20cfaff65f2de14365bdd440f86bae113f5d05cfc136bc5c540765e7dbb9b71e5cfb5759c4d8b1b65ea)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band1048 : Band 1048 row1048 := by
  apply Pure.certified (n:=12929213) (m:=13132821)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 12945213 (Fold.box 15 0x971709de4433f7266bf15f644142777ee4fdca13a3f719102f1aa44242788af93a328c9396972d32219fbac278bb513a3de37d79fa32b160de353c6f8afcf1aa4413f748afcfdd1fb9bc6b6cc322122c04277910af1ba13d4883) 835342 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 12961213 (Fold.box 16 0x96fd81d896fb7ed272bd90ee99fa87df7ed190ec87d887de93f37bc981d87ed572bf84e07ed87ed07ed296fd7bd17bcca91887e48de7a30f87e68dee7ecd84db9d0381d28deb8ae699fd8de990ee81d36cb790ef8de890ea81da7ed08de98ae8) 1682019 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 12977213 (Fold.box 16 0xd345be20d64bb815af02e24bd642dc44d335d339c41ed034d943ac00cd32ca2db80fc124b81cca29c728d94baf0cd02ff776cd35cd31f16bc42fd340c725c72ceb63cd2adf48c72cf468d33cd63fca29af04ca31e24eca2bb212c11dd039d03a) 2523012 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 12993213 (Fold.box 17 0x8ac0c61b2491703597ba04c22e30f51879802ec61cdfaa70f6b8636bace23cf3126a81a9c016a00b30f657ba8c6e19e28d1e759cd6479e60ccb39a9833543dda0cb71b779b51c0d563cfd0f6ba75bc55d62aeb0055802646dde36ff126974214257600c71273) 3355262 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 13009213 (Fold.box 17 0xa75055e3aeb73427a96b0606eae55d579aa2c2d525296ff5490aa4b4915ebb39548f9b384fdee97114283a5c05bed67ee16c9ec0e95827ac7358ad4a8c952e5a97035d9cc9ead2dfedf574e8ec0e95767ec13b457d9532d827ab54563979e38521f69d1d4e93) 4214209 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 13025213 (Fold.box 17 0xcfd9ea2876993908cb4b870f2f637d9fa8c54ae66a715238499c852d8d975d5fa2a0bac16062f2d358193c547eaf0f210fc0b5def1ebacf4553e1edd2d3e36970f1b96abf5746664b456f909fe4f0e7ebb1b4fa293bc3be66b345679fa9c240e12371b379fa7) 5061355 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 13041213 (Fold.box 18 0x7b6b9f09c7ff19cc886d1adffc97f2edf0a175639dba673e31db9376279a2617f2adde9b701f1c68673265bd8e6de35f3be73205ffb181779f3ad76e961ae979289c39e6f619dea588f91d28d77acdd89b85f7deda876281d2906f5cdf0a5786b5f0a4731edcc8574a59e4a1) 5892864 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 13057213 (Fold.box 18 0x8be4e2c85906b60e717a9624aac8ca8e4481869ce268982dda147c86a19e14a8fa522382815821a63845f5f976815be41a182da6509294f0a3e918523e5fd18fa0205857d9c6358497f2e117386a6e267e9671e1d978522a20728096e2f8b89a4238898457e1768845f62c87) 6730267 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 13073213 (Fold.box 18 0xa25567d4ca49d2414e8c89e8981a4986775d9651e5f61970fa624595976201e9b9d27a4494caa5c358f97e354c958de8076940ea9e5baaa1e7d639657a9ba79e96247588e10a7158a62865f3d94dd27446a3e8e6b6294d7a71398ecca6b629b976626b8f906593b965366560) 7549797 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 13089213 (Fold.box 18 0xad8a2b316b38de8c039db8ad139b8c42ce05a6022aa16a600aa402ac00a64d8aa8e2b905a777e97f9a2452770aa9b9ac234a47e2da1fb8d3abc24a7866d76bae4667a259dc0eb316b09daa3f8a48d6c4f5b9932b616a3c8ab5f49ffb2aa22acc5eb01ca2fce9af8a6c2eb015) 8375985 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 13105213 (Fold.box 18 0xc0312fdb2c4b6ee58bad63b27c5c632309b5b66c2dfceb42dae8a6c025aaf74bc76300a5b663ecdb1b36e2c4a2b7e6af7ecb962315cfcc39afad0b96e7131bbdf16bbcdafa8eeec6c285aeb98b5b670c95c87f2ebceb1f5ae8b0afa62e8cebd2fefab8b366ee298b8aaef1bd) 9195757 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 13121213 (Fold.box 18 0xce59f4835d8d57330cb7d275a71d39c3513ec612b1575c90af2d35d148ef9f9c9e03482ec54b31b32c3d370637d07e33685cc033516de05834259cd8cb609cce5630356c3c772a65d16cf3321c8587541ed82572a66c55573039bd107187fce53f4242c8447242bca8d32a5e) 10031320 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row1049 : ℕ := (Fold.box 18 0xceb8f3abdd85775b68d27a3879dcd443528ada8bb81d6e07077c17d905f5e5ae65b3611ddd8176a37d034b8197dd6bf8ae3d49c7672cd793f5e1be42d38d84dd6ef9365db4773201de23f6168d798f43b8d62638d6ecf8737ee1da9175e8cdefc38789d60cb5e63d3ebf5e3b)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band1049 : Band 1049 row1049 := by
  apply Pure.certified (n:=13132817) (m:=13339631)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 13148817 (Fold.box 15 0x94bcd6326ac32947cf32982235bb7da0a5414a9a3bb827ceb11ae236b290a09ed62a0b8be7676f964ee52e3b7f94b2b282f99cd59710aedfd947c76788d1296a52e3b7fac84f9e5dc0cd5588d305b5f3d446d8ecb296e0b8c16e) 832316 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 13164817 (Fold.box 16 0x8eb570f78eb276ed7fd688c58bb779e38eb68eb691ab7fd58eae85c991ac76e38bb988b970fa85c16dff979c94a279e38bb87cd8a09494a779e385c782c588c68eaf85c77cd97fd794a785c88bba979d949f8ead88be6b0b7fda91a87fd38bb0) 1657541 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 13180817 (Fold.box 16 0xc125b538c712b540cff4d2f3d5e5c11bded3d2f2dbd6ccfdd5e6ca08d2f5c10fd8e1c11db53bcff0bb24eda8cff9b245d2f2af49eac4dbdec410c70ed5daaf59c70ed2eeccf9b83bd8e7bb31cffdded5d5e6d8ddd5e6c9ffb83edbd8c70abe23) 2500742 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 13196817 (Fold.box 17 0x8423bcdda0aa502508b8bc6852167f1ff28d0e444be57b331c38d07c44ae3a19082d8d0bc4489f2cd0b357cb1cbb6e1090f6708b8f386b6403d1a1c841e444923fe4eaa07e3345c66224508418d0e42ce628531a1d8b8dc80064005170f76cbc74321c56fc60) 3336878 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 13212817 (Fold.box 17 0xa1be4bab2a4935b20b08d578ae92d75e1bb38ad789ed40581b0a63253d5ac2474c43b50253d2e7af9495f9d41def4e86f74952a633cd246da314c72a4af56ca2c22537969bcdd7896c80d4c58aaa85315e9eb96129aaa3578aeaa91553798d55848ab6473d7f) 4168975 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 13228817 (Fold.box 17 0xbadfdd68b3e519641d407e6532f75b9649ce26e947b561dc2bdc6b964d63561d933ad11969fff02fb9054bdc86ff52fd3b8d54c53f611934a8d9f3cc3b9eabef4a278181bad9eac134a257ba6cf9ee70af1501b3f2d5836c3cb3e699f21b07ce88bf20bb8769) 4997796 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 13244817 (Fold.box 18 0x6fe4daaca768e1d7397984dda446fe65d159745d5e32279879f7e56e6f9dd2c80e99d432780d9e8f772d45d73477fe203c070a25dd10739a9cb447bc69d4647394de60b7982db99d6b73de02c79829c28676935eedb6fea1ec0e7bbc9ec027aff1dd256da75e03375125d13d) 5806716 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 13260817 (Fold.box 18 0x80da1f19388fce1b0f8900a24007ea561821860f62fd18846a38c77deb60f5091222151589bfa32b38486620f08600a4a888197a26cc80e020f198cbbe29eb83cda35ad89bb600667d2621b288b349fd82860f623f1854c229fd8cb1e2fd98bf4a26e07f596211588faa1513) 6639501 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 13276817 (Fold.box 18 0x8ed863b379aa9261c1987726ab38ed92530b958667975987a6826d928a258f49e63a500099f2e738197ac66a9493fe6857191cba76549349252d9a44d27681957ae70969875e327b9108664cc97b96414397bc2795f9871a6dbe9ce52768b9c28276678f8d2590d992e652ee) 7473537 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 13292817 (Fold.box 18 0x9c15687b5ab94aa27ba7e9ab1519f07e8de3a670ec306ab99ec037a1fce93ceb2fc684f7ab9a2c001a42daa85ca6626d7d2a1faab41ea1ff29393b0cdeb73aa6656c5eaa8a427625a719aa585a43b28200a6722b72aab91eb16ca9666ab82af47eb721a2ace8b12a8a0e998b) 8280988 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 13308817 (Fold.box 18 0xae736cb49b699ae030b69b2fdb7ae766cb9ab98b30f6dbf70309b0b2e2ee324c3e1ace70bb076ec15b39baeee6baf431b6cb1682f1d4b74e6da1bc32bb03a3bbb371543bb01ab3dbb977ae91eb5212bcc3b69c2fdb1b6976ef23bb07ee356bf717009ab73f2cbb6b5da6e013) 9115298 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 13324817 (Fold.box 18 0xc0102fa40c9aeb1ae5c60474cf9c18a70c2dca6bb4a23d283b4461c6b331ddad7b1b0f06ced7f29b7be9cf4116cbd4f4d52c47c73555c82f71aacd40cf4727ca60755d5ce15aee8fcc8c326c2c77930628c6c1b4132c25533885c9b5b20fbd34233e3ec763f1515c54332685) 9934356 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Seq
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq.Project
open Finset
def confined (book : Book) (D : ℕ → Bool) :=
  ∀ u : Fin (book.q-1), ∀ j : Fin 105,
    (book.extra u.val j.val).all (fun x => D (primeOf x)) = true
lemma belongs {book : Book} {D : ℕ → Bool} {t u : ℕ}
    (hd : confined book D) (hu : u < book.q-1) :
    ∀ p ∈ atom book t u 0 0, D p = true := by
  intro p hp
  obtain ⟨j,hj,hp⟩ := mem_biUnion.mp hp
  obtain ⟨x,hx,he⟩ := List.mem_map.mp (List.mem_toFinset.mp (claim_iff.mp hp).1)
  rw [←he]
  exact List.all_eq_true.mp (hd ⟨u,hu⟩ ⟨j,mem_range.mp (mem_filter.mp hj).1⟩) x hx
def side (a : Stage) (more : ℕ → ℕ → List ℕ) (label : ℕ → ℕ) : Stage :=
  ⟨⟨a.toGrid,a.q,more⟩,a.earlier,label⟩
structure Split (a b : Stage) (w v m : ℕ) (more : ℕ → ℕ → List ℕ)
    (label : ℕ → ℕ) : Prop where
  main : Link a b w v
  added : Audit (side a more label) w
  first : confined a.toBook (fun p => decide (p < m))
  old : confined b.toBook (fun p => decide (p < m))
  last : confined (side a more label).toBook (fun p => decide (m ≤ p))
  total : ∀ t : Fin 105, vec 1 (atN R (due a b t.val)) a.width ≤ singleCap
variable {a b : Stage} {u t k w v m : ℕ} {more : ℕ → ℕ → List ℕ} {label value : ℕ → ℕ}
def chargeTwo (a b : Stage) (more : ℕ → ℕ → List ℕ) (label : ℕ → ℕ) (t : ℕ) :=
  due a b t + take (side a more label) t
def doubled (a b : Stage) (more : ℕ → ℕ → List ℕ) (label value : ℕ → ℕ) (t : ℕ) :=
  Multi.Third.diff a.width (value t) (chargeTwo a b more label t)
variable (h : Split a b w v m more label)
include h
lemma combined_cap (t : ℕ) (hk : k < a.width) :
    Cmp.lane (due a b t) k + Cmp.lane (take (side a more label) t) k < Cmp.guard := by
  by_cases ht : t < 105
  · have h₁ := (sum_cap (atN R (due a b t)) hk).trans (h.total ⟨t,ht⟩)
    have h₂ := label_cap h.added ht (show k < (side a more label).width from hk)
    rw [take,ite_eq_left ht]
    exact (Nat.add_le_add h₁ h₂).trans_lt (by decide)
  rw [take,ite_eq_right ht]
  have he : Cmp.lane 0 k = 0 := by simp [Cmp.lane]
  rw [he,add_zero]
  exact due_small h.main t k hk
lemma combined_eq (t : ℕ) (hk : k < a.width) :
    Cmp.lane (chargeTwo a b more label t) k =
      Cmp.lane (due a b t) k + Cmp.lane (take (side a more label) t) k :=
  Cmp.lane_add hk (fun _ hi => (combined_cap h t hi).trans Cmp.guard_lt)
set_option maxHeartbeats 2600000 in
theorem progress_split (prev : Paid a.toGrid w a.earlier value) :
    Paid a.toGrid w (a.q::a.earlier) (doubled a b more label value) := by
  refine apply_credit (a:=a) (chargeTwo a b more label)
    (fun t _ hk => (combined_eq h t hk).trans_lt (combined_cap h t hk)) ?_ prev
  intro hz u k f hu hf t hk
  have hu' : u < b.q-1 := by rw [←h.main.q]; exact hu
  obtain ⟨A,ha,hg⟩ := covered_in (D:=fun p => decide (p < m) = true)
    h.main hz hu hf t hk (belongs h.first hu) (belongs h.old hu')
  let B := fresh (side a more label).toBook t u a.earlier f
  have hb (p : ℕ) (hp : p ∈ B) : Witness a t u f p ∧ m ≤ p := by
    obtain ⟨hp,hf⟩ := mem_filter.mp hp
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := atom_spec h.added.toSound hu hp
    exact ⟨⟨h₁,h₂,h₃,h₄,h₅,hf⟩,of_decide_eq_true (belongs h.last hu p hp)⟩
  have hd : Disjoint A B := disjoint_left.mpr (fun p hp hq =>
    (not_lt_of_ge (hb p hq).2) (of_decide_eq_true (ha p hp).2))
  refine ⟨A ∪ B,?_,?_⟩
  · intro p hp
    rcases mem_union.mp hp with hp|hp
    · exact (ha p hp).1
    exact (hb p hp).1
  rw [sum_union hd,combined_eq h t hk]
  exact Nat.add_le_add hg (h.added.release.cash hz hu hf t hk)
end SignedReflection.Reciprocal.Micro.Joint.Seq.Project
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq.Project
open Finset
variable {a b e : Stage} {u t k w v y m : ℕ} {f value : ℕ → ℕ}
def extraDue (a b : Stage) (t : ℕ) := splice b.width (a.y-b.y) 0 (take b t)
set_option maxHeartbeats 2800000 in
theorem covered_high {D : ℕ → Prop} (h : Link a b w v)
    (hu : u < a.q-1) (hf : Good a.earlier f) (t : ℕ) (_hk : k < a.width)
    (hd' : ∀ p ∈ atom b.toBook t u 0 0, D p) :
    ∃ A : Finset ℕ, (∀ p ∈ A, Witness a t u f p ∧ D p) ∧
      Cmp.lane (extraDue a b t) k ≤ ∑ p ∈ A, claim a.toGrid w k p := by
  unfold extraDue
  by_cases hl : k < 128
  · rw [splice_low _ _ _ _ hl]
    exact ⟨∅,by simp,by simp [Cmp.lane]⟩
  rw [splice_high _ _ _ _ (le_of_not_gt hl)]
  by_cases hj : k+(a.y-b.y) < b.width
  · rw [truncate_read _ hj]
    have hu' : u < b.q-1 := by rw [←h.q]; exact hu
    have hf' : Good b.earlier f := by rw [←h.earlier]; exact hf
    let B := fresh b.toBook t u b.earlier f
    refine ⟨B.filter (fun p => a.y ≤ bin p),?_,?_⟩
    · intro p hp
      obtain ⟨hp,h₄⟩ := mem_filter.mp hp
      obtain ⟨hp,hf⟩ := mem_filter.mp hp
      have h₅ := atom_height h.former.toSound hu' hp
      obtain ⟨h₁,h₂,h₃,_,_⟩ := atom_spec h.former.toSound hu' hp
      unfold Witness
      rw [h.q,h.earlier]
      exact ⟨⟨h₁,h₂,h₃,h₄,h₅.trans_le h.high,hf⟩,hd' p hp⟩
    refine (h.former.cash h.zero hu' hf' t hj).trans ?_
    rw [sum_filter]
    refine sum_le_sum fun p _ => ?_
    by_cases hy : a.y ≤ bin p
    · rw [ite_eq_left hy,claim,claim]
      have hi : k+(a.y-b.y)-(bin p-b.y) = k-(bin p-a.y) := by have := h.low; omega
      rw [hi]
      exact Nat.mul_le_mul_left _ (monotone_weight h _)
    have hi : ¬ k+(a.y-b.y)-(bin p-b.y) < 128 := by have := h.low; omega
    rw [ite_eq_right hy,claim,W,cutoff,ite_eq_right hi,Nat.mul_zero]
  rw [truncate_high _ (le_of_not_gt hj)]
  exact ⟨∅,by simp,by simp⟩
structure Fork (a b e : Stage) (w v y m : ℕ) : Prop where
  main : Link a b w v
  extra : Link a e w y
  first : confined a.toBook (fun p => decide (p < m))
  old : confined b.toBook (fun p => decide (p < m))
  last : confined e.toBook (fun p => decide (m ≤ p))
  total : ∀ t : Fin 105, vec 1 (atN R (due a b t.val)) a.width ≤ singleCap
  funds : ∀ t : Fin 105, vec 1 (atN R (extraDue a e t.val)) a.width ≤ singleCap
def priceThree (a b e : Stage) (t : ℕ) := due a b t + extraDue a e t
def third (a b e : Stage) (value : ℕ → ℕ) (t : ℕ) :=
  Multi.Third.diff a.width (value t) (priceThree a b e t)
variable (h : Fork a b e w v y m)
include h
lemma third_cap (t : ℕ) (hk : k < a.width) :
    Cmp.lane (due a b t) k + Cmp.lane (extraDue a e t) k < Cmp.guard := by
  by_cases ht : t < 105
  · have h₁ := (sum_cap (atN R (due a b t)) hk).trans (h.total ⟨t,ht⟩)
    have h₂ := (sum_cap (atN R (extraDue a e t)) hk).trans (h.funds ⟨t,ht⟩)
    exact (Nat.add_le_add h₁ h₂).trans_lt (by decide)
  have he : Cmp.lane (extraDue a e t) k = 0 := by simp [extraDue,splice,take,ht,Cmp.lane]
  rw [he,add_zero]
  exact due_small h.main t k hk
lemma third_eq (t : ℕ) (hk : k < a.width) :
    Cmp.lane (priceThree a b e t) k =
      Cmp.lane (due a b t) k + Cmp.lane (extraDue a e t) k :=
  Cmp.lane_add hk (fun _ hi => (third_cap h t hi).trans Cmp.guard_lt)
set_option maxHeartbeats 2800000 in
theorem progress_third (prev : Paid a.toGrid w a.earlier value) :
    Paid a.toGrid w (a.q::a.earlier) (third a b e value) := by
  refine apply_credit (a:=a) (priceThree a b e)
    (fun t _ hk => (third_eq h t hk).trans_lt (third_cap h t hk)) ?_ prev
  intro hz u k f hu hf t hk
  have hu' : u < b.q-1 := by rw [←h.main.q]; exact hu
  have hu'' : u < e.q-1 := by rw [←h.extra.q]; exact hu
  obtain ⟨A,ha,hg⟩ := covered_in (D:=fun p => decide (p < m) = true)
    h.main hz hu hf t hk (belongs h.first hu) (belongs h.old hu')
  obtain ⟨B,hb,hi⟩ := covered_high (D:=fun p => decide (m ≤ p) = true)
    h.extra hu hf t hk (belongs h.last hu'')
  have hd : Disjoint A B := disjoint_left.mpr (fun p hp hq =>
    (not_lt_of_ge (of_decide_eq_true (hb p hq).2)) (of_decide_eq_true (ha p hp).2))
  refine ⟨A ∪ B,?_,?_⟩
  · intro p hp
    rcases mem_union.mp hp with hp|hp
    · exact (ha p hp).1
    exact (hb p hp).1
  rw [sum_union hd,third_eq h t hk]
  exact Nat.add_le_add hg hi
end SignedReflection.Reciprocal.Micro.Joint.Seq.Project
end
end
