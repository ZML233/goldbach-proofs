import Conjectures.Goldbach.ZwsAllSpectral.Reflect04
import Conjectures.Goldbach.ZwsAllSpectral.Reflect05
import Conjectures.Goldbach.ZwsAllSpectral.Reflect06
import Conjectures.Goldbach.ZwsAllSpectral.Reflect07
import Conjectures.Goldbach.ZwsAllSpectral.Reflect08

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

section
namespace SignedReflection.Reciprocal.Micro.Joint.Ext
def boxes : ℕ → ℕ
  | 834 => row834
  | 835 => row835
  | 836 => row836
  | 837 => row837
  | 838 => row838
  | 839 => row839
  | 840 => row840
  | 841 => row841
  | 842 => row842
  | 843 => row843
  | 844 => row844
  | 845 => row845
  | 846 => row846
  | 847 => row847
  | 848 => row848
  | 849 => row849
  | 850 => row850
  | 851 => row851
  | 852 => row852
  | 853 => row853
  | 854 => row854
  | 855 => row855
  | 856 => row856
  | 857 => row857
  | 858 => row858
  | 859 => row859
  | 860 => row860
  | 861 => row861
  | 862 => row862
  | 863 => row863
  | 864 => row864
  | 865 => row865
  | 866 => row866
  | 867 => row867
  | 868 => row868
  | 869 => row869
  | 870 => row870
  | 871 => row871
  | 872 => row872
  | 873 => row873
  | i => box i
set_option maxHeartbeats 9000000 in
theorem boxes_band {i : ℕ} (hi : 96 ≤ i) (ht : i < 874) : Band i (boxes i) := by
  by_cases hz : i < 834
  · have hb : boxes i = box i := by
      unfold boxes
      split <;> omega
    rw [hb]
    exact box_band hi hz
  have hl : 834 ≤ i := le_of_not_gt hz
  interval_cases i
  · exact band834
  · exact band835
  · exact band836
  · exact band837
  · exact band838
  · exact band839
  · exact band840
  · exact band841
  · exact band842
  · exact band843
  · exact band844
  · exact band845
  · exact band846
  · exact band847
  · exact band848
  · exact band849
  · exact band850
  · exact band851
  · exact band852
  · exact band853
  · exact band854
  · exact band855
  · exact band856
  · exact band857
  · exact band858
  · exact band859
  · exact band860
  · exact band861
  · exact band862
  · exact band863
  · exact band864
  · exact band865
  · exact band866
  · exact band867
  · exact band868
  · exact band869
  · exact band870
  · exact band871
  · exact band872
  · exact band873
end SignedReflection.Reciprocal.Micro.Joint.Ext
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Multi
open Finset Ext
variable {a : Grid} {w n H N q r i j k t u : ℕ}
def jointAtom (a : Grid) (w t j : ℕ) := Ext.stripAt a j * Cmp.clip a.width (curve a w (turn t j))
theorem term_eq (hv : Sound a)  (hj : j < 105)
    (hz : lane32 w 0 = 0) (hk : k < a.width) (t : ℕ) :
    Cmp.lane (jointAtom a w t j) k =
      ∑ i ∈ range a.len, Ext.prices a j i * Cmp.lane (curve a w (turn t j)) (k-i) := by
  let x := curve a w (turn t j)
  have hx : Cmp.Limited a.width small x := curve_limit hv (turn t j) w
  have ha : vec 1 (Cmp.lane x) a.width ≤ a.width * small := by
    rw [vec_one]
    exact (sum_le_sum (s:=range a.width) (fun i hi => hx i (mem_range.mp hi))).trans
      (by simp)
  have hb := Nat.mul_le_mul (Ext.funds hv.base hj) ha
  rw [jointAtom,Ext.stripAt,Ext.clipped,conv_lane _ _ _ _ _ (curve_zero hv (turn t j) hz)
    (hb.trans_lt ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_right small hv.base.width.2)).trans_lt
      (by decide : 20000000000 * (1024 * small) < R)))]
  exact sum_congr rfl fun i _ => by rw [cutoff,ite_eq_left (by omega)]
theorem atom_bound (hv : Sound a)  (hj : j < 105)
    (hz : lane32 w 0 = 0) (hk : k < a.width) (t : ℕ) :
    Cmp.lane (jointAtom a w t j) k ≤ singleCap := by
  rw [term_eq hv hj hz hk]
  refine le_trans ?_ (Nat.mul_le_mul_right small (Ext.funds hv.base hj))
  rw [vec_one,sum_mul]
  exact sum_le_sum fun i _ => Nat.mul_le_mul_left _
    (curve_limit hv (turn t j) w _ (by omega))
def joint (a : Grid) (w t : ℕ) := vec 1 (jointAtom a w t) 105
theorem joint_eq (hv : Sound a)
    (hz : lane32 w 0 = 0) (hk : k < a.width) (t : ℕ) :
    Cmp.lane (joint a w t) k =
      ∑ j ∈ range 105, ∑ i ∈ range a.len,
        Ext.prices a j i * Cmp.lane (curve a w (turn t j)) (k-i) := by
  rw [joint,(Ext.lane_sum (fun _ hj _ hi => atom_bound hv hj hz hi t) le_rfl hk).1]
  exact sum_congr rfl fun _ hj => term_eq hv (mem_range.mp hj) hz hk t
theorem joint_cap (hv : Sound a)
    (hz : lane32 w 0 = 0) (hk : k < a.width) (t : ℕ) :
    Cmp.lane (joint a w t) k * 15 < Cmp.guard :=
  (Nat.mul_le_mul_right 15 (Ext.lane_sum
    (f:=jointAtom a w t) (fun _ hj _ hi => atom_bound hv hj hz hi t) le_rfl hk).2).trans_lt
    (by decide)
structure Sieve (a : Grid) (w n H : ℕ) : Prop where
  sound : Sound a
  len : n ≤ a.width
  zero : lane32 w 0 = 0
  cap : vec 1 (atN R H) n * 48 < Cmp.guard
  bound : ∀ t : Fin 105, Cmp.below n (joint a w t.val * 15) (H * score t.val) = true
theorem Sieve.spec (h : Sieve a w n H) (ht : t < 105) (hk : k < n) :
    Cmp.lane (joint a w t) k * 15 ≤ atN R H k * score t := by
  have hp : ∀ i < n, Cmp.lane (joint a w t) i * 15 < Cmp.guard :=
    fun _ hi => joint_cap h.sound h.zero (hi.trans_le h.len) t
  have hs : ∀ i < n, Cmp.lane H i * score t < Cmp.guard := fun _ hi =>
    (Nat.mul_le_mul (sum_cap (atN R H) hi) (score_range t).2).trans_lt h.cap
  have hx : Cmp.Small n (joint a w t * 15) := by
    intro u hu
    rw [Cmp.lane_mul hu (fun i hi => (hp i hi).trans Cmp.guard_lt)]
    exact hp _ hu
  have hy : Cmp.Small n (H * score t) := by
    intro u hu
    rw [Cmp.lane_mul hu (fun i hi => (hs i hi).trans Cmp.guard_lt)]
    exact hs _ hu
  have he := Cmp.below_spec hx hy (h.bound ⟨t,ht⟩) hk
  rw [Cmp.lane_mul hk (fun i hi => (hp i hi).trans Cmp.guard_lt),
    Cmp.lane_mul hk (fun i hi => (hs i hi).trans Cmp.guard_lt)] at he
  exact he
theorem Sieve.outer (h : Sieve a w n H) (ht : t < 105) (hk : k < n) (s : Finset ℕ)
    (hs : ∀ r ∈ s, r.Prime ∧ a.y ≤ bin r ∧ bin r < a.top) :
    (∑ r ∈ s, 1/(r:ℝ) * (Cmp.lane (curve a w (turn t (cls r))) (k-(bin r-a.y)):ℝ)) ≤
      1/(E:ℝ) * ((score t:ℝ)/15 * atN R H k) := by
  have he := h.spec ht hk
  have hc : (Cmp.lane (joint a w t) k:ℝ) * 15 ≤ (atN R H k:ℝ) * score t := by
    exact_mod_cast he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (show (Cmp.lane (joint a w t) k:ℝ) ≤ (score t:ℝ)/15 * atN R H k by linarith only [hc])
    (by positivity : (0:ℝ) ≤ 1/(E:ℝ)))
  rw [joint_eq h.sound h.zero (hk.trans_le h.len),Nat.cast_sum,mul_sum,
    ←sum_fiberwise_of_maps_to (t:=range 105) (g:=cls)
      (fun r _ => mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 105)))]
  refine sum_le_sum fun j hj => ?_
  let A := s.filter fun r => cls r = j
  have hA (r : ℕ) (hr : r ∈ A) := hs r (mem_filter.mp hr).1
  have hm : ∀ r ∈ A, bin r-a.y ∈ range a.len :=
    fun r hr => mem_range.mpr (by have := hA r hr; unfold Data.len; omega)
  rw [Nat.cast_sum,mul_sum,
    ←sum_fiberwise_of_maps_to (t:=range a.len) (g:=fun r => bin r-a.y) hm]
  refine sum_le_sum fun i hi => ?_
  let U := A.filter fun r => bin r-a.y=i
  have hu (r : ℕ) (hr : r ∈ U) : r.Prime ∧ cls r = j ∧ bin r=a.y+i := by
    obtain ⟨hr,he⟩ := mem_filter.mp hr
    exact ⟨(hA r hr).1,(mem_filter.mp hr).2,by have := hA r hr; omega⟩
  have hb : ∑ r ∈ U, 1/(r:ℝ) ≤ (Ext.prices a j i:ℝ)/E := by
    apply h.sound.base.band i (mem_range.mp hi) j
    intro r hr
    obtain ⟨hp,he,hb⟩ := hu r hr
    rw [←hb]
    exact ⟨hp,he,bin_exp hp⟩
  rw [Nat.cast_mul,←mul_assoc,one_div,inv_mul_eq_div]
  apply le_trans _ (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _))
  rw [sum_mul]
  refine sum_le_sum fun r hr => ?_
  rw [(hu r hr).2.1,(mem_filter.mp hr).2]
theorem Sieve.inner (hu' : u < 120) (h : Sieve a w n H) (hk : k < a.width) (hj : j ≤ 5)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ a.y ≤ bin p ∧ bin p < a.top ∧ pass t (cls p) ∧ ¬banned u p) :
    (∑ p ∈ s, 1/(p:ℝ) * (W w (k-j-(bin p-a.y)):ℝ)) ≤
      (Cmp.unit:ℝ) / E * Cmp.lane (curve a w t) k := by
  have he := curve_spec h.sound hu' t h.zero hk hj
  have hg : (∑ i ∈ range a.len, (net a t u i:ℝ) * W w (k-j-i)) ≤
      (Cmp.lane (curve a w t) k:ℝ) * Cmp.unit := by exact_mod_cast he
  have hp := E_pos
  rw [div_mul_eq_mul_div,mul_comm (Cmp.unit:ℝ)]
  refine le_trans ?_ (div_le_div_of_nonneg_right hg hp.le)
  rw [sum_div,←sum_fiberwise_of_maps_to (t:=range a.len) (g:=fun p => bin p-a.y)
    (fun p h => mem_range.mpr (by have := hs p h; unfold Data.len; omega))]
  refine sum_le_sum fun i hi => ?_
  let U := group s a.y i
  have hu (p : ℕ) (hp : p ∈ U) : p.Prime ∧ bin p = a.y+i ∧ pass t (cls p) ∧ ¬banned u p := by
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨hp,hy,-,hp'⟩ := hs p hp
    exact ⟨hp,by omega,hp'⟩
  have hb : ∑ p ∈ U, 1/(p:ℝ) ≤ (net a t u i:ℝ)/E := by
    have he := paid_less h.sound hu' (mem_range.mp hi) U hu
    rw [le_div_iff₀ E_pos,net,Nat.cast_sub (debit_le h.sound hu' (mem_range.mp hi))]
    linarith only [he]
  rw [←div_mul_eq_mul_div]
  apply le_trans _ (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _))
  rw [sum_mul]
  exact sum_le_sum fun p hp => by rw [(mem_filter.mp hp).2]
end SignedReflection.Reciprocal.Micro.Joint.Multi
end
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Ext
def boxes25 : ℕ → ℕ
  | 874 => row874
  | 875 => row875
  | 876 => row876
  | 877 => row877
  | 878 => row878
  | 879 => row879
  | 880 => row880
  | 881 => row881
  | 882 => row882
  | 883 => row883
  | 884 => row884
  | 885 => row885
  | 886 => row886
  | 887 => row887
  | 888 => row888
  | 889 => row889
  | 890 => row890
  | 891 => row891
  | 892 => row892
  | 893 => row893
  | 894 => row894
  | 895 => row895
  | 896 => row896
  | 897 => row897
  | 898 => row898
  | 899 => row899
  | 900 => row900
  | 901 => row901
  | i => boxes i
set_option maxHeartbeats 9000000 in
theorem boxes25_band {i : ℕ} (hi : 96 ≤ i) (ht : i < 902) : Band i (boxes25 i) := by
  by_cases hz : i < 874
  · have hb : boxes25 i = boxes i := by
      unfold boxes25
      split <;> omega
    rw [hb]
    exact boxes_band hi hz
  have hl : 874 ≤ i := le_of_not_gt hz
  interval_cases i
  · exact band874
  · exact band875
  · exact band876
  · exact band877
  · exact band878
  · exact band879
  · exact band880
  · exact band881
  · exact band882
  · exact band883
  · exact band884
  · exact band885
  · exact band886
  · exact band887
  · exact band888
  · exact band889
  · exact band890
  · exact band891
  · exact band892
  · exact band893
  · exact band894
  · exact band895
  · exact band896
  · exact band897
  · exact band898
  · exact band899
  · exact band900
  · exact band901
end SignedReflection.Reciprocal.Micro.Joint.Ext
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Ext
def boxes26 : ℕ → ℕ
  | 902 => row902
  | 903 => row903
  | 904 => row904
  | 905 => row905
  | 906 => row906
  | 907 => row907
  | 908 => row908
  | 909 => row909
  | 910 => row910
  | 911 => row911
  | 912 => row912
  | 913 => row913
  | 914 => row914
  | 915 => row915
  | 916 => row916
  | 917 => row917
  | 918 => row918
  | 919 => row919
  | 920 => row920
  | 921 => row921
  | 922 => row922
  | 923 => row923
  | 924 => row924
  | 925 => row925
  | 926 => row926
  | 927 => row927
  | 928 => row928
  | 929 => row929
  | 930 => row930
  | 931 => row931
  | 932 => row932
  | 933 => row933
  | 934 => row934
  | 935 => row935
  | 936 => row936
  | 937 => row937
  | i => boxes25 i
set_option maxHeartbeats 9000000 in
theorem boxes26_band {i : ℕ} (hi : 96 ≤ i) (ht : i < 938) : Band i (boxes26 i) := by
  by_cases hz : i < 902
  · have hb : boxes26 i = boxes25 i := by
      unfold boxes26
      split <;> omega
    rw [hb]
    exact boxes25_band hi hz
  have hl : 902 ≤ i := le_of_not_gt hz
  interval_cases i
  · exact band902
  · exact band903
  · exact band904
  · exact band905
  · exact band906
  · exact band907
  · exact band908
  · exact band909
  · exact band910
  · exact band911
  · exact band912
  · exact band913
  · exact band914
  · exact band915
  · exact band916
  · exact band917
  · exact band918
  · exact band919
  · exact band920
  · exact band921
  · exact band922
  · exact band923
  · exact band924
  · exact band925
  · exact band926
  · exact band927
  · exact band928
  · exact band929
  · exact band930
  · exact band931
  · exact band932
  · exact band933
  · exact band934
  · exact band935
  · exact band936
  · exact band937
end SignedReflection.Reciprocal.Micro.Joint.Ext
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Multi.Tight
open Finset
variable {a : Grid} {t u w j k n : ℕ}
def curve (a : Grid) (w t : ℕ) := Cmp.trim a.width (Cmp.peak a.width (Multi.pool a (Multi.packet a w t) 120) 6)
variable (ha : Sound a)
include ha
theorem curve_limit (t : ℕ) (w : ℕ) :
    Cmp.Limited a.width small (curve a w t) :=
  Cmp.trim_le (Cmp.peak_bound (pool_bound ha t (le_refl 120) w) (by decide) 6) (by decide)
theorem curve_zero (t : ℕ) (hz : lane32 w 0 = 0) :
    Cmp.lane (curve a w t) 0 = 0 := by
  have h := pool_bound ha t (le_refl 120) w
  have hs := (Cmp.peak_bound h (by decide) 6).small (by decide)
  rw [curve,Cmp.trim_eq hs ha.base.width.1,
    Cmp.peak_zero h (by decide) ha.base.width.1 (pool_zero ha t (le_refl 120) hz)]
  decide
theorem curve_spec (hu : u < 120) (t : ℕ)
    (hz : lane32 w 0 = 0) (hk : k < a.width) (hj : j ≤ 6) :
    (∑ i ∈ range a.len, net a t u i * W w (k-j-i)) ≤
      Cmp.lane (curve a w t) k * Cmp.unit := by
  rw [← packet_eq ha hu t hz]
  by_cases hj' : j ≤ k
  · have h := pool_bound ha t (le_refl 120) w
    have hs := (Cmp.peak_bound h (by decide) 6).small (by decide)
    exact (pool_le ha t (le_refl 120) hu (by omega : k-j < a.width) w).trans
        ((Cmp.peak_lower h (by decide) hk hj hj').trans (Cmp.trim_lo hs hk))
  rw [Nat.sub_eq_zero_of_le (by omega : k ≤ j),packet_zero ha hu t hz]
  exact Nat.zero_le _
end SignedReflection.Reciprocal.Micro.Joint.Multi.Tight
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Multi.Tight
open Finset
variable {a : Grid} {w n H N q r i j k t u : ℕ}
def jointAtom (a : Grid) (w t j : ℕ) := Ext.stripAt a j * Cmp.clip a.width (curve a w (turn t j))
theorem term_eq (hv : Sound a)  (hj : j < 105)
    (hz : lane32 w 0 = 0) (hk : k < a.width) (t : ℕ) :
    Cmp.lane (jointAtom a w t j) k =
      ∑ i ∈ range a.len, Ext.prices a j i * Cmp.lane (curve a w (turn t j)) (k-i) := by
  let x := curve a w (turn t j)
  have hx : Cmp.Limited a.width small x := curve_limit hv (turn t j) w
  have ha : vec 1 (Cmp.lane x) a.width ≤ a.width * small := by
    rw [vec_one]
    exact (sum_le_sum (s:=range a.width) (fun i hi => hx i (mem_range.mp hi))).trans
      (by simp)
  have hb := Nat.mul_le_mul (Ext.funds hv.base hj) ha
  rw [jointAtom,Ext.stripAt,Ext.clipped,conv_lane _ _ _ _ _ (curve_zero hv (turn t j) hz)
    (hb.trans_lt ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_right small hv.base.width.2)).trans_lt
      (by decide : 20000000000 * (1024 * small) < R)))]
  exact sum_congr rfl fun i _ => by rw [cutoff,ite_eq_left (by omega)]
theorem atom_bound (hv : Sound a)  (hj : j < 105)
    (hz : lane32 w 0 = 0) (hk : k < a.width) (t : ℕ) :
    Cmp.lane (jointAtom a w t j) k ≤ singleCap := by
  rw [term_eq hv hj hz hk]
  refine le_trans ?_ (Nat.mul_le_mul_right small (Ext.funds hv.base hj))
  rw [vec_one,sum_mul]
  exact sum_le_sum fun i _ => Nat.mul_le_mul_left _
    (curve_limit hv (turn t j) w _ (by omega))
def joint (a : Grid) (w t : ℕ) := vec 1 (jointAtom a w t) 105
theorem joint_eq (hv : Sound a)
    (hz : lane32 w 0 = 0) (hk : k < a.width) (t : ℕ) :
    Cmp.lane (joint a w t) k =
      ∑ j ∈ range 105, ∑ i ∈ range a.len,
        Ext.prices a j i * Cmp.lane (curve a w (turn t j)) (k-i) := by
  rw [joint,(Ext.lane_sum (fun _ hj _ hi => atom_bound hv hj hz hi t) le_rfl hk).1]
  exact sum_congr rfl fun _ hj => term_eq hv (mem_range.mp hj) hz hk t
theorem joint_cap (hv : Sound a)
    (hz : lane32 w 0 = 0) (hk : k < a.width) (t : ℕ) :
    Cmp.lane (joint a w t) k * 15 < Cmp.guard :=
  (Nat.mul_le_mul_right 15 (Ext.lane_sum
    (f:=jointAtom a w t) (fun _ hj _ hi => atom_bound hv hj hz hi t) le_rfl hk).2).trans_lt
    (by decide)
structure Sieve (a : Grid) (w n H : ℕ) : Prop where
  sound : Sound a
  len : n ≤ a.width
  zero : lane32 w 0 = 0
  cap : vec 1 (atN R H) n * 48 < Cmp.guard
  bound : ∀ t : Fin 105, Cmp.below n (joint a w t.val * 15) (H * score t.val) = true
theorem Sieve.spec (h : Sieve a w n H) (ht : t < 105) (hk : k < n) :
    Cmp.lane (joint a w t) k * 15 ≤ atN R H k * score t := by
  have hp : ∀ i < n, Cmp.lane (joint a w t) i * 15 < Cmp.guard :=
    fun _ hi => joint_cap h.sound h.zero (hi.trans_le h.len) t
  have hs : ∀ i < n, Cmp.lane H i * score t < Cmp.guard := fun _ hi =>
    (Nat.mul_le_mul (sum_cap (atN R H) hi) (score_range t).2).trans_lt h.cap
  have hx : Cmp.Small n (joint a w t * 15) := by
    intro u hu
    rw [Cmp.lane_mul hu (fun i hi => (hp i hi).trans Cmp.guard_lt)]
    exact hp _ hu
  have hy : Cmp.Small n (H * score t) := by
    intro u hu
    rw [Cmp.lane_mul hu (fun i hi => (hs i hi).trans Cmp.guard_lt)]
    exact hs _ hu
  have he := Cmp.below_spec hx hy (h.bound ⟨t,ht⟩) hk
  rw [Cmp.lane_mul hk (fun i hi => (hp i hi).trans Cmp.guard_lt),
    Cmp.lane_mul hk (fun i hi => (hs i hi).trans Cmp.guard_lt)] at he
  exact he
theorem Sieve.outer (h : Sieve a w n H) (ht : t < 105) (hk : k < n) (s : Finset ℕ)
    (hs : ∀ r ∈ s, r.Prime ∧ a.y ≤ bin r ∧ bin r < a.top) :
    (∑ r ∈ s, 1/(r:ℝ) * (Cmp.lane (curve a w (turn t (cls r))) (k-(bin r-a.y)):ℝ)) ≤
      1/(E:ℝ) * ((score t:ℝ)/15 * atN R H k) := by
  have he := h.spec ht hk
  have hc : (Cmp.lane (joint a w t) k:ℝ) * 15 ≤ (atN R H k:ℝ) * score t := by
    exact_mod_cast he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (show (Cmp.lane (joint a w t) k:ℝ) ≤ (score t:ℝ)/15 * atN R H k by linarith only [hc])
    (by positivity : (0:ℝ) ≤ 1/(E:ℝ)))
  rw [joint_eq h.sound h.zero (hk.trans_le h.len),Nat.cast_sum,mul_sum,
    ←sum_fiberwise_of_maps_to (t:=range 105) (g:=cls)
      (fun r _ => mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 105)))]
  refine sum_le_sum fun j hj => ?_
  let A := s.filter fun r => cls r = j
  have hA (r : ℕ) (hr : r ∈ A) := hs r (mem_filter.mp hr).1
  have hm : ∀ r ∈ A, bin r-a.y ∈ range a.len :=
    fun r hr => mem_range.mpr (by have := hA r hr; unfold Ext.Data.len; omega)
  rw [Nat.cast_sum,mul_sum,
    ←sum_fiberwise_of_maps_to (t:=range a.len) (g:=fun r => bin r-a.y) hm]
  refine sum_le_sum fun i hi => ?_
  let U := A.filter fun r => bin r-a.y=i
  have hu (r : ℕ) (hr : r ∈ U) : r.Prime ∧ cls r = j ∧ bin r=a.y+i := by
    obtain ⟨hr,he⟩ := mem_filter.mp hr
    exact ⟨(hA r hr).1,(mem_filter.mp hr).2,by have := hA r hr; omega⟩
  have hb : ∑ r ∈ U, 1/(r:ℝ) ≤ (Ext.prices a j i:ℝ)/E := by
    apply h.sound.base.band i (mem_range.mp hi) j
    intro r hr
    obtain ⟨hp,he,hb⟩ := hu r hr
    rw [←hb]
    exact ⟨hp,he,bin_exp hp⟩
  rw [Nat.cast_mul,←mul_assoc,one_div,inv_mul_eq_div]
  apply le_trans _ (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _))
  rw [sum_mul]
  refine sum_le_sum fun r hr => ?_
  rw [(hu r hr).2.1,(mem_filter.mp hr).2]
theorem Sieve.inner (hu' : u < 120) (h : Sieve a w n H) (hk : k < a.width) (hj : j ≤ 6)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ a.y ≤ bin p ∧ bin p < a.top ∧ pass t (cls p) ∧ ¬banned u p) :
    (∑ p ∈ s, 1/(p:ℝ) * (W w (k-j-(bin p-a.y)):ℝ)) ≤
      (Cmp.unit:ℝ) / E * Cmp.lane (curve a w t) k := by
  have he := curve_spec h.sound hu' t h.zero hk hj
  have hg : (∑ i ∈ range a.len, (net a t u i:ℝ) * W w (k-j-i)) ≤
      (Cmp.lane (curve a w t) k:ℝ) * Cmp.unit := by exact_mod_cast he
  have hp := E_pos
  rw [div_mul_eq_mul_div,mul_comm (Cmp.unit:ℝ)]
  refine le_trans ?_ (div_le_div_of_nonneg_right hg hp.le)
  rw [sum_div,←sum_fiberwise_of_maps_to (t:=range a.len) (g:=fun p => bin p-a.y)
    (fun p h => mem_range.mpr (by have := hs p h; unfold Ext.Data.len; omega))]
  refine sum_le_sum fun i hi => ?_
  let U := group s a.y i
  have hu (p : ℕ) (hp : p ∈ U) : p.Prime ∧ bin p = a.y+i ∧ pass t (cls p) ∧ ¬banned u p := by
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨hp,hy,-,hp'⟩ := hs p hp
    exact ⟨hp,by omega,hp'⟩
  have hb : ∑ p ∈ U, 1/(p:ℝ) ≤ (net a t u i:ℝ)/E := by
    have he := paid_less h.sound hu' (mem_range.mp hi) U hu
    rw [le_div_iff₀ E_pos,net,Nat.cast_sub (debit_le h.sound hu' (mem_range.mp hi))]
    linarith only [he]
  rw [←div_mul_eq_mul_div]
  apply le_trans _ (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _))
  rw [sum_mul]
  exact sum_le_sum fun p hp => by rw [(mem_filter.mp hp).2]
end SignedReflection.Reciprocal.Micro.Joint.Multi.Tight
end
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Ext
def boxes27 : ℕ → ℕ
  | 938 => row938
  | 939 => row939
  | 940 => row940
  | 941 => row941
  | 942 => row942
  | 943 => row943
  | 944 => row944
  | 945 => row945
  | 946 => row946
  | 947 => row947
  | 948 => row948
  | 949 => row949
  | 950 => row950
  | 951 => row951
  | 952 => row952
  | 953 => row953
  | 954 => row954
  | 955 => row955
  | 956 => row956
  | 957 => row957
  | 958 => row958
  | 959 => row959
  | 960 => row960
  | 961 => row961
  | 962 => row962
  | 963 => row963
  | 964 => row964
  | 965 => row965
  | 966 => row966
  | 967 => row967
  | 968 => row968
  | 969 => row969
  | 970 => row970
  | 971 => row971
  | 972 => row972
  | 973 => row973
  | 974 => row974
  | 975 => row975
  | 976 => row976
  | 977 => row977
  | i => boxes26 i
set_option maxHeartbeats 26000000 in
theorem boxes27_band {i : ℕ} (hi : 96 ≤ i) (ht : i < 978) : Band i (boxes27 i) := by
  by_cases hz : i < 938
  · have hb : boxes27 i = boxes26 i := by
      unfold boxes27
      split <;> omega
    rw [hb]
    exact boxes26_band hi hz
  have hl : 938 ≤ i := le_of_not_gt hz
  interval_cases i
  · exact band938
  · exact band939
  · exact band940
  · exact band941
  · exact band942
  · exact band943
  · exact band944
  · exact band945
  · exact band946
  · exact band947
  · exact band948
  · exact band949
  · exact band950
  · exact band951
  · exact band952
  · exact band953
  · exact band954
  · exact band955
  · exact band956
  · exact band957
  · exact band958
  · exact band959
  · exact band960
  · exact band961
  · exact band962
  · exact band963
  · exact band964
  · exact band965
  · exact band966
  · exact band967
  · exact band968
  · exact band969
  · exact band970
  · exact band971
  · exact band972
  · exact band973
  · exact band974
  · exact band975
  · exact band976
  · exact band977
end SignedReflection.Reciprocal.Micro.Joint.Ext
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Fine
open Real ChenLoghat SpectralChen.Intervals.Rows.Ordered
variable {x : ℝ} {i j C w v k b : ℕ}
def lower (k b : ℕ) := flo k * (1024+b) / 1024
def upper (k b : ℕ) := (flo (k-1)+1) * 1024 / (1023-b) + 1
def blend (w k b : ℕ) := ((15-b)*lane32 w k + b*lane32 w (k-1))/15
def valid (C w v k b : ℕ) :=
  Sharp.shapeOK C (S-lower k b) (S-upper k b) (lower k b) (lane32 v (16*k+b)) (blend w k b)
def Verified (C w v : ℕ) : Prop :=
  22 ≤ C ∧ ∀ k : Fin 128, ∀ b : Fin 16, valid C w v k.val b.val = true
set_option maxHeartbeats 1800000 in
lemma lower_le (hk : k < 128) (hx : 0 < x)
    (hl : - (k:ℝ) + (b:ℝ)/16 ≤ 64 * log x) : (lower k b:ℝ)/S ≤ x := by
  have he : (lower k b:ℝ)*1024 ≤ (flo k:ℝ)*(1024+b) := by
    exact_mod_cast Nat.div_mul_le_self (flo k*(1024+b)) 1024
  have hs := S_pos
  have hg := mul_le_mul (flo_le (k:=k) (by omega)).1 (add_one_le_exp ((b:ℝ)/1024))
    (by positivity) (exp_pos _).le
  rw [←exp_add] at hg
  refine le_trans ?_ (hg.trans ((le_log_iff_exp_le hx).mp (by linarith)))
  field_simp
  linarith only [he]
set_option maxHeartbeats 1800000 in
lemma upper_ge (hk : k < 128) (hk' : 0 < k) (hb : b < 16) (hx : 0 < x)
    (hu : 64 * log x ≤ -(k:ℝ) + 1 + ((b:ℝ)+1)/16) : x ≤ (upper k b:ℝ)/S := by
  have h₁ : (flo (k-1)+1)*1024 < upper k b * (1023-b) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < 1023-b)).mp (Nat.lt_succ_self _)
  have he := (Nat.cast_lt (α:=ℝ)).mpr h₁
  push_cast [Nat.cast_sub (by omega : b ≤ 1023)] at he
  have hs := S_pos
  have hp : 0 < 1023 - (b:ℝ) := by
    have : (b:ℝ) < 16 := by exact_mod_cast hb
    linarith
  have h₂ : x * exp (-(((b:ℝ)+1)/1024)) ≤ exp (-((↑(k-1:ℕ):ℝ)/64)) := by
    rw [←Real.log_le_log_iff (by positivity) (exp_pos _),
      log_mul hx.ne' (exp_pos _).ne',log_exp,log_exp,Nat.cast_sub hk']
    push_cast
    linarith
  have h₃ := (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hx.le).trans
    (h₂.trans (flo_le (k:=k-1) (by omega)).2)
  rw [le_div_iff₀ hs] at h₃ ⊢
  push_cast at h₃
  apply le_of_mul_le_mul_right _ hp
  linarith only [he,h₃]
set_option maxHeartbeats 1800000 in
lemma blend_le (hk : k < 128) (hb : b < 16) :
    (blend w k b:ℝ) ≤
      (1-(b:ℝ)/15) * W w k + ((b:ℝ)/15) * W w (k-1) := by
  have he : blend w k b * 15 ≤ (15-b)*lane32 w k + b*lane32 w (k-1) :=
    Nat.div_mul_le_self _ _
  have hh := (Nat.cast_le (α:=ℝ)).mpr he
  push_cast [Nat.cast_sub (by omega : b ≤ 15)] at hh
  simp only [W,cutoff,ite_eq_left hk,ite_eq_left (by omega : k-1<128)]
  linarith only [hh]
set_option maxHeartbeats 2200000 in
theorem Verified.win (h : Verified C w v) (hx : 0 < x) (hb : b < 16)
    (hl : (i:ℝ)+(b:ℝ)/16-j ≤ 64*log x)
    (hu : 64*log x ≤ (i:ℝ)+1+((b:ℝ)+1)/16-j) :
    x * Sharp.kernel C x ≤
      ((1-(b:ℝ)/15) * W w (j-i) + ((b:ℝ)/15) * W w (j-i-1))/E := by
  have hb' : (b:ℝ) ≤ 15 := by exact_mod_cast (by omega : b ≤ 15)
  by_cases he : shape (1-x) = 0
  · have := E_pos
    have : 0 ≤ 1-(b:ℝ)/15 := by linarith
    simp only [Sharp.kernel,he,zero_mul,mul_zero]
    positivity
  have hh := shape_support he
  have hij : i < j := by
    have := log_neg hx (by linarith)
    exact_mod_cast (show (i:ℝ) < j by linarith [Nat.cast_nonneg (α:=ℝ) b])
  have hm : j-i < 128 := by
    have hh' := Real.log_le_log (show (0:ℝ)<1/4 by norm_num) (show 1/4 ≤ x by linarith)
    rw [Real.log_div (by norm_num) (by norm_num),log_one,
      show (4:ℝ)=2^2 by norm_num,Real.log_pow] at hh'
    have h₁ : j < i+128 := by
      exact_mod_cast (show (j:ℝ)<(i:ℝ)+128 by
        push_cast at hh'
        linarith [Real.log_two_lt_d9])
    omega
  have hs := S_pos
  have ha := lower_le (b:=b) hm hx (by rw [Nat.cast_sub hij.le];linarith)
  have hc := upper_ge hm (by omega) hb hx (by rw [Nat.cast_sub hij.le];linarith)
  have hl' : (lower (j-i) b:ℝ) ≤ S := (div_le_one hs).mp (ha.trans (by linarith))
  refine le_trans (Sharp.kernel_le h.1 (Nat.sub_le S _) (Nat.sub_le S _) ?_ ?_ ha
    (h.2 ⟨_,hm⟩ ⟨_,hb⟩)) (div_le_div_of_nonneg_right (blend_le hm hb) E_pos.le)
  · rw [Nat.cast_sub (by exact_mod_cast hl' : lower (j-i) b ≤ S),sub_div,div_self hs.ne']
    linarith
  · by_cases hx' : upper (j-i) b ≤ S
    · rw [Nat.cast_sub hx',sub_div,div_self hs.ne']
      linarith
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge hx'),Nat.cast_zero,zero_div]
    linarith
end SignedReflection.Reciprocal.Micro.Joint.Fine
end
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Fold
def c28_17p1 : ℕ → ℕ
  | 70 => 0x1b057cacda04791e30fe881249f26a9320a8c5763221da4d0c6b13f1a5b91529ba25f4a3f2b84ac32cc4d1f3104d5e3a5cf71419513c467934352855922e386124cc29a373ae479c5099223c480a9d0d4c2abbc5c4ec889fba2723dcabd468d3dfd9f6db10c8e3b917cdeac0f1b11abe49c1d4ad459c45852383b34fd4a46056e2712b884113ee3a10b315ab80dec38f6208d095b77273ebc5f3431013c812c088afa8c11d9fdc9e269753a71068468e58aa7ccac9bb9e28e8c70f904c6213a71398914dd3f5f08a959d8ac682846cb13a18d8b34ae524eea282cda4765c973762afc4d9fc2d527751f351a1d37ebfb8688fa6dc9885eb57f7253be721fc84e9ae9de03f1a58cd1485d950dbe91d7daafe5e9549cd50675d96018859cb4a6631fcf59da1ee559aa8087466a8e26bf002d3a33f58abbc3d23e6513401486cb53e2e63dee4da944368bb6e7d35758adb8511fdbfd512ecc20bd6ebab669912da23eccd1e9b296d3c838a1e1456af99452158d3de452730e1e4707344db38f74ea1da4f75d75a4536a0d9abb77e3c98dd39ca52bed874d9225bf8a29ea31d7d5c68b53aa2862d728c66a630e9e4d69065637b5a1c678561e3d35ca759e094a5bd42246a849db4573ed9fd8f6af94b3d364f1da474bfeceb05a9f1f6b6b7d360f1c34a4092abf9bf526a72599fae4a24ad33326c1ea7f314a5bfef337cdb31aa9190d1a96e31499cfdf9fd5c8ff26e4af352b65fb6242d035afbf3578176bf0bb6361fefb70c46db54f4a8263c7c321479e92f1451e27c331c974f590ec5da33bb128c77f00e139994f0b60978cfdf05fa5fc4d4a0686f152b7b8d0aeabbbf597806f14ad7770381ab9d9fb647a6892cb820844d7b29c2696c44e2605d4b0f5bda5a3a4ea2ab0edf67c66c1c4ce92363670684506042a431b653b1b6cdfe50f285c5817875a7b392780c366bb764907581a9443ae6239061fcb61cba780ec6a6ac5e872616583e901583526c3e86731962e2d68dd6650d86a2be5710b5d25681b4f875143ae9c940c891124907aa833667d60d9fbef876f195b1394b93907c087f629b2d08cacc99ffa959a279e6e8e65a84481808b2708f08136280a538b053979757abff6a5e87385493e32a01d060bb34a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b
  | 71 => 0xcc3225693aa9c12a88bc5562f91bc0dec66437f1e3901088a3d92949490b3857615f06081be07461d8479d202085f24f49c529d4ad62f64c3c3360cfe1d1c3b9481e10eb23a04bb897f949d2d425fc8cd91ab13a0e7c0d402144bd75de487e4fad5bad27ed67bd95adfb1ccdcc581c8c6c7bcc102bf57b615a80f650d223917b4108408d8aca32a24bd097882e6bd5f216350f1a8b69c2751f182eaa28031aff5af8799f49971c912bfbfa68758bc9457afaec9e9c984a3aca161b41c51d1a95b5890cabc14b442c6298ca4c79d319aad731983cb52f59cd2dc014c22d42d75b2b13c13748abd3420fbedd5b22cb86e700bbbac961309b136763ba379538ad2b5b4f8516a277eae36556dfcc58294b306e6812045ff2717b1b0aa7d2c16151ac55f32b3124c6c22aa95351c1e252ec1628f034d861cdab8262c9446f8b2ec675ee0374a15a0e1d5b9e68fede18b7e7e128303eb3ebec4955574d47390b13c28fc1a124ce1719580e61c22480e81c8337a2b1bc5b50009db157299d9d13825a5e268617fd42046a879d4838ac467a7c9c7aa4f4aa36128fe16afb615cd9053a59e4b787a8f718c505b7ee83f0617a0630ada10b7fb1a02c66b8b5a58d71178d6b52b481f5e57b64df75d7cb25640179aae246db0cc6ecb5c5c76872e6122a6b42ad682e601acb7f4433a77eac394c3606ebe4c0c0a1894a69eee383be3e71c6bb2c02a32f95d4a4376b6c8f69c9d1b2b2f69bad16ae52a424aa17d88ac51057df168bce5874df2d671dc009c2d55863f2ea2495a579f245754cef591a239947d9970b90e02edd73bbbacb680aad78218e10b82907220b0d7520f8cc7cbb7f239179b1dc8239c977e53aed2fdede747ea797f091615e498f4fcb88fcab21cfa2a164e04e4baa6d5746ab3cca3066511c69a42681206f5bd722b9678185bbd862b6163019624c561e7e6309c61d5c63f2266a5b61bbc5fbfe5d721670165d9c557ea37701156a886e3bc5d06a3eeab632406bc9954687701986b4186525f962188008080e4d94d4187180861a880bfb7600082b518a7ce92e7f8b9789e32c987b68858b883c883d7a83b246ad717d96f88f18942e09b56f87d0084ff984ff984ff984ff984ff984ff984ff984ff94a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b
  | 72 => 0x1c675b1c9c14d826595c89a255d3101c40d667633bca07930496b4a526e9422b1a2ea0c673340e5e3b5503341251ea4ac12f35251596563578e65a1b743ad67888f95219948649cf14162b185e00c411977b6f37322f95266d3a71dfe8d146e7d5ddecc3a9c61cc741cb15c6d8a9d59b7784e7a0c2955a814b7bfc39b81c5e14de72e508b2dc4bb5323303987bd9c2ee6213efae28c1941ab616eb0c5eb281ceedb3da8a089540bd407037b78dcbecb3c0b45d83fb7cd884ffa0bbad546ed82ecb498faaae76ae0ad0490c72bc066fdc33cbdaa5e9b00553cc0219165e828f642216755fc5f0abf6bef3127177d0c482631a32ba1d986b3ec5f8630655772930d7c07ed03402f7d18b1849ac9f5a7a8c9fb48dcf51eda4807228fa8984aa3e1beaf6529614b251ead356b01a7a85b1ea477b20dfc28cc108de6f152f59609b688659d168ccbad9de01671d8dc92980c5c246ef0b52578e9fdb263039af2a7a5afe0e0ed7e6fb3e6db75c23b706e96471673fdbce574e2dce4377ce18b7e81115bcfa7deb2152f69721ce82a80d9f81ba015213526dbf26547ad7d27e3f8f8721cae92c367bb38c840ff20aeff215b469f39e150752699a0175abde1db7176192c774535f89f31750ce3546cb98b42656595d37b007e6b20c447b21bbad8828fa9ac99b4ef7c37d6961ab3c3759dbc342abf82ae8577ba4e80cab9bcbe2073df0c4ae30d04b050e111bc2cfaf453a4792b463d391ab4d9823f14ade7555b11515cf71abf8a7e4850460dd22c393d66e928dffa9c967b577c77c63301a2264d3b8ae7b49af610d9358220d667eb6b962214bdc1a5c68a84f51e1fb0eb2b059c5c5095f5e17ac6449996b70b741f5083ec388eb27294925903d5d04292132f5b64fddcf7469bea4f1676e8f24b7dd5bcaa5a4aa70690794aa5ef79481b869518776906cf846756e68e945e04e6bc426a1b634000505b8662657c0df7623f26cc87aecc6c9aa6e13969f195db4e5cbec5a53a599a94385672066774423c2d380b887d0cf8a738a28a59920b8a45a76bb77855a7b29382ec17d631aa9ada13a1883af9b876a11fa9b24f3835c766437f0c72de7e98248a36b394e8889442829098d7a978f9e8e244a7c96892e0ad7c45447e4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b
  | 73 => 0xf93c072518a5d10189a051e33816e8c986e035c1a490d897c41f24d9450af05be14cc6631b5c70e1d3c7931ee088125a49c529acbd22d08bd13440d0e1bc83c907eb10e0249e4ac4a3e15532e0c6128cfb1be839587b713429ac8d2a8d679df82dd4ed064cf4add46db54db1dcb01c9eecd7ecdafc558b0f4ab5d580a2cd9d9a510da38b21bcd11b8ef20b57d47c1a561945153f83cfbf15632b8f30fa1eba975babb7984a4cba1d4a181a328aa9983d68e2dadf1b56ab8b7beaab3975dddaaadd2d1eb8e95e3eae1e166209c186666b5ab18440ba0444d990cd9627cab226a5f2fc2d874ae49378cfb5e95f4ecc5ae57a7bf579ca1aabc851c233b898c80c4746a073972e591f08db8edbc60e1ce8505d5a7bb5d6f6666942ec864848b5e12cb1148b0f0d1399b5ff35699d69553161d4b6b669dd93cb5a304549b7a2cc5515a71e2b84998e0d0cc6cf177299adcbc9bd6b3fd815fa6165a046969d3265b378b879dc9e994e072631d89c69959a36874a7de7fa666a1af716cfa9c5e87c191e23668201ab466ebb9a82195a129033828662d8c7c0ba5f7ba14d626b0a3d321a2d8d69ec78f921b212f5910fe5d895ea45c13570c69925d61ba9c2566459cc1366927df73d699658c4363d71a69f58c597fb2b97028461abb7f04edd0f16fd2baeb530001a3f02903aa4baebcbab40b7444febf2f00afb9ee6e4b2b603e898ec9831f0017b14701d5b230ed403ae5728edab3352b503b973ef8e877c84f94d62a67bab0c6f126fe011f5a8bba907439ec4cf9b7c8bd6217e552ede623211c373d7cf84855bd42314479e7884cfb9aa22d0b8f9d2c280df501b1aa3b346a5e4512fe1d7a035d4a6c58529e1a262345c799fb591e675d4ebc00b39ac3f377c6739ed005a991a722b6a45bd4c92167c366c19a66104659804574a56f9f68acc6aac870235598535cbab64c576bb785eed55baa960f53737c6767bd64f065da185a423616dc6191766a7e6df706451c5ca7056eac59e8d553625cdf85c8bf815137b0f182ab6753b9954378f742800a08f422a1b498ba88882e08ccc2829f694ba1ac8578944584ff984ff984ff984ff984ff984ff984ff984ff984ff984ff984ff984ff984ff984ff984ff984ff94a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b
  | 74 => 0xb635e639089fa0f888f04ba2cd16f109472c39a20a8eec79049723993ac9e8566182461a18f06931c5c7f41ddc824243c98925fcac42ce8c1131b4ce21b9039547ce100a235c4cc09e094ce2d506064c9e1b2a383879fd1bca141e721e176e67de217d7d1dd8bdcbfd506d35ec3c8beddcdc1baedbbc4b80b99f661e7ac12d723523e48a563c7b62004c0f784653fcb9f4cefa868629c55ce32131019a8feaa9fad849db0b0869470c30874c384dea7ecc23bb6dfa68f89d6c577ce2e5659a77c171b2c93755f6a6e615ac2b3095d172dbe12d14cc5b639429fc97230ace470d3b043c6306e14a7198b689d47dae1796368296f5e8c8b9a85f0cbb0e1d02ae43796834e53619433c328e59bc804afb52f03a865c7c6225871eff9da4467d646190be68770cbdf64bb550edaa615735e891b13b19aead48de50051a4e91db536223b5d27169e54610371cc16a868b05c836e9d0118bc5352d41e291eb562aac3866943011d7f575dddd92c17c1ed8b4b6aa61a3d673ade363a75d5d854f6ef0de0687c0520cbd69d84ed0b92f7a9a199994269295d6a5f75b9f3ae1ed78fada785e9fc9604a79225e816c9280a1b436def61f4e7d071ac0964a8ddc436af155f5b5c4512d68718b1eaf25724d58945ee720522cf2ee1691a7dc6d20dbe15f2e1997f360bfab48db720bccafade30bca1edfd2a8a6ee101b54f2b570a3d4abac7c86dabcf6b82e70940b2ecae19fc4ec26d527b9be6252cb412d92973512a9861fbd63fa9e78e610bfb1d75d3930d7fabedaa05f1ed44b348a42ae399de8d4b64367ad44d934d24fbc40bb8af5abee78b482b85ee890cf18b4211ca3a045809d4fa2a5f62f334c370cf527486cf58d0e7682a0518b4a33044921f9a44b1e6262042432c68ca5eb85b2299cbc32c726107c59870286677ff5cf6336c9b71f256e92d5d0e869f5865a056c73c61d5f61a1865d8d6bd2157ecd6c8da6d6ef61c0969c19681243f4475ec2464ac76bd755f8385eea0653514efde5e31d71727931fe8cc0194fbd819216c3567e44390b418acef90dfc87c096015f9a7e99c86b86fc47bb088a8e598df782aa18146180bd97888f86c5d893239388394e959032084ff984ff984ff984ff984ff984ff94a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b
  | 75 => 0x2c2a5d5e6f46693541818ea0809464a4853569b2501a239616c8b648b71dcecea441d516646592ae4de5530563d75c5ee99e968bdcc1776a06588264124e34a59555bad065f48cda5aedb8f87ea107fa2aaca8e9c73541358d4201c818d4cae2d7cd2fc7f2c7bcb954bb3ec48f9ca299b5a4ed8a615b2e59392be52c3811b48ee0d03017d07b5c0de7e6faff82a749e42068d005e865e43fd1f1b8f8cebc1ee69cbfcf91e28ea8994ab713abe1bcd2b784b195c074ac7d8d3f9b56b48e4f0126934dda4a4496db228798e22adecc6645a9b01a6bea20462b22ed7945f4b349571f1d0420a6ee179656c2f535837ac3dc8594314f91a02cdb375dd3307125aadb4260903909a8fd1344fa238484265ecef787672fc219e1c5efeb9936f53e8ec84b1717a396dc24360329df36b2849ddecaf333c7ab0d9daa25b9172b0aa9ee1b4269351fecb390e443696252ce0ac5e5b86eebb956a48dd9c56d2cc415b6890eed2f3388926c85811f975455b1bddf84799e9ca2e7803d9ea772cbe6119649a557472fc2a76ceaacc924b377ea6631da2066a8488479a7315a7e9da51e72e66035f98d8679ac94e968042a49a277cc4e929acf1787c4d0d751371ed767cd25b95379e7d80d1591fe057f980d8fafb4ef752f7eb80c2e1e58d2ba901dab9ae77b0bb1078f6ac264a87198ac5b51afe14626433a6977b380d15de3d939ae89e25ba80672f84b0a531fc6a2853086cce73fbe7fd6732c07993846f19c84738f7bc1f5a03e7005e07eb0a0987a844bb9721e4d99e5bd97aec0e7286d1ef8dff66422de779fccaeedb10e369b08ab46dcf3a34debf7c26da644aacdb36cc1ca4876fcce925f3354f8db90384a8b3648344ade3ab82169489e07fc90099d9851869e816f3a2a877ea306cb61793d38ab7daa877f797c2e9000004b3da81c315c5d96389776b0b813b4695eb6659b6a94a5f22c139ac76e7b78f0d72d7a57c945098464e9b77e8f6172d4ed595f9415d7b4579cb764176937465641734b162d789110294d4877f0c7c85a74b54706328e1b86b2be3f734991f88b382a60f48a493a2d49875ff85008b1d247657080a69a445b3fbc063e44a46ed811336317f7c36c91d3e87fae93d4aba5b586eef9fa9e5cc380000099fcf5b7704a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b
  | 76 => 0xb539076d00a1e12289f05b629a1848bbc63c3581a511388d649828f17e4a9063f18244d2191c61e1cac81021688a522d0a3c277cad52f54b8a30ecdd41cd43df884390e423d24c509e0158d2cd060c0d251ace39967d152f61c9ee01ad6bdea04e4c5d1bbde3bd915d47fd8e4b4e9ae0bd472cf94bd8e8feeb068642eae2c1ac59134b8652c1dddfd5d032273bcbbd7e303d0a7574a2c4902183cfd36bca4b8b1c65ebffcb7928ce956e8946ba073bb57bcdda445b97a7a739dcaad3246e4b32c1a330b23f398db051d7756b4525297ae52d87c6a3e54757305120a0cbdd358f338611bd82aa934da7303997aeec26d629b30dc97540c0716c5832b816410d17aaa5e40905fee5484b8eeac455642bf52578e57c37ceccd91eac25f3bc3c2068b1fc0b2a7555bec0d3224c77394c61ec7375dd7ac4344432434f47e898824bb8a6c6d02808bac65426c2e16c00ae8a4c1764e9d45f4b8c2575bad15d518b95214245a96e7319b4c83de27678e19ad876dd3decbd7f315c2f1748f9e67a6aa9db2e175869cce15062202878e36d99648d3fa89cb9fc7a192f8b88287fe9f3da56968cebe3294963666b2d9c09e1c33507c5be3b6f8bd8178653f1bfcc4f4998c5a7bd75f0ac6d5a1cbf873f89a25a6f71586feaa9057f3aaf05adc1ed319b0bc9b873a566e8d4f75df0d5eeb3bdba572e11caa8eeb221acb86eecbdcf23702d8b318aeedcb7f0a598855fda84fcbf82ab288ab972c96eb9d43341e59a4eef7420ce5bdd2e779bcedc4e13753fd3975ecae17f1daecb6cd570d04f54ae1d6cbc84d7bffcd85b5a4dd3ab2287a0d06bc5d0ff4566b78db8d40a592d626ad175f50eea69f66037c639527329e31e2873d3076d9f126bc6a1d34e7389e62b33fe2280b487609b01f1466a45b951b836c9ae63650673956c4a13bbd6588cf376816364f7820875c1e6e0216f9d16a5376678c586d2674bf56fbd60f5e632da703ae69a6e5fff46782b5b4756aef46e87162a7933fa44fca8709886b3795de66729e578fd595a84953c791e2d82dc68aa199b8df963278718c86b50863b685a6299db0a4b0e7cb58735d354812970c895e6e9aee284ff984ff984ff984ff984ff984ff984ff984ff984ff984ff984ff94a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b
  | 77 => 0xcc44682916a8d18e0d046e83612110e947b244e25c1380a845a02c197ccb5464b1aa87751ebc85c2224913260cade2d54b3130e8d6c3514d953840ffa22ea462c96413912c505e84be7998136ea7524f21a0be44ba94255df23efe882de62e6b1dea1d638d4ddc8d5dac5c1e3be95d46dc7b7a8d7adccad7ba0825fd21a6c98c31012b8585c6a8a1d02efc58c5641b21e535114c913cc5a05f35abbffa24dc47bb0c8ba37cd6c6a047b15a7709c8aa7a7b97aab43bccba7c9c98ba119593d2ae4d028e6b1460f1b0c016fecca1964fdad68197c2ce265bc02845d98dec4b961ec2902145b61e86641aba7c5bb8ae1dc63932f7821380ea75704038dc99e80e4ecab89ce090daa8c6549e22d0f3e763cfdb38ad94f1ae2d1afe9383e1bae1a10eb2e65af054b382b6e15977b1c435109cd072ea6b98858302aad560e6a7e3ab822a9c14768ab275f44d73335851a8925309598df39629683d6dcabd3545c9a49069816e4434ba9761a9a6e55b085f4ec6e89db1066794db5426a9e9c5186c17deaa6699cdf0197f8bd767597b2a32c69551655e588f0231bf9fa6235aa9d11e4ecf9219e37218dd0e4ef58ab4264e84caad557c672ed36087144dc05970a05d1a57754dbe9867cad5df77e1c5d5846bf5ddbaf9deb2fd31ae0fefa3fd24557cf76f0b76273bc296c131afc12c35cc124ef1a3ccb332bdbc31aefb8db3bb20d0aa1ea6c8a3bd452dd2dd001d7955d5d3b19d2a1c138bddcc2464ba17b17ae4249b02dbe6436b50ae7ea5fbfdbadb27f002ebd69af50382af6b966f804dbfb0263056dacb1eaadd73c380ee703a106ff1944cad4607ce56fa0b9d25abf6798411f1085dd5b4411c0a0a1b33bba5064ca06f863a747d5a1177c663e959d13f52e03ef3b1199008525ef2812f49ae945b925cb835c44b6d07b6931e645366955364cb166abb5497f65a35653af561716805079cc86b8686c9163f28a4588a66a18677737402f638106a3f664b316bd0d5f8d65ef2a6525d544435a1f6647039336d84f88843de8b2db93958874e2857dd871be6f11c8969f9dc4962802a6e75942267434c8fed9a47df75fa364c3484f9178cd17bfbb850b1900977c32b85d939cb30a9db68fa7284ff984ff984ff94a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b
  | 78 => 0x22170b22dd5ca02561450a8c5e12f018f50507b63879cf90169664b52a7d4e0b212f24c3632f8d993b50ff643d921e49a136751d55595dbd7e166f9abb3a7a7e050411d353fc0999d422aaa35b78c03d980365d7836fa9673aaf68deaadb75d51add21d874c9adb67db029b0a8b44ab93daaba79eca4d5729a624440289c84d5593175f869a434ca1ed7206c867b3f365f5750665810637ebdd324f3fca4acdd9dc9319a50bad0bdb2ab139a5fb693cc8c917ca2be96af99f8b89a61693b29a992d5f52ad4c60daae1196f4a930a5309b046d98c4ce6166d5af7a54f4cebee79e2b5e242ba4ccb15aab2acfa012d14065e3a9bc2d858abbe65bdc2b721f7c8fc55936343952555b272d781c3fa8e21cb625aa130aedfdf7e914b3adf8d245a14b507e19d8f0eb8247e76569b01ed4bd674ef84cfaca755b1236bf259e7a6e59966b69b09adaa81e34367879689fa13e53f56c459841c91b66067ac40345373830ebaaafbbec91e4eb75dce978dcd654f67afe0e4585fe5be2a68bbd8bb7735a14fdb84f0ddbc76d10e060899fd9e912989ea510e87b5a7f22a24a22d5886a2a0442873067448a732a575da1d1e027c5ae0e057843e1d6b486828d8d1e5314d7e146e511d2825e22dc20e68ee98c5182d3e3dc6c38831e79d04da2126b762ad3759a0e24095c4f421d6aadce731aacca86ac5ca29faab0caa0e6619bab136630eaccd75e55b80467a5ee833f7c36d2d39f9a1c5d63104db06cac0f36bee0dbefdc4c1c4bd286300ac8e9e85dc5f408a188d1deca63daf5057f80f300ee401dc06b572c8cc655d8e1cb6a3990749012a9df0dacffe4697921f4e5462bf53e655c0cfd65d93a391538590b3115e7e90ca3f7a7d50fc341b8acccfaaa185b0cabe46ad3cdfb7fe9110e62e2b2c1bc86907c59f8a6b24665d436198667e5f5f19d5e4b76319b6d3a96cf7574b58708a55024e597aa75ea464a11479592ce3f676dd7b50c6496b696276deb86d48a57a17533cb6183f640766f17d572dd2b3cb8598f913e192f8193cea97a9298c9396206817e16bf8f91871814a5800b5877599c4a68b8fd755457c8607ed57763cb6ed26960958d0878762b8f3b17b8308ef42a6d84824458a9f3737136a573b52c5697d24a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b
  | 79 => 0xcc424600f721f12e897050c3321858b9060836c211136c72a4022209504af45f0176462f19e06b01cb47a41db4838224c9922780ac82e30bf3311cdb41ba23c1c7d1904a232e4e88a78152b2c706174cce9af238387b352e31a62d855cfa9ebcedc5bd74cd6c4d29adfe2d01ac63acf56cf69c50ab9f6a56caeae61072ddedaf7917ee6aabc007214b9050e844f44551fff110bc7a134085217870128b6d8c78cc6f8b0782039a9beb5fa9ce6b569a77fa497ac67ac3cb928b396d0d755beae9087992941b6672af4217dbec61264ceb2765830eb4274d7b2b0bd2470b7316b07b2479d810aa4b2eea28bb17ce8e3266ebf3ce1d7d60bfc074aebe251947ac18b9bd54e936169913ca7d162961e4e1f1e3d9b6cdbe765ef6f7687e6046336418d23129c04c31de2e8d2800a808d5b9ec1bf3a95906849af23a7f059e8eb6d91ca7d5d35838f02d1ae2b24d7558b0d2d4fce7f934dfb90ff5697ec9f17c57c42f03f32ceef5b7d71e920348728d5e10e725d5c477726354c55622b5c46d7bc6db8a36f461ab0f8c22a0ace90622694c92e7a529393f052fd88c5927db18f3fa24479efa2953b926b23e52988fe539d6cca1579b5b9bdad4c7a6f5e07c6cf558c975d51563af591c90c5257d855d718c20d3b55aab0364eacb7e6dab3d02f28b7cb12aecbd6904fb1362b36bac03db738b0cffcd7536985aaf22305bc07656758c945f1aacad197110ecf246d901a821af8d1a6d62597ca91bb3c537722cfa869a446bb5038c1270cc6d44b8b0d367449ce35ae1fde42b758113ce2109abed3149a7d244f44557c0acd5c07155ed5a21bcf9b370e69aead0029dc603b65f8aa34f3c71d651bdbeb8b559310dea3e6c89938e94f03dd66632c40c87880717b16c79d54e463e8f8dab26ad5bcb9425f44f641736cddb5ac665d5256c14c5c3346e55d618ba648b46baac640a5628a05b09c6f75a6c619607d065ed76c84161d9061a585f82a665906d35c5be3355d0b3ccaa69e50708c86b5cb65dee6dcd18e57996aef8939388f4e2c7b07daff8e46b86c7e97b058efe8887839740e935d58b4109ef5887b178a65596ebf85c2685d18698626779a7770884f7789909b99b584ff984ff984ff984ff984ff984ff94a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b
  | 80 => 0x1273aea052d3231b10de07924261d39408acc4d51c515acb365a52aa19b8d007261fbc81c21789172644a612ab0b773058ca3371ce4c3af0ffb44511a424de4ea0a73960730b26744d281bdb3ccc80d50d2a5044d6aa71d8cca4dcdeb3d43ae17adea5d3abdbf8ded6d803d18dace29be8af2cc312b19b9aeda19c5a3ba95b185730c61905f43409efdd197f819437bade168fa628fe541679facb04b69611bc90973daf8789a47542c3d9c7a3ce59c2fe37679694baa1ac89ae47af735c42aa62169cab5fe50aba9205931ad8175cfb29aed357e9f5d54bcb11816b1ea8ad62f8b5c09c8ca8b742f04324ddb54ad8396060b0d4e022cca90638eba235a1a2f2d0ac8cd331a4e7cfa0f6e024376a48cf42e98266b9b660c1d09d7a42e52c0e08bb17d5811fbaa763a12ee4bb51bdab5677b56b15aece37fea91e74dfcaa9bc31c65f8765f2a84b585de723af0826c866769efa612d18a6025a7ae8e4cefa794adcd7d6acfb5d687cf1d5c5c7bb421bb0772c5b0c07af69b8bc616f97da4750c13e1e622b5cc7870421ac44980a6b5ad99f9e66cea77c2866d9a409c0617a4ca51869f329d1f880fa66d74a4c562fa531d51eddf76bc5c865740a9884d47615bb6f74ba5a85274454f7286e029edf86a291f984e0b02deecaf67aab44a300e760eae8e3066cb73b333b9b2e266d8ac5242c0f6c2aaa8ecaa8e6af1f8a46c68652b6c52e1cfc104b116cb0597191ba95e329f0be4be65219a22ad9f181f08cffd5f8149df865dea33758a005b348d67d0d6cd341cedfc3b7189e1514529532db2a26774f4fe3ae0cf4bd2a4896e0eba95d8bfb8b762ba18ffb820a472c74c7ec5f0e1d9aea73c827b003d5a9661319c477f91a36fedca0696cd70998b0f1b0ba1ac6bf4fe81fb90dace9858cc01072c516173a6709e70ce768526616ec687c85a10154e3561d8372d6b51d5052f5871c1660d804b2bf7182b61fe067e5e5d03a5a3236774e5233266e28694f670590593266a3b76467a6b3305be1d5319673e118e03888c6479d558f0d2870aa9f4429f4377e81da02357dffe65acd82ffc8269389cf993a017e05986a8b912377f0e97e2ca876c392a248a1a796299482f7ac90dab33384ff984ff984ff984ff94a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b
  | 81 => 0x1f37aae8651baf29795d4b0e54c3221ce8df86a03be23cd1449124d22859708be43030bf23600a633ad50a442e11a3494536d528556c5a4d83b6681b20389c7ad1028a201487e9ae94002b405bf0c1e99c5b72374fcfd4a85033a7ce5ac909d659ca11d11ed74dc0b8d0cdbe96b3a3be36a9dca83296c4894681833be99f2153d70f89b69a5bbe8df690fe5d7887c8ae5f57508818338c2fd9fcc6fa6c7438b864cf83aea8a0c3a5a1b054b3fbb8c4cbca823b74c5bf1ec196bcb7a9bb52be2c0997792ae5f5de42a9b4e1b2bccc6d48a62f940ae9753662ba8e2d5fc2e7c64d08b636999babceb55ec1cb99762aef3d6b453a1b1c114b8d08b884203d7052f3892e543fb3a549b4570b2c4c4dba5e48f44f7d3853e81ec27358d71cab85edf36324b2a98650036c4872cc6701e4f61a7e34e9f5895260ab2d1b949f0964fcc8d6d7db6764a0f0460fec3814faabea25ae62a0cede2aa01451585b75ba37dbb8b62915a168ed2c6db1db48974ec1d7297bab5c3546f8c5a4ed6fac1812f69d95c79f6dc9617db8ea4e134949c6e4a99a0949a7489f1a28d96a630dbed78158a09eca5adac64da241e5caa95f26664f8bb1535ef62481901b64659ccc685e5c2ab277f29dbbe812320d9a5b6fd8de347c215beca4c66bf03d5d4ab7cc98f069ab8b7b02cec7a56ba8d27ee9a0e383e7aaee3469b0bf4184b5ac2671ac2ceafd88a2986d61bb1eff23a6c51074d1cbff5f22f1c273eb96a9ba9ad41e84b56fa509b43237e9985c7c8a7758fb6cc83f7fb50e0a997415b578588ef2f91be25ae3935a7e8b10a0558c8b2597d6ea150dbd5d626b9c238c17919ffde4b6ad8f646ba0df05188c3491b89362119ca26db9cc2a19764d128de4c464820993c65699da43c8c5d398c5bc67af5b7d2dbc817b3d76389657953600645ec72471936b332766d06f11c6238267bf1638be754fa6ff9d586cb5cae46fc0a73e2f2efa26089772429745b52f8116db7e678a46f5da51014426ce5b84d70a67721fc5f4a28f218833b78f72a91a56816a08d3289242775ac620955968f1a9e409d26885703976ed90846882ab8d8f98505d98fd3928187ffa78959897d8b7c3c8604ae611239b24a5db2b570f59f313afd9fb9df8651274a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b
  | 82 => 0xe33ae780f221c11d88a45bc3971b40a7870e3a21d60f6480e47225592449fa55918a86af1ad87021c287be2258880219c8042860bac2f68b4d2f54d351b163bf87e710dc22e44c48a2515b82c245fb0d069b223af87ae52c51c35e1d9d9a8e394e11ad1a7dc60d3e9d5ddd1f6ce69ceabca83bf40ad08c19db4b45da121585be0300927fe7bf0ca1a5efe7e7fab4279a226ef6ac860342e1610451298b2c0c6b1a84ea4f7ad8d9a79a11e9f189f05afbbbe0498bd709492069f46c1a25e9426c995370aad2559db009d8ed8aa7f5d33a99c58ceeade957992bfa580f0b00351acb6875a062c08e6412ae88983cee456451a350518ce6c90c56cb29c65d706eb26978a4bdee7ce0f85c57d2426aa592d7dc8a1a9c3832072121ee8d8e41ffe783ceb48a510d565694a719926a8d4f836b4e762ce991db8a6a2bc733beb1095d3eab3eaa1dd80e362ca7147d67969140d45e62ccf25f4c4c6dfa32ca47a304b653ccd5a98d0f8485abd19e70661e9f4d854d01da0d767a1db765a83161876c18201166fd09d6287ab69e945a810666589a10a779897025a1a19412e0d5695fa9dd58964a6738f9ad9a5ccfa2216718e749bd80eb4371982bf6a5e600d976bad67c41d645cdde6499584b780fc2111e80c99f118b29b34987a944dadc2ae57312d3ad4da841bafa4eded3913c6a377bfc42f8a8d16534e53c595ab25e85f671a99d3a5a79979157ec20a957da7e6ba7cef2233bfcd6fc4abb8eeac3375166e4621dfc7bec3b78fa0fa4264b0dbb4365ffcee34d1eb8cb18546a5370bdfdc53c3c2d07b26cd8cb1aa233f24a8619f0fbd59002ba3446a5a6cb969c97541cb975380d3ec22db4c45ba68518e724278c3c63117daf728b4ebb25cda6e87e4cebbae899a3caab87f395e95a792535e576c6aa6f34e6656f53f985b48f561ab61e487815e6440c57de963dc669edc5f5925e7ef68a5f74f105eabf6b62877fd864d435fd6a453f36ae5879691626136229e61e3c685f535ece5a9e96438c6c0ae851498bf398d09879d3967f5a91e9b790f179c6696e06999ed92e9f8b633927836dc8789955b3fa3991fc84ff984ff984ff984ff984ff984ff984ff984ff984ff984ff984ff984ff984ff984ff984ff94a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b
  | 83 => 0xcc37e7250422e15b88885402f91610c246b84491f412248b04312720b7c97458c18e85e419b06c81b8c7c21f5082522548d828c0ab92ac0c11325cceb1bda398c7e3909c236e4acc99094532c685fe4c6d1b3839d87ca523a1f6de78ed43ddc82e1d2e078dc47d58cd5aed3e2cb32c43dc774c032bf40b74e97c9626aafe7dbe74f6f67cf9c3ec20f7b1885876f9f0b635831e8987a43c5060c0d1100b14eaaa8a981a17095b89feec5abbbf4b283b1d2ae69a8a1a22e903f82499b596c47aec8925c8a472595b31995937aba1456a52652d6b26b3195d65a737d20a0ab7868bbb566da64ee27f60b834ed57c8ad4297434a8665808cf7e37cfcadf18db92aefe82a046b5662a731368ff6b9265edb927fa85a14bbba4bed2798af3346ece1b6d28f298b05d72d6676e4b4ae01d90023c031dd9a673dc6f2c7eb0dfc7ac6c9c3e9d77419b9ae2de1ce639f535eaa1b5aa16e9571ed5b8cf4bc6663d929e28dbacee66928f7ed167945bf1172d11761f6f9ddf01a7995989b56cfc20e247b31d9d6b5c65dbd55719bd9775938064dc88fc3a3980a49ea29c4945c247fd9acadf9eb96e25e38576fe2580a9045a49bc7c79dd5b875a51ca5b63781783b5b925d1707b23d92076555dc5e266fed6ad1697d1bdffba42ec56ea3d7a07d0a96f6aaa4acb37458dc082b0815c46df2dbed16b2d1d8a326a8988c2753458f7d0f221afc7542ae5380a66e7b7db4f7296dc729721d8bb31cf0bdda256e0436c37efe5d1a5cf3c96774c4ef4c719000bc3f86d284e89edf3c4ba08e6e70f13e99e82a3b1ad827e7151d1cb9ebb8bb654f0ab7c9d9a0bf50981b6b0aacdc7c72e9be7934cfb37983b2bb533967bf20f628777cb9b677f7b08a5a7c1e4d42e8dd8916cf24bfacd9908bc7f26f8a3a4fca8b05f9c756bad6a255666156b7635a3df6b6ee61ea26671d67e6c6ae75628a359d8c547c95ff596c447712ab579854cc2d5ac726f42a729ba6780354d5d5ec545709558610674347007e581bf5b89477a929dd7d7bc148c1d1812e7728db7f96c8dc02943d69ab35779248bd1498e19872b76be7c8eac283d097ebb18a56d89fd25a5ab7e192cd3439619384ff984ff984ff984ff984ff984ff984ff984ff984ff94a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b
  | 84 => 0x27d8c705aff6233269370cd46d13c1216110e8d749da6454eeb3e555b0f9a7ad693aa4fb93c9904344953474d294a9545570562259c16cd9dbf7e9e0994400912d310282a5530b9c5813b2f0706eed55eb6c2608bad2fbef99bb9cce0ad3d2e135ce90c816c7bfb9b9bfbdc0b9a89099f49a7a8ed894b1840668933a9518170ca65007687322e4ddf3490c8a8b19c4465f05f073966a1c727620f8e615a02dd03bc8c3bb7cb603a820ab22a341b578be593e098acb4ef3b41fe37cc53e4d3ba171d5f40826f4df432f554e12bcd772feb87e56cf8a1ab7b9ab40ad49c897c7614233415c14cd6005e0dac9e5f9726cc23ed6c2531ad6a86ce740cafbd9e5aaf2c59b42b756a9fa7122ba724c8b849b553019656fcf95e6d770740901b52822d0ed23c88779bc71680d34d55770ad61eab6e9104fa07651bc2245f1d698f9160b429df7300cba3bd379e35c962deb83edfa7a86a7285a34ded6f873b253854920bc8bbaa1995c8871ec5e26486279aac762c99f4e571f616e4c7ceea492f6c265d4c25e53cdf68832fe1861ac09a27c08ca0979865bfba7d13a89b6bc8ca381e6f907fcca73a76b7b1c1fd7d2a2be4880dfd59dd52ff175276e749c9ea7f79a215b67a1d77916fbd22c96a6d72277a4ba951bf99a0a2b25bbb3f2598773deaa72cafbab3380be402fc9e9dac6f4c7ce7c67862a3f1bb06e9a16eb7a6aeda28419a0112da2dcc1ef8394c882721b87c9a35a1bd08b6578c9801a466d75c54d5c35e720b6904799bed1bf62d3bcfb2c6c740f4d3605372f8d622875236560a00c038f77d12c498dd4753fbb0849f2c8bea21fcd216563acad02a9615bbc9cb6b6372a6c2575bb06b154c8f37362a34fd21b59977b30fe9f6a246ba885eaaf8642b37431c9b6a85572b262a015b3985979f47833638754504c7ab4a79273696ea5c18a6eb6c800826f6325ec9c651da4d309305da7322b70261736304e6e4383d4739a78179e542dd556037101a5137e5243269d05731e37c5c3689286ac9c85fe169b33ad48b6adea591417ecbd8257f990c4a399f9bdd16a569772acb21b17d9876ea12581b287de7a301f8ad7680b338a881840be8cec68a3aa91397814637c04f53113897838b88c80879b076843963404be6c6ec844414a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b
  | 85 => 0x16b4d4ae13bb1617b8e6c81c39222191789b054024113b0ada62f3569b64e7c7ed1eac82d24709c6297093f21bcab52f3cc903640e0439bcee841e51d925504d90aa695b02dbe6214d0d9bf23d0682110a6a3b54e6ea32991222dee37cd6d9d676dbdad5b3cf18be61d022d201be97c922cb91b98bafc59823903457e7a864983410c238070bf6ca1347055a7807c785dd9c2e8c390fcc1e59f0d3152cb982cfdfd2b0ae6598a7899197bda976c350b3efbc778dea7e4c2a6591d7c3d0626da86557b36bc6e4f00317f5679aa49a665f35cb98b86ba476e179f7c48f76b1656ddbb8ba1e9fceb93569fa60e146d0ad847038ad6197c38c4b777f3b8289de00f01aa28257002029e96ef95dbb6cd27959035866d0568566fad2b92883d447b62c0505849a7ad7b6e648729ab8565d0c82309d5e2396544a5cac4ed540d86fd51e7ea0c90269b75d5ec065f354689ae6e5ce2872ff2929bd234eeeee31970668e964b63a8acb72ba83479b6ab6e77db4507b131dfa77c639dbdd4cc8ddbe07a7b5e38975b5191445793185928e2de3e879362223379cfce69d0a15c26afe83fde02a48ddae5b1d901ee64619608e799270059c8de323a98bfa681bd6fa776c21deff746f626ca5efbd0f1569491e0664f3d9a36bb862e91f3a223ede80ba88b0374d2e86954ca8e7b00b6a7f7abbd7a71ea8c98d9992f5f59f5b71e6dd20e6edafce6b69c4b6dc45d244e1bd745129492aaaf8d2b9b17c8b177efe2d6e462c665dff72346df713d8f3b3a3bb1bf54476accdd4adf0a2373d4761dd113a9dd9033f406aca0c9d11be20c32c16fcaee0285b63bbb066697ecda3c1f6deb7772926ff04805b22bb77e29b8e31ff8599ecba24885998f3e7e285252e5c97ea32dce6481dc9ac9a6ca94fbaa4ec4cad4d521a26589369a7861ccf5bc346004f768cb6f4f471f5a6a5955c02b656cb63c3c3b6674c25b771e66ce1a6e5a96a2a266d21666925367b3e5c64fc496c1de671ba60d576e70d704a76b6046546862fb07e6ec78d4841e70916cd92d46949f08e6987a62e7e650946ab9718c965ea926c48a41294a147b6de9957694e51792438d93a8365681f91826b482067818cf9a0da8bb6a84ff984ff984ff984ff984ff94a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b
  | 86 => 0x9e3ac55934ac613509285782be1560b707343c9211906484e4d6275912c9b851317606451adc7031b887661fac8a1231492d2664ae72c14b9f32b0d5d1c183b087bf9062233c4bb49ea15282fa261ccb57993b38667aed34f9665d937df3de409d78eca0bd37de856e08fc72ac0e1ca22c40dc099baeeb3cbacf86d1db19bd83e307f67dae3b2ca2a072d70899aba785dc4306cd8ca641f5236f5028b9961ac239762a018cd84aac388ca90a2b591b3359a0a9029c08598e04d9f8b795432ad2697c46d99d67beb1a357cce9e2948b3ac0e9631ec7686761b977d924ab49065afb1b30c21e9c6d741a3a7f949bac3536e333dbcd8720bb366d3c394654ae4c4197609c650624771f8e87d645a4e8911623d92b938c793c413de6808e3dbce6c41658eb8df4ab2e6705508995eabd306016f6fe6b251aae825f613f2ca43b534e6937135b79c1fda72afb4f3381ae125e8dad1f2a8a892d0b33fe7907617bb607597b6b105561f6158db87180335d1ad75eb9d41c75e058e4f6cfb608e6789f1b695638058f3a6f9fdc08383d527bc1a87527aeea961cc6be991fe6feb9e9a695589c3ae31afa792a0a2184eee913c62578f5b244eb5ed9c6b83d86d17240997fa8110e047c2c759c2f159039804a7a041d06ec9692e901ae92ebfd3adb9aea52ba23a7573ace1ee46fcd2030bf87e742b39bcb4def2d7af6aab55bad3decda48d05a5a78a895ecc48c513b738ed50bb209aaeeeeb29aa29bece228e5e3093f1dbbf372407b55ed8f81d707324614ef2afeebe0a0c39d2d6fcacef8cdfe9ec1d8c7b12cabea99c582e6e97b478de67246f940e4c865aaed9c5d8d7368287d92af2e7df6c4388749126712ec5b3474b1978fb7b1c665e63cc8c239447b63e52a4b4bf8a989f5effced9f7dcd2ab72a515bd343e1a875e4d687c463ea5687f763f406fbe26d0fd64a3b64a8e6335262b5b61f10673bc665014dba55e66169a48645f36af91652ae5d6606657a635233af3f6b7f054db36ffba6b15564e78938f0880dd866b590450971f58955c8b0cb628988cfbd875fb708b17c2d99af049447a720677ed9f84239947c9908ee890b1ae67284ff984ff984ff984ff984ff984ff984ff984ff984ff984ff984ff94a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b
  | 87 => 0x1dd82ccb64a55424115e89f25ee31e9ac8b787403e19ffd1fc962487a949484a9e3074cf5365ce7e39f0fe54449217483d31a54b15d156b98236635b6f393077f8eee218e49f49f8544b2af95dccc54d9f6b79d74f4fed668cb7d9ddccd305dd87ce0bc5dfc217c498cc41cf1eb69ca3d4a2d59b979a1e6a698a11419f1cb6863eaf6847dee42c6611f916808cb5475323d210595852ebe14211b50527c089bd6ead2a9d559985c1fcd0663d5b4784b79aaa5ba80baa78b8baaac1a1ae7994b105d34c4bca15c9196e59d9d4c97e5cd8a18116f58dfa560a0b361529feaf80738e0a0650bfceff3809b2fa6168d2e98e6a01325e9d588e6286d4133dd96d00e2b2a269bf6765dfb12c930a5ca62e57e73dfa9bedc4a6dc7f6f31a7605bc2c2c9735e5bbd8dd8b4e89d330ad9c0742a98d5a6eccb88f24c1eea4255e22b7124fd2a63a56c09c8bddf73a906d2936aee7d2e8e930ee0dd65f4d73ff3d75664fafa0da64ed965502b75035b8ba661256f8156212377967935b021810fd807778196093c6188d1ffd77ca9c768a7afa6d1896e8a75caac0866c425fc02339f8c75a51d9a88267a3a7da5a284f914f9f06d53345df98802f8de8969ba5f6ee56a25c1366ca2dc0177585962115db19c25b5e2c1cf19ba53e5ba8bd65309cbb01e6bbe7933e3aa698ee8642fca3ebb3eb7d184ee93b95b7ac9a9d9e36e9c1b85f307abcd1fb35a2b6a9ed592509634459d0a429f368df5af0f5b3adedc0f6d9fac686a132bbb3b767efb02e81ea9e2efb269f470b8e9efcb3527e7afe0f248e032c48fed2608905082054b3f81c85d9f00db9e965369fc61b06e0fb1f2b5afc7690de6f7526192db894e462273a4921086ca30db5c7146496adfd5167897563118fa70bd39755725a721d65f06637c5470cd1712ac6a04665ec85f2bf650ae5234b6140e7a4ea5dc4f4378561588672f25cebc66dba785f76abee6163a5c2d553165671076f6b84ef7a6a05d5899f4b5e8640275f25d647b55fc476b7847dc3ca756b7b09c8690575b5d940a5950c15564371b9b7f2b77923b8ba95b2b9db681f7b0047c5379d0f2a1f7985c240d8a869b337b4e9991aba78c28d42c74f8171315abe0d9039e8683b92ed591472b12134a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b
  | 88 => 0xcd33e624ffaf015509d85263271498b4869a3bc1f611e46623e827512d49fa55214186451a586e21f447c820c48dd241494a27d0adf2c18c4431d0d4e1b6e3b987e5105f249c4b88a1715602b7e51b8c531ab539ce7ae13451725de30dc38e0bce1fdda80d650d02cdd0bc76eb2ded161d888cbf2b807a779acad60c6aeb49a1490d6687b7ba989e6c70b8b86b646046034b068e8e813cb55d61311a8b098b3fba87ec8adb314ac179f3daee6402da18dac1c8afa8c5db3dec21ab7e560a42af5d4bb4bcd8632fad934eb36c73555f5ab921b684b52d472ead7359b24a57465973ab859a7c90036a7ab2d8194f8d0ac5a9ca52c97328dbf94b99b8e09c348cfa490014f8fe5198de0c8782cca7e13532cfca32749d064e17315d5ec4c3d4a293f19d0ad11ddc5288d938f4805143f1e1e7d3ac59fe34da4a11c13822936c50cd644af2578b9835aa1ea31b410696975601ecad58d4ebaac5382b28df20ce9b215c002085a90517896175ff6b801cf72710d5bbd476385bc7c6887213967a639e1b2778c58fb3518b1b1619907a62cd95ab663a6a58f5252b9fb2a58ee83d2274bca799a5495958c5fcc48ec2abace72a51bb15710517d5956879941068a19658c78d85bd6e73c45c8bd4407db20a5cdb98c80bd2cea84db0d46c089d3e5e2aeeae4dac642c2a76d215aef22f5a2b1b42d3dfcc0fe9956ca4674faa62ade68d29e10eee40b7ccf31b3b857a7abdc31e6cf36b56e6c41bc50c72e4873c5ecd5c5feecb51ec730170909a445829296805f4de5a21ac9c3a3d760d6d47adbc8e3d3dd7b740dc1e1c6fd9b1f971de6fc4be0e50bdbd37c3a1012c9e75abf0418b772a3be10f9725c54aa0012a6de64dd4b812a05931de1e30484f7ca7bd41082961628d2bc9b0a453718a5152cf01a6950b6950049abc54f866266263dc16002763db668f9d696457a3136d8d463d425fe2f49f3f5ca737116766d6d58636639125dcdf51e5762ead6e2f75f22d3bea66db1071277529065c29c5b76659c5e866e2953bb9752699cde948c880bf57bb7a8401f8340e8863b9b7c2929899d06a8e36b894458944584ff984ff984ff984ff984ff984ff984ff984ff984ff984ff984ff984ff984ff984ff984ff984ff94a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b
  | 89 => 0x9f37c71143a740c108a05002c517e10106ce3d61d10fd46ae48c23e12b898659518645f819c47291c907f41f9c7e91f589872758ada2ce4ba13080cf81b4637c07bc107a23944aa09b194832dca6144c709ad139867acd2fd9a24e136df76e8efdfb2db08e904e0d0ceefd1c8c727bff1c6f3bd71b7ccc2e6c12058bba8b158eb714728e64bc02532cf1fdb8e8dc0b560208f79e69dec571234dd1959b012a00ba3e8a1d0aea49a71a052bc3fcff1cba692229304a01ea22bb983b147505aacfd93716a95b6717242ed69b6c1c360b02cc656ef2d8555146a1b4980e2acd862fc2f075b2b05275666ebad41aaa2df7f61cba9579af5cbbf762a3b870da4a0e85698b0ccbe2ab2ad4c172d35105679cd300c8364b9ffe4faec4246753cb61e31770a03a7cb512f5c9f34088a0405b522914f48fdac8dd15c6433f172191c1555322249414e9cf8d7b8ed92f48a9a7bdd910f320f5f2a79c9d4a0ac072fc0e53d96014ed9974cb1879c5f3427b6f9ec3f71fddbfc431895e2167887d26085e4518d9a6d59de24087315e218a441242538a27a29e3a2ce2799c95ef261608d7de625769041654d94502664aa8ee28df4742e160ef5f4b5a4e1798d9b520747f1970d688edf468784d9597441a119a1956e65dcf4cdf7efaf6b9e0a3dc379d5ab715b986b0fc2b6326e1aaa49d34486b9fcae880ba59eca45a93666d37b837ef946be34af4c1b18132125d029b113dc35aab77fa40b71260cdc7a17d365c3abe4ddf260b07227d05b2996df3173df8f5828eb41c60f313281379e90d48eda4dfc14c272d08c478df724c66ba845c2c97557f78bb8e27c6bcd8efe295cc194380abab2cf5e8f844f198df07311b2aaf3c40978c5a12cee60e73bc1be7740d36486a8ebc7e118c688b1d2a1721ce93e707ca7564e701a96cef764ec064d4e52bfe4ac55615f662388655f86ccdf586d86b9f25a23651d926d4546942163adb6a0ce64d3e6b811601b55f97a678536762255aa55f0746c7347bdde62b78384af63a1d84ed39cceb81ce08aa078fa157eea792d7a83640828998a420939f88c2c19623e8579d84e927ff737f26a91ec4aba617cf4374a2583d2b93f4889eb484ff984ff984ff984ff984ff984ff984ff94a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b
  | 90 => 0x2d89e148f10e5835f9cc4dba7a640fa160f0a973545b02d796bf769abb9dd30ed34019077472527a50554ef59396e15ee19af6d21ce675520a98ae64144d70a511553accd5eb2cf21ac9380e7dbf07ee28749c79c8154874e8c3cccb5ed21fdc1dbef0c340c7e4b9acbe3ebc039aa69a81a3c677c37941708d5c3332b70fb40d6a3172494e2beb1ddadcf18b629ec2ae62ea5179b83f6c3f6e349ab9b07a1dc003a4de8e2fa82093d6e1edc07088bcad7dc208615e826ab088e136c6a560a3a7d250b2eaa294f3c9ddb18892bf5770613953583888640704d2c8410d3ae6b45fdd2b7fc0604f8a87640bb4f58a3ccdff75bfbc20dede8d2db5efab0d2db8fafd2db025abb8905351a20a7c4d3b1e11be7c8b90a952f35d2a717c0a530cb96a406af94a9b50d9752d0836a77951752b22c1ba0000a7175d34227e9656575005595e98c145a0c6146d57ee22d75866974c728ef5e543964b2d5fb16252365a9b3c5d711e33ef5838751993ac571839e81172a02060c7837d8711787124a2f6ee359bca6d10209951e789fd3798759f2e696cee4dc09d5f27e7ea12929f798856e939d79c2a3e36948b62e3d8600e5d167179d7cb64d3d58d4170165a5164795174c258959de716fbc68f9c63099ad2081979c5bf00002ca70d6146b7779a5c22178ba593b348cf6e7092c9045ea592d255f1ae4b57cbae14d0d06e277d7c2ec75fa1afed3cab95931bac7af86886bc4ac31b6bdfec35c5bc6d528f3c703364b815f8e8378e47d9f0b7596101fc286d94254efce970a3323556e37d14ec600943990b7719ac3dedbbf93be5b9f37b053edeb33ad0db6fc12bd05d1ffd45c539e5ee5c58999c939df57a74506e4a80f448fd99248f31fdaa2e7d5a70a2e55374666f6dd6e6f9fb38ea2869830490517711f5f2e36090e06bd76e86f7336f4eefe5c9b07aa62814036db88693265e01766d505382056d9d5a150642616081a3b91f635b773e8d628f26468e6fcc85737d5d5076b05a66566647867bef0764bca55688ddd77faa96ed2c55acb68438843118fbc87e98f88abf4daca8d6108a69f97f807e2cb9b9ed9c07b7a8428caaf9ff6a7ad9e82b87905b4708b25754b8e81ba04f8a6ccc5933580df9a41eb9f7213649d58c5373a8c608ad4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b
  | 91 => 0x1274c288d31aec12e8b686c03491c48cd875a46426e94d49f64ed2d99ad4cd670f1b1470f20907d5240c9472764a9e29d0bf82e78d473a4ce353b7d09522ac4a589d4142829d44e48c3c9929343873d4f6c2065448a95f16c325cce588d145e01bd93ad791e359cd8bbe9bd4b5c35ac472c590af2cabb69f679c9b5daeaa8ada609131482913f86a00af0bab872646561b6f2f5708b12461d5f1670d1fbbb2c667c006adbc98b28c9e947a75ad788cce82bb78a1769a0d8d54a4c9b6a55383277ad9ac0a0e059c632385895897d364c2ac9355bac92ea39b5aecc5750ea3717447b57ad8f4cf683663025b5d3f6098b76a97b9e7182acc62f7b26bd61df2fcfee2a0044e975c7e67da68b73c788e556b68ed9694b09c252db62f686fe2932d9ce7097dac6a515f23f5f3dc0a501451665c7975a699d6514b2a7c5417a91784f9ba32b2fd59c56064fd620a343d2a6c75073a1383331fbf2d569f6a8a75ef597274d6c693055aab765ede1116d545540d62c55e8bf7f5bdd3a970d3de01175eb9b9c8433b99bd46f651704c9cd1e517989ac6db34993d9fd4b8103e68b6a4b462e4293cf28ed092d364e609a7fa2928578adaccd7cc5d8f3d5970d7ea83ead9a0e08b771ed8f7229db1756751d764d632098fe9b6df2a382a7533072fb9676c529c7e3e9fd87780b5c8ad844723f0bcce1beaaab43710cfbacdeb0c4ccf931525afa9486cfcd86ee70c945f312fcbc166a0e1b0c4efd24bae9351a17242ae7ec9fc293a7ee69b30f48d6525dc2b9e6ff0cd4fd5c0083996f77c60d842617d4bc79e7add0e9081a8c738ece8d02afaff6000c469144db748a5c92dca459e390b4d117d5ae23b6aa0915473a4ce63cbc9dbd96d4ebcd3a526950202a0a254bef554c0a9bf1907b9480b66e6861f6966aa35a85b60be36708965a075d1a374b137822242d314dc4677d1561526562bb695d26615c674b2559735f59a614fe6e0ff671ff5ee9e49f256c974606636eebc6b17f5e744629d47205a6cdc853194852717869083dfe793a692f3282f608cd26926cb8b218748ae8d98f8a2269373282a25798869c6dd9b7185ebf07149998b1a920727f573860228fb35a7d1184ff984ff984ff984ff984ff984ff984ff94a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b
  | 92 => 0x882b87f8f0a3014e0c345c82761408fbc63e3b11ed10008bc47023613e89925bf176065019086de1b787a71f70908247095127e4b322a34bd03344d491d463a547d2903c253e4f749fe95212d0e6158cbc9b5b396a7aa52079f47e9d9de4ed1fecaeedc04dd3ad96fd341d9b0cb02cbc6cdadc7d9c147b556848051552b9059ebf035e8911480aa0158ff5b8a0c3fdde1fe91a548a743fcf9f9bee809afa5b672a584b99e79818852bd7281dea713a07ba608a5a7bc35a5c1bd24bd5e57552a25d45d87e95539e2aec55140c47964392f075a8dcd481586e2c409769aa8e8676733be196782e3b5ef0394f1c290d61c5c78af94a31cce16f6dabb6bf58bf8d8ba823336fe68374bd08779c4dafa84bafee4892ad1b9253ecff6ea83cd63311ad302b79362cacdeba6d54b0aa8554bd64bb52509aa5ad02762d7922c69b4d4ad727e650cb6a146e5d26a11f1b79c642534da55150d647e07d3201fb0775c7c06bc1a0e84fd9f7071671a23b74fa5c7a565ccdbf296b521aa2069769ce34881920d3b80c5d4e764ededebb0a693e96839342631d394f36210c9337df8ed66eba7ad19eba231dc99fba7d087d311fc416df89f84b7ac69b7b96be09d2d56b38c828978541b22c5f8195e6e7e669d48c697f1ed339e4cae50cb54a6f0858df0f0908c0e125294a1dd72f74b3576fe53be94e5e41c888efdeba183eba69b80a6ac21b615355178b68e2e58aacaada3bdef6f1068bd4bb5f66bd7c2518669ab8dddc9109abca68838a2dc90a2d9e4039c725d8e83f99b7cbf5b07d654ec851d49e37bb374428ecb39bba1394da7ad12de975bae8358236fb50f5e720cac4686c899c11cd89b78f3f9448bee70a4c23b8246e2b952d93947e473bc90e8812c117f9a45e0471b49011726e0d7f14c50705fb2e69182712be68d7a67cd65908653036707ce4af3e6776c698e566d2c6b0b2537db6f6a5654f2667df6c3be5849f66a1569395495ce63afa6a76c64f49652ac51150638e2710ff734cb75f0a3bf68863788551d8eeb6954778457c75b219a9ad89233774e76f2917f48d7b784a71b79349d81e27942d79bdc1783fe87c609e291274767e747ac0648ed837e336b4fe48a0a684ff984ff984ff984ff984ff94a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b
  | 93 => 0x20b7c703635c0f2ad1558c2c59f2e91950d427673af9b251088e44ca27f9606b3930e4c9a325ce2f3b390153d5909748f92704f91564587d8a36795b763a5a7a8d04d2180462898ed3c8a85c5ccac4cd9b1371874b902ba76534d6d3a9cc95e522e26cc3e8c2dac748b8a7c405b127a336b21da5b3a5ad923e8005397686ee54f4523e88bca3013a1173329285663ec35c23f0cf08c5dc2e9e5cc108c69452bbbfb7fd99737669ba2db490afc98c41a06fd201c4d18a325a5aacb8838a65afb421545acab2b64bbacef15a98a46053272b8c165deb40a6b06ae758fbfcaa2a5f432de5d9fc0d1c35276292ddde650596742fb98f0daa6980e837e37d4518d2ab346e57c6d0e73e33a759f65ca76286e7454971b2c3f09f00322659adcc49ae63054b8f9ef5d105d8a5b0d1b88c5420323d1b7a91b7ee575b2bf531d4465285354dff410ec8aa705e91accdb78b5a15b5152701e587ab947de02f734ad529c7a3d379cf1a3bb03766b5930f34dfd9765571bbda84287ec1a50c66a220d6971189d4bd81899f1545f0f5e8c2a5e6e55818ec6df2cf8ba21c2ba92dfa2aca7e2367ff3999c2265d887825ee9962522c41817e9a80272c6e1d025f6f10080784217d177390a20fc607f5b6ef56035b28d7ade5a60463a7edb2cd634edab764a8e9cd98476edcbcaec732d0bc0b0b5189db74a29489959f3d29e246b1041ab47eaabdbdbb2da97ae3a79312d2ceb26c9bc62b33e8b456d587e77846401252f511830a5f183eccc776c2f7645ed4bb4f8085c7ceeda0c3c7c02d760156fa5f22b01390b87daf72dd5dfe0940d646791cdb25628cf4524185288ecd710ed53066595420da79d013ac28218cbb4dbc620a29bcdeea4fdd408915677c13389c8093efaa854759f869a2d33d2a697ca549b263aef5dfaf5f790690754bc426d2b95961567ffd533b3755c2617e13663e7332f64b7b6647b7de266e379597b46e01469e065fa74596c15874670bf572dea5a2f44677d4f29443ad682c2f713e162096810d49a2ca7714965a1977c348d2a98c768aae849549181c3b75c1984e0283ac5810228ab6e3f6d49eba5b3da094a6a919e9885118936f5bbc18ddaa726cd46dfaa7f859703599f61a0043b58cc84ff94a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b
  | 94 => 0xb635e86d0ca1c0ee8ad45e42b41710cc462c3af1d5102472644b25a9570b565811648622193c7631d1884920cc8df23dc9e72858b402ec8bd1305cd591c563c9483910e323264f40a5a15d32d585fe4b911a093a847b4539119f2e148d83edf93e72bd5d0d2b9d1abdfa3d353bf71bad0c69ac7f8bc60ad2da6715fb329af187230c6786ec42209f5770ee586784182205a2fdd48e764511dfda5032abae1bcc6c5d3b6ac32dd9618aac09d61b0f9cc6eaf4a9e37997ca4619a86bb254b4423c39478ebbcd6440b03195b0aa0d4679cb5a296c0caa10454cb4c8ca04e85046d0f322fd814ce38271b2b1dada9bad41c722bc0f95aa14abe6538db2c51a42ccbbb90b2c7c264b5f30ff9a16cd76a2ebb14e18991ae781eaf8fc608d66482a231a72e7ba09e4a112196d1683a92159d6ec0f71bca90934fe8a6a44f286a280dae9e8c57454fa514da19ec2bf3989a6ead73b5b804bb39b8705d1f23d0d4029b3cbd00e2c3bb76237cbe5f3266297140f072b621e1375fa1b64269409e2347c341bca65e12591527702da38689bce0ef586d265919a69263ed38c9be5f37a3569d6ec9a646281b7fc6e3146afe9a9dd075355b02864f71b58b6f285244455881ba5751b898fad6a281c4727dfd53c1b6405a1b86c6c3265dfbb78a0365c4bfeb41c99a5eb241c894ec2feb216a90d3af3f346b2ddfc2f4d9b72de759dc7bbb2b0bcb776c69bab472767aba602a3af8e2f5eff68a4eb35d1d1c2f53c5855e101e5de96d36e985c380bd74e31a0c1dd26bcb8ebd3a1187386857de610fd19ccf6ad6ed69c30d5ae98a9fb86637bdcaf8e920354375797eae7086460b292ad447821ef7f85dd77373a584ad8fe61a5f24501d184b790268e61b541af57b0f91ec0274f2d164e95b16f8d222a7948ac56e65a6a5cc664176b5e862bb36262561f6367fc761666574746ad5c66516619d253fbd647e86a47763a876f7d4565d648a426af13585fe58bf668d7c5ee725cc1e5e3e8595996745573a3f62e996a5258b1959aaa995ede8833787ff887c0b877448716e8f12f98bbe898f6897d5924d79cf6073109663b3945f28421483ab769030724077f1847b318861d59f6ccab07384ff984ff984ff984ff984ff984ff94a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b
  | 95 => 0x110438851ccae01c689e86703af1e4158096e4f62ae956097a6293231b8cddc793214c79120648c8239ca622b0cb6332a8cbc3474e963a84ff743e91a925e64edcab815f230646620d7e9ce13ea08251121a4724dc2a77d8092b83eef7d845dcdfde2fd852e01dcf06c6edbf08d088bc52b2719fa08a5d9f08a2c35d922a33d70b3071f803bc0eea12b513878e19bcec14cbb12c2864443f7e2b451465abefb74fb13d9f91751f7892b1ecaf10a14fab31be35aebac1d3a52fd020da5d56232a38581a48a784beda1225a178959d43572ea997254bb9f599c37d8162c2d32337ff36a51d4ccb9d6416b22751924aeb7e754d35025f09eb3b45e0439bc9e1a4f6009d3b4f2d5511275eb919e4e4be1ca732fea24445bfa106b2838a0ce44a620e8ef09193e252aaa8a894e459b47d42728c0320b69ab5dada29b18fcae8a5554b664cbd368fa90f60d8ed1d962565f76b508636516e64c4fd277ced6bf5c6db58c7214accd12ac66b5f5bba788875e6946a7fd66de66875c8c568d6d846278faa11567b455be7f6e931b4fe8a57930058d43e54518e2328f45a204224528758a7978a4779f6fb93ab695ae8f9ae18536b982269586f19cb716370de11a6abf165ea638a5b8bf79c94eae42a031acb658321ccf1ce947038dbb8221c3eb3f375a1b81b27116fca8a2c1d99c1927a86b51268e00cf8573a65b4292df93b30b6b96f9e86edb63c00faffb6be7e38101b01367d7cd59865574ac47b00b277e58e20610e57bfb1d73817001ba0f4cbe1bd87be4a335549123978a6fb00f96721d1cbd6ee7f8c4ee415c94db944175b0e7a60d9e91b741886ab9121e61c193edd27e84ef5471eabac441b9978356e3e17bcb548788079332d26c2bd6605966ff04371e9e8cb1cd9820afdf5e3b47c578f5fda15aac666322699db54cab4c7b9706b571b7c65da369a12651f572bb362e0a4897e6ed6b721963a814560dc5722a6b57a6d027680ab5c08d5af2f66ccc7528e636a56662947f396854663daa6a3ec85a9089fc899c0f965cd8eda99d119838167a87e8fa4696c8f5dac77e1f07d9f3620e89d7408907698224918cc82bbc80be5839a68020f7fc067e0c7614236dafaace38aa3a1a9feb84ff984ff984ff94a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b
  | 96 => 0x20b6a0f325fce42911854814630389975892478a3d0a0ed1728bc484a92557aa5b3240cb73324db539d4f6b40f51b8474936a4ce553c57f177e64c1abf3a087c80ff9a1ef463e99893d12a3a5e74c3999c4371d7306f8be7233505d2b8d64be1d2ced6d140d2b2c7edc273cb24b634b61bb7c89a2b9a7490715c4c445a9b9ecdeed196283263cf7a02f4e97a74e63fd69f2a70afd8bf7c3b15d8c30334ba41d6eec02094e374c18244a350b45fbe47b3ccbd7fc71da9b38f81965bc85433772cba55058a55666a9ac66975f6cfdb53f81be719ec6c6433894b1fd1795cc0b756e3a8212205ce82f5d56b607db950bdfb842f3dee1423c3ea866f235af5851672c6851e585465f393b817dca9f0b69b35863694d8c5e66c49931db8e68c1b258803170b997b3b4baa3993a2e935946502d9e71b68895056a7a8dbce0e78f8b67dc3076d52c9b4c2d593f0d7123e59f9eafef24001859ca7965a7b67e4b45e9aafb3677e5a7511c46f199db9779241b5c46f019d9402dbb5f6f38cb05cd8170d75b36d716ce64a4a9cce1f4c8f4b1168d6d7c6d9dd75f51f2d99d3a2b1827765a5b5ca886a98c696c864bbe493364b896240578b47023d71d467b596731498319f8e7b7e1f76981b1a30ad8ca21b2154da216216a2416eb98add96fd2ec8b92e306c7a36ecafb288298e473559fa7de475eb9c68e48ec84cbb17641c8a395ace1bb6f5b3ec3a9ae2c048ae4a34807d3efb851dc4856f7bc9a6d6ecd17b70ae9cfa028a409a795cbea6445ed1eba24757054c3ef18e7c431516c5aedee0207d74114b6a55103d91c64a415e5824c8b0bd9e599400c08477715c31d8889344179d26c68a5da1131885af61497395a59743a62b69035784ec2c44ae22a13b9690467e735003acf1273b52121e0aaa5c77ba5641d2528fc5592f66f84653ec70ca248be2534a97b1ee7188966cbb643825c0d9505a24c2a157c645f63d694a3684b6716db6bf705bff07314661d6367cc5682856ee674b9c1294c971cb15e24f928b6940bf9fa1e9a54881a6894e18892ea85abc0c1196c4e4a5ed19fbac9b313a6fc5914ae8e9e193f297b0f7824e5993ee88d0f5cf95881666beb6855d0914c37bbdd8599a7e7eb778149b76793f3d4412b8368050b9d4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b
  | 97 => 0xe32f6640ebae014088b45302941948b286803a612112a88bc46d28595d4ae25cc16c46061a2c66d1be874d20f883325e499c260ca1e2d3cb933300d8c1b123c64811105721e848249d595752ccc5f74cd39b0639067a4d33e16ace235e9ace12add1be72dd2fbcd1cdcc7cd2db850ce9dd093be00c37cc0d695335c032dd41a772fe7981933f36de43cff8d761dc396a3e29060891a145d9208d91524c26fbb1faf0a4743bdeaaec274318088b108a9a08846a932c273b4a89b2bc3c86e522633d4b26c5d65f592b01166ce98454e84281399a14ebdb5e3baa3749bf08c5453d6379699e6ce5ff6234a90b5cbcaddba5fea3a2719afcc5ec63dbb0379a26ce67f89a8cb34e35bcd2cf99ad4819e57c743a6903650cbd9ee2ece892ff3f58e192f479ca615c729dd81536a18f43ce362d0e76b13aa0dd0ae5be6b1f3eabd955e4662e90b29a6dc509ae7e1d5302acf2dc9d6ba315def9ce455bca3f8f21afa07ed6269f8af8a345d3f9dfa4793c18f51672b190ee6d21d75877a0a60ed17dfc98a836991d7c077aeb1cc21a4fb2600194d7224ea846125e319f3262c42928d676cfa2c2233209278267c3a5a4e4aea644d9bed974ed565055c3d0ba4d67300e919777edcbd16ac1596e17cafdf45e5c4495fdfd11076e81b251d55ebb11b2e450aebae966cb8ae2c6e0aa34ec245a29eef3d4db1caebacbf9434046c3abe882bbfbaeee6f93aea9bfdbb69f1c6ab20871a97b7f7a15e89f78eb59471020c468a0ad137cc377d96e401226bc3ab4d7907ce5405c66f3943877b28f7b31db463bacd6a9bed8e01c2a7c0990909b50fcaddf65c093b70444ca7c997b93d26278294d99461fbec2cce4c17b1d5ce5af149c6975ecb1e84a343a3ff53a193f58f36839ad2468a18bf1ed7df813a7ec757d225c0a56f96275c3e6a0ba6acd875f5e65c6e5feb05b7dc47cd76fb916817c4b26674022784395bd7a5c7466b8c160c7b6316c5187e5e4e363e95714a76efd45ca55536f86acf04da8c5fd2e5710b7e23f9850b936798c7fd92d2160aa6795197a0929722699dee932678b99b952d47ba26713cdaf6009499e83adb792438d93a8365681f91826b45f8a4bfce484ff984ff984ff984ff984ff984ff984ff94a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b
  | 98 => 0x11042a8857723014f8aa86623ea1b58ea892e44f1fc10cc9705dd2e2199cce86971a607a11ea8876236c94e2774a992e2c9a32d04d4b3490ed03c08ff622ac457499f14412bc05a1cbda993237c67684f15214846b4996d68f22c2e484d98ad3b3dfede074e0eed217cd3bd1e2ac99bde3bb9bb7fca7e8a1bda5665e31aa1719e751cc588bac645615ab0cf473af39a21d178fef179e6353c61bb317f4b7acaef8a9179c7794fea533d1bec0efc2b5bbfea4a7a313a5b68f1d903d9c8d6bf5aec2915d6a6df61ff3450d86ca9ee252d82830d75caa5a85c71aa6155a1caa325c56b234590f4fa4c6c97b8444ec3ab0994cf042f1584d6c0975f39b66cd17d2ba0a921d513e671090a25a3ec46d26523d16c281c3bdac672092012892e4b808d824e7bb99494e50e88c94ceab3e7523c619834456ae9ce108ad12518db7bc04bd5ab8f1423e99e45f2a67a755a88ae1b58d15f4ef3a0bb55b498a2571b3bd2ab0a457966a1d738c812d990f57e949fd5b6b97988fe793e9a6115dde98d9451b05a30689ae5f582699d9771e8dd9658ed9054241909531e6255980024e5891dd644e5a245a2ccd8c63e9d37a35924c4550bd9c854418d190d06e7e9aaa2585c1c25f76b69952467a4997146951180b76718582b4bf5fac5d0afeb2c80aac5be7ac1a35cf5991b8922efbfb95d7215fcfce2c3d9ad7fa8065c29b75f6b9e3bea8c0971feaac2a2bfe9efbd87d704fbbadc3279bb77326699922fde55b6ddc0e4f05b60d4052981bb11748a03d643aa3582d8cae91a9913f4176974b007ede4b63a30387139037a623ed3a2715930297fbdb6c0375a079ce900c0a16dab86826ba7ed8eedd7353a13896fb33fe5a5a3f3d10493fc120156268bd77f19b2eb174fa30bdc7216865d2f7b222d874e4a96ed8c5ebe26a601669f86bb825a8426bb936239466c5f684036b46d62efd63f004abe8592fa752f176569619f5673026d9a9478f43bc3b54c904d7216622c6cb2b5bc6f7248b6ec18836e9687bc67ebb7df9d80c1f95fe587a099181291b84618c0588a8993dd93eea83584827ee817d8896aa9308981a3285a4b9c40d8ae6116c5e95ac4a7ce994e8ab12069cf6784ff984ff984ff984ff984ff984ff984ff94a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b
  | 99 => 0x22265ec8e7a4f72be105cb326b635d16a8e648333aa9ea919692a4d0a95d54cb4f2b68cda343cdd83b78fcc3fc10ec488936652595645a298a6696dba239387b38f7d219446e699dd44e29a05cccc58998f376f74bcfbe2725b59ed861d5b9dfe6d2f3cb4dc689bca9c8d9cce7b033ac65a3f7871895fd89cc6c9e40b21e35947051c7f86bf41fea2d9709f97db52af3616f31d326cc939b7e26ace68aa1fae312bb2db532c9d1afa5a18fa75fc2b7acc4923a858c687674dec957c0a830e72b5f17124f2a6303f2ce754a7a97d95df4b62b97cb4b9ad6e71b5845771acd4d70033a89da0c8c64942f389f35933efc927bb6c018da5cc9ec4748b3c89dbcac4de88976c9ec6804adfe174f248bbac76d469d7a19430f61a4b39a1aa24cb099df0526fea334a59965927686b6eadcec1acd0d535e8fcd3ec16a4e75ef198815a07a8b99149dbf5546149ce233f52a7316b3125c04edd7c1e8e378a5be156fbf85e49542b2933c445b6a13ce67f6cd5fee6762a4dab68dddb0d76ea897f926f919d0c56f3f5b21c8e372041586a7e838b7365276c896ef4de8aab67af3c7a77c6ada57d87185039c46e71868876e6a74571d95e575e3dd8ff870705b9607799df686585a981d16c9adfc5692e01b33e429397cf5a28c2b016c63cb1311ad541d7ebc3b0edcfbb44778101a98b28735bd46ed23193a4ad980cf5f6b35ab4c89cbd9f0079eb1bc9b1b878e7cc9b2f61cfaf9dcf9be8c347b69995ac420743def564de662c07d57c4cadc789eb49bed0f6913f1a4ee2be2416e31956ed79e9fc24b5ae893de5188499b0238313873a8c011d78de4407f7c01cdde09a6de405b4702cf0f7be5c8c34612a48b95df715301a5b8baca1d172eab3435d59e993c7158e0971120270b5f6b4d97a1ee7586f95be8b5f0d26836669e49678ac669d8798787061c71ee9624a25eb5a61e027bf78405e32e0dc6a08e7150b74dc851d6e461fa629dd75fdb715817a1966bc726714b6af89581ee54a71383dc62fed5b89d666e4938b7aaf3589f69956bea5c3f9bc7d49564650149ce98736d28bf9e992527cb978a8e4a492691485806106e6389b6f06f16a7d4a67fbbd6eaba707309270698c5d8f81986ac2930914ef62a6ad54c230463265db31844414a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b
  | 100 => 0x1115f686158af91b590205043591d90fd88d44b128d15d4af05d33669d90e8a71b1ec4833241094026c0a682900b502f90cf433e8eae3e6104d4155249263e51bca8f15bb2f3865b8db69c613acc8489160a3fc4d18a749919276bdde4d37bec9ce1fabf4cddd1bc5bc1dac786c263c66cc291bdcbb83bb6fd9dcc372c2b94591e109ba7b853c0c5f952fe0685c846fb609af14459503bf061e3b10951b5fdcc65b55ca6d9a674a78184679a868339845ca1d3c54ec2b5bfec4800a5cf5a9ba8f259382d77d5203a6889a5b28744670f35c697d30ac1f51439f6d96ce0ad4a72cf32240f51cdd3e6a61b544de600537f62d13a5019818bb2d6bb73f401c9c8cfc49e9553359f8baf80b8d1f24cae55350cd29498559865689277c86c24f7de7a8b45a8a735cb3cce8d949d18d3dc8bf6a0b763348cc045f1a7c494c5e9e3a423ea1cd9312ab7b3557b68d473431b059d8b0ee75d67379bdf571bea55530c59ccea3e3edfaf645f744edf9f37e7cdc2ed71ef5ce826d62dd86471b41bb332e6c5ece3739fd9fca3f40e1587a590e1fd597852a0b08e79a4aa7aa9ae7fd8915c5f2417c5424e859bfe66d2894ed9e68b6d7f9dd1c766d9f19858ab1bb6570455613f7bdfd8ce65be6a0ef5611a176774ce44d674a96f697f1aefb3011acdc175939b01be825aad8a30e3ca1cb6a518ad18ec6fbcc8374b4473d62dd01baf1efd06d6c5749db9de72e6dccfa6ee667a0f7ec21a98e62e86a923ee56987a03ed0eede270c5c405f440ea8da6a62c20a872b42f2e018e37339f674ba30c36a6dc2ab3696600cc6c75bd69ba7b271160dc7ce16fb38f287f35edead21b35b244179cdee8745d5c737700aa7e53ea763430408d98b9646f7565b31478c5857f13a142995c50fc9b607574f02bcec2ce3f5f4455b62e5c51f5d32a6b97263d065ec4e5b5af6cd3d6fcc46c61a31ea66d0936db3f6ebdf6a3066391f754e3786b14acc45a9ee582f75a4a95e74a5c8d6581005ed4e68ba264f0f6a18157085674e38988998c807088a524df83e9b8ef718b0688c2f1a28a981c8f86d819565c913c188cbe9c1be8db839b2bc96ebf7b6479015d8633b82bcb73138841d5840397d1b335b0098dafabcc6a914384ff984ff94a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b
  | 101 => 0xb52a87a8c2a671640b2060a34017b8fc05a831b1ea90188c23e42b39560aa450315005fa1ac072a1cd0786206c8c325e098029f8a8c2f74bc63298acf1bdc39e47ec107623b64c3c9d2949a2b8a611ccff1a5a39c67a614071b14d3c2d266e802dda1d189dcbad7abc8b9d7c3cc9fc19ab7a4c29fc5bebb8bb0d767e2316219c7cfadf879fc2909feb919b77dca3b80e0d4100ed8889c379a1e8af4dba7afacbdafaba00198f4ad787fc0931ab19dac39a2089460bd26c6e8b698bc434a4f9dc59739ccb6e608dad4dce64671065ef0ad4b579ecad04663f331e58914b5d77443b5ca19b7cd3bf544b96dc59d8cd5ac698cb291de6a6a1e5667bbafc14ec2db36ba7450aea425ce40a5a624ec9a639f28278ae3c0f660c4b162b8ad1cf57578df2be5aa5d52cda5ca3407f9d0fcbbba3f7132c6a964ca83a29555375ad6ac8b52bccb5e7e77c4bf3068d0341c2b6bd5bf0ecbbefcc7945b57f924b5b2043bb665754aee9f78e173c995c2268df1cca071915c0097385222127911903d969035a2a068f39ad7369dc5d8039648250b6a418676baa846a62568aec9fdada70328c74a24f9a2ae95b069e357b7997b0a605d16a7d74779f9bd6a4bd9c89757d934ee50969d06d67d3125fc7b3062e6272a89bf1cd08a2ebe7ac5029ce7996223635afca2fc8dc0a371fa7a2f8edf43bf0d2c0ddbbed61828a6186d584aef46e7fdb22ca9dfeaae82c525b272b4604d3f171dccb06ea5a90a354ec68d89304f10bdc306c24d181a20f6f4dc4e4c4052854a0d5bb9ced73f5551a00cfb8060a76c6a6c520e4e0e9e25ffbf1898423f00de1b4e23b24058edace71e008034c9278466fddf1ba383a8548ccc71d5321b4346473936dcf013a0f16ca8f9ac6ed3a45247efd0e7ca4acb1d822404442cce5fd2f6fee06df28475d652e5b64cd069894652db6a8a15b3d25458168e0a64258729e4625df4ea3b6314c6994d5d99c62ccf6f388611515c4395aeaa696c17831966f0270af15ca0e56b23632be5aeb07a8508c8e79542d70db2800407e12c8a3a291c108baa3927918c74b93109858f884aff8de5d633e47653494275902c3b5bcd8534284ff984ff984ff984ff984ff984ff984ff984ff984ff984ff984ff94a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b
  | 102 => 0x20b738ea2214a7263962ca324cc3249c90cfa6c83cd1fc929298e4e1a581506aba2f64c3d35d8e753bbd03f44fd21c4c0d3b152f95fb590d7e26551b9739b27ad0ff6a1a049149d994342b685f5ac5618f2b6f175790076708380edac1d03de565d5f2c314d24dce0f9434b94bac67b323afedb1799c3477a0882048620e6b12a9912fc88d842f66207cffa5663c349ea667f07ea83b74c9b694bec4f25b2cbf329af29249bb3ab818a586d618cf20a11185c38df09bea84e1b4ddb3eb597ab2f897a44bac22c812f6f1b374c2362609330adb4dab1bc39a9a6fe5ab8075c3563a3f8cd9ff6cb426949b90f16a04d7027201b7181a4c6d44b5ef636021e748c7137c414a252aa7734ab67683c25d408e694b9e69d852e8941320199bd3da7610897165bed94874666d35855cd1dca5b5a03b66c47975e33a2b8f54722754f454da1da56cf4a0efbd66290292522b40fcf002321d52a9af76512bac4c97109ad6a44bb6559b6dc37d04d693268799bf5066e99a2e5765dd71a855a3dfbca7e7f1bd8a6dc85ee7d78401ad109018637fd9882e7d5296ca63fdd901fe104698d9633cb85ffe371d98a7e7b20a391a8b7c6bcbe024488f690902506f47cf262195fa297e29da6826876190c95da69d2a472cb21203c18ff368ccf89ac0448d00c423cc2b6ba0c2ba222766199f36ea93cfab2c60eb4563d078d1316d108c3a9e9db8730ae65547e04af7ecc507740e0d1c42ea79b6952c014bc79f190e5ba665dbf23ffc4606a5f21301eaa4d323c1327131b0a015c2a0a3e8c7aee4f1711f26ec42b48331ef12819c50ae1bda1ad90d15e0cc4c63885e5c2a2559f8d5ab19d782def97de72ccbfd8840cd30b57a629b3b0c686ceb3b44eb797562cf7d104bbcc63376d90b6a50bd233527401510446648a5e7c159a6a5bcb557e4c77c6b5f06c52e0f714016acac43e10779c1649d154d206219e67f015d6d86565e65fb05456566b9a71b6566e9d6cea95a22a495025a65c816a55c39d5a7106012d7585da8f8e9081073b097f9c69df9099e2f46fd36aa9c7a2fe8b4de8f49dad4e0a6e78844f53b6c96354cb602c8d7bf7b3dd79eea7865280efe8b53b76f4b7fb0995459980aa9b685938837e3d188fbda1fa4600184a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b
  | 103 => 0xfa360749022c00b08a646022a31c70dbc65636d1ba0e8080846f26c147ca7a54a11b064819e86991e707db1fcc8e424b4999278cab12b40be73324d401bf23b447c88ff825583c8c98694c92cae5f58c551aa53994799927f1a81e31cd40ddb5de3d3d5cad02dd01edd1dd0b0c56ad219d13bc892b7a0ac74afb261ea31309abc108838ed7414eddfdb04a07d7bbb80df853045e89b241df9b38b076db57bb706a9e8b9dccbb9a994927da8b19875acfba8e2ba5c935f7458a5e387f756d92aa1d3ed8b386639daeecd7872a1c26e7036af9656cab966fa029714eb2e76bb6aa8321456938d8bb73653139986bac34f62d6b185991bad10c79813916209a6e3ce51222789e4f95055687f9c3dae53e1420d84a54f2de32f93b7d9e414457e088b196f975a57ebe9bed3c3c84dcc3e32b105337ea1b04dcaa30b130b4987f54172c40133fb6e5b552b6c9bb708ea07342b02d66d710cbacc59621fbdb1702b299e16a6111cdb4086dc9cca762a89924868b55e55c7604dae1c66e85f3e776c85f7b7778c192003e939a4dd8ea92862e9608e700e8f7318f769c4d68037861be91f092a5a592087fe64094a6a769de87332dd0ef6cc65c4195cf899cc679c191d6a5e9a17b007442db07936981a06564d5d8999ac09258beba8f6f6e6d3bab2afaac1f2d142b1ace812fac382e9cab829337fee2e23069fcb6d315d495c4e987fc41e9f2c795c2e748bb92fac8fdc8c1b4eaaaa771648cc045f302d7931ee6e95db4fb3d5d837db01196145bb9d01700bef4fe56e9a3b36d841def162df5e2bc9c37b328edc45ee6d3c0b8490cab290a0f1e40ed883da4ec4e9d188378f4910caf4e4d5dc3320a56b1df3280e42a7c994d9a9e1065d60f9cbdfff80435310da64ab4d58f9c8053d57284464d6a0677a76bcd065bb85b611556bc595d56527d6ea876e4836ea075ed875d4dd64bfa7485b4379a557b073c696643b65f1857c025f648676726c042670f569a4965f8e3fdd23ad21762e55ceff5b8765a7e387494965c69116f829408971a91c418104baab009433c78997748b78ccc2829f694ba1ac8578944584ff984ff984ff984ff984ff984ff984ff984ff984ff984ff984ff984ff984ff984ff984ff984ff94a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b
  | 104 => 0x9f2f25f52daa815405bc4da2ba18a0e7c7443e22078fcc80048e1e0921c94452e18545f9181869a1cd47ad1ee881224f89b827bca4e2b80bae3074d121af438a47ac1063216c491c9b394352cac6028c701b0d389c780120a9d1fe659de60e74fe349d9a2da7cda8cd818d251c7fbc3bcc290bc24bf11c0cabc2e64d3217c54cbf0a8283b845a82046505c37daf40b09d46f030b803fc371216e1103ab8e5ae05a40cc1ecc7b68898ab72ce79b4f9882cb0ce506b93aab330bec5b32e5c76290fd531683e14c7eaebad79b6d1386ecb3349950a8ada8650ca75c1278eaee46b5aa0ba55a6ab4e269aabd4a1a786be736dda2e04d30d4c5275c01b63f9f34ef6e29a80cc056499509be81d2c71fdfa7915088227484322d9d3f93b337c9505f2ecf94f493ad956ee470f1f094ecd551e6aaf58d2b480c93022b87350a90864bf4ea57f2242b1cb3e30e541f6f4ab33d64582e3e54cdf7eb1bb6ea81c353589bfb67d66de0d36717f3d5799a6d769d9ac647597d75725c9b9e0750d62132834d57b8344cb9f14b6fe3d9b009c9fa71899e2ce22189a59e7d8577e123c29a1f5dbd4a7d972308c8d7c64be39d52649777c171cc3e72169dee6772ed379057e81a80e5f4a97949671a99bc4709357a57652f1d624ce256f2feb92eaa428a428e77e09b12a95c0d80ab3e68ac206fe6ed1f3265e78e12aea63aca827708a711add7ecabbf07c9b606a8a32ce112dd9dba35b0554a68f31babb422dd53d749aad91b9da8eb83936d8dd2689e02ef38d47750f6cde59f5554209383a8ee786db9313585a5795ed27f5c1003db1478c20d944de534bef19770faf9a9d81f2b3c8d93f0ed700a5b184c7138e2588760ab67d4c8ef8d2fb16a6e4f0bcd0218e11325dd2904b4f04992c72e95996ebb47da8603a5630bd6e2a26c386650a95ded05e9006ae2a61b0260bf5655b66af005c9436d71c6dbec4dbeb63ec57618060fb760913663d36d1944bd1253ec85f4455f33d548c4674d353d0248e166d4c55c35483d4895a1e9029f81b66888fa98f5e90fbb8b2f0915d78c8e895b6f83c9c622b481c5ac42808ffb384ff984ff984ff984ff984ff984ff984ff984ff984ff984ff984ff984ff984ff984ff984ff984ff94a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b4a83b
  | _ => 0
end SignedReflection.Reciprocal.Micro.Joint.Fold
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Multi.Third
structure Plan extends Book where
  label : ℕ → ℕ
structure Receipt (a : Plan) (w : ℕ) : Prop extends Sound a.toBook where
  cap : ∀ t : Fin 105, vec 1 (atN R (a.label t.val)) a.width < Cmp.guard
  paid : ∀ u : Fin 16, ∀ t : Fin 105,
    Cmp.below a.width (a.label t.val) (refund17 a.toBook w t.val u.val) = true
def take (a : Plan) (t : ℕ) := if t<105 then a.label t else 0
def adjusted (a : Plan) (w t : ℕ) := diff a.width (main a.toBook w t) (take a t)
def planned (a : Plan) (w t : ℕ) := Cmp.trim a.width (Cmp.peak a.width (adjusted a w t) 6)
variable {a : Plan} {u i k t w : ℕ} (h : Receipt a w)
include h
lemma small_take (t : ℕ) : Cmp.Small a.width (take a t) := by
  by_cases ht : t < 105
  · rw [take,ite_eq_left ht]
    exact fun i hi => (sum_cap (atN R (a.label t)) hi).trans_lt (h.cap ⟨t,ht⟩)
  simp [take,ht,Cmp.Small,Cmp.lane,Cmp.guard]
variable (hz : lane32 w 0 = 0)
include hz
lemma paid_le (hu : u < 16) (hi : i < a.width) (t : ℕ) :
    Cmp.lane (take a t) i ≤ Cmp.lane (refund17 a.toBook w t u) i := by
  by_cases ht : t < 105
  · have hs := small_take h t
    rw [take,ite_eq_left ht] at hs ⊢
    have hr : Cmp.Limited a.width limit (refund17 a.toBook w t u) := by
      intro j hj
      rw [refund_eq h.toSound hz t hu hj]
      exact (Nat.sub_le _ _).trans ((raw_am h.toSound hz t 0 hu).lim j hj)
    exact Cmp.below_spec hs (hr.small (by decide)) (h.paid ⟨u,hu⟩ ⟨t,ht⟩) hi
  simp [take,ht,Cmp.lane]
lemma adjusted_eq (t : ℕ) (hi : i < a.width) :
    Cmp.lane (adjusted a w t) i = Cmp.lane (main a.toBook w t) i - Cmp.lane (take a t) i :=
  diff_eq ((raw_main h.toSound hz t).lim.small (by decide)) (small_take h t) hi
lemma raw_adjusted (t : ℕ) : Raw a.toBook (adjusted a w t) := by
  constructor
  · intro j hj
    rw [adjusted_eq h hz t hj]
    exact (Nat.sub_le _ _).trans ((raw_main h.toSound hz t).lim j hj)
  rw [adjusted_eq h hz t h.base.base.width.1,(raw_main h.toSound hz t).zero,Nat.zero_sub]
theorem planned_limit (t : ℕ) :
    Cmp.Limited a.width small (planned a w t) :=
  Cmp.trim_le (Cmp.peak_bound (raw_adjusted h hz t).lim (by decide) 6) (by decide)
theorem planned_zero (t : ℕ) :
    Cmp.lane (planned a w t) 0 = 0 := by
  have hu := raw_adjusted h hz t
  have hs := (Cmp.peak_bound hu.lim (by decide) 6).small (by decide)
  rw [planned,Cmp.trim_eq hs h.base.base.width.1,
    Cmp.peak_zero hu.lim (by decide) h.base.base.width.1 hu.zero]
  decide
theorem planned_spec (t : ℕ) (hu : u < 16) (hk : k < a.width) (hj : i ≤ 6) :
    Cmp.lane (reduced a.toBook w t u) (k-i) ≤ Cmp.lane (planned a w t) k * Cmp.unit := by
  have hi : k-i < a.width := by omega
  have hd : Cmp.lane (reduced a.toBook w t u) (k-i) ≤ Cmp.lane (adjusted a w t) (k-i) := by
    rw [reduced_eq h.toSound hz t hu hi,adjusted_eq h hz t hi]
    exact Nat.sub_le_sub_left (paid_le h hz hu hi t) _
  refine hd.trans ?_
  by_cases hj' : i ≤ k
  · have hw := raw_adjusted h hz t
    have hs := (Cmp.peak_bound hw.lim (by decide) 6).small (by decide)
    exact (Cmp.peak_lower hw.lim (by decide) hk hj hj').trans (Cmp.trim_lo hs hk)
  rw [Nat.sub_eq_zero_of_le (by omega : k ≤ i),(raw_adjusted h hz t).zero]
  exact Nat.zero_le _
end SignedReflection.Reciprocal.Micro.Joint.Multi.Third
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Ext
def boxes28 : ℕ → ℕ
  | 978 => row978
  | 979 => row979
  | 980 => row980
  | 981 => row981
  | 982 => row982
  | 983 => row983
  | 984 => row984
  | 985 => row985
  | 986 => row986
  | 987 => row987
  | 988 => row988
  | 989 => row989
  | 990 => row990
  | 991 => row991
  | 992 => row992
  | 993 => row993
  | 994 => row994
  | 995 => row995
  | 996 => row996
  | 997 => row997
  | 998 => row998
  | 999 => row999
  | 1000 => row1000
  | 1001 => row1001
  | 1002 => row1002
  | 1003 => row1003
  | 1004 => row1004
  | 1005 => row1005
  | 1006 => row1006
  | 1007 => row1007
  | 1008 => row1008
  | 1009 => row1009
  | 1010 => row1010
  | 1011 => row1011
  | 1012 => row1012
  | 1013 => row1013
  | i => boxes27 i
set_option maxHeartbeats 26000000 in
theorem boxes28_band {i : ℕ} (hi : 96 ≤ i) (ht : i < 1014) : Band i (boxes28 i) := by
  by_cases hz : i < 978
  · have hb : boxes28 i = boxes27 i := by
      unfold boxes28
      split <;> omega
    rw [hb]
    exact boxes27_band hi hz
  have hl : 978 ≤ i := le_of_not_gt hz
  interval_cases i
  · exact band978
  · exact band979
  · exact band980
  · exact band981
  · exact band982
  · exact band983
  · exact band984
  · exact band985
  · exact band986
  · exact band987
  · exact band988
  · exact band989
  · exact band990
  · exact band991
  · exact band992
  · exact band993
  · exact band994
  · exact band995
  · exact band996
  · exact band997
  · exact band998
  · exact band999
  · exact band1000
  · exact band1001
  · exact band1002
  · exact band1003
  · exact band1004
  · exact band1005
  · exact band1006
  · exact band1007
  · exact band1008
  · exact band1009
  · exact band1010
  · exact band1011
  · exact band1012
  · exact band1013
end SignedReflection.Reciprocal.Micro.Joint.Ext
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Fold
theorem split4 (n : ℕ) (p : ℕ → ℕ → Bool)
    (a : ∀ i : Fin n, ∀ j : Fin 105, p i.val j.val = true)
    (b : ∀ i : Fin n, ∀ j : Fin 105, p (i.val+n) j.val = true)
    (c : ∀ i : Fin n, ∀ j : Fin 105, p (i.val+2*n) j.val = true)
    (d : ∀ i : Fin n, ∀ j : Fin 105, p (i.val+3*n) j.val = true)
    (i : Fin (4*n)) (j : Fin 105) : p i.val j.val = true := by
  by_cases h : i.val < n
  · exact a ⟨i.val,h⟩ j
  by_cases h' : i.val < 2*n
  · have hb := b ⟨i.val-n,by omega⟩ j
    change p (i.val-n+n) j.val = true at hb
    rwa [Nat.sub_add_cancel (by omega : n ≤ i.val)] at hb
  by_cases h'' : i.val < 3*n
  · have hc := c ⟨i.val-2*n,by omega⟩ j
    change p (i.val-2*n+2*n) j.val = true at hc
    rwa [Nat.sub_add_cancel (by omega : 2*n ≤ i.val)] at hc
  have hd := d ⟨i.val-3*n,by omega⟩ j
  change p (i.val-3*n+3*n) j.val = true at hd
  rwa [Nat.sub_add_cancel (by omega : 3*n ≤ i.val)] at hd
end SignedReflection.Reciprocal.Micro.Joint.Fold
namespace SignedReflection.Reciprocal.Micro.Joint.Multi
def d28 : Grid := ⟨⟨572,1014,512,Ext.boxes28,fun _ _ => []⟩,Fold.old 572 886 143⟩
set_option maxHeartbeats 650000000 in
set_option maxRecDepth 65536 in
def smallG28 (i j : ℕ) : Bool := (Ext.check d28 (i  %  10) j 0 (d28.cards i j) &&
    (d28.cards i j).all (fun x => decide (Ext.primeOf x  %  13 = i/10+1)))
set_option maxHeartbeats 650000000 in
set_option maxRecDepth 65536 in
theorem smallG28_0 : ∀ i : Fin 30, ∀ j : Fin 105, smallG28 (i.val) j.val = true := by decide +kernel
set_option maxHeartbeats 650000000 in
set_option maxRecDepth 65536 in
theorem smallG28_1 : ∀ i : Fin 30, ∀ j : Fin 105, smallG28 (i.val+30) j.val = true := by decide +kernel
set_option maxHeartbeats 650000000 in
set_option maxRecDepth 65536 in
theorem smallG28_2 : ∀ i : Fin 30, ∀ j : Fin 105, smallG28 (i.val+60) j.val = true := by decide +kernel
set_option maxHeartbeats 650000000 in
set_option maxRecDepth 65536 in
theorem smallG28_3 : ∀ i : Fin 30, ∀ j : Fin 105, smallG28 (i.val+90) j.val = true := by decide +kernel
set_option maxHeartbeats 650000000 in
set_option maxRecDepth 65536 in
theorem ok28 : Sound d28 := by
  refine ⟨⟨by decide,by decide,by decide,?_,?_,?_⟩,?_⟩
  · intro i hi
    change i < 1014-572 at hi
    change Band (572+i) (Ext.boxes28 (572+i))
    exact Ext.boxes28_band (by omega) (by omega)
  · decide +kernel
  · unfold Ext.Checked
    decide +kernel
  · exact Fold.split4 30 smallG28 smallG28_0 smallG28_1 smallG28_2 smallG28_3
end SignedReflection.Reciprocal.Micro.Joint.Multi
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Multi.Third
def tickets28 := Fold.old 572 886 17
def data28 : Book := ⟨d28,tickets28⟩
set_option maxHeartbeats 650000000 in
set_option maxRecDepth 65536 in
def smallE28 (i j : ℕ) : Bool := check data28 i j 0 (data28.extra i j)
set_option maxHeartbeats 650000000 in
set_option maxRecDepth 65536 in
theorem smallE28_0 : ∀ i : Fin 4, ∀ j : Fin 105, smallE28 (i.val) j.val = true := by decide +kernel
set_option maxHeartbeats 650000000 in
set_option maxRecDepth 65536 in
theorem smallE28_1 : ∀ i : Fin 4, ∀ j : Fin 105, smallE28 (i.val+4) j.val = true := by decide +kernel
set_option maxHeartbeats 650000000 in
set_option maxRecDepth 65536 in
theorem smallE28_2 : ∀ i : Fin 4, ∀ j : Fin 105, smallE28 (i.val+8) j.val = true := by decide +kernel
set_option maxHeartbeats 650000000 in
set_option maxRecDepth 65536 in
theorem smallE28_3 : ∀ i : Fin 4, ∀ j : Fin 105, smallE28 (i.val+12) j.val = true := by decide +kernel
set_option maxHeartbeats 650000000 in
set_option maxRecDepth 65536 in
theorem verified28 : Sound data28 := by
  refine ⟨ok28,?_⟩
  exact Fold.split4 4 smallE28 smallE28_0 smallE28_1 smallE28_2 smallE28_3
end SignedReflection.Reciprocal.Micro.Joint.Multi.Third
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Multi.Third
def fee28 : ℕ := 0x98290f0163f29d023b83a0031f750904106807050f069d061c041107381d9c08641af509a0cf110aef18da0c4fe3e00dc429550f4cf0e810eb51ac12a07343146d8ef81653f0f61854f9c61a721f811cacef9a1f071095218243c02420677a26e3792229cd97d32ce106e1302030c5338daa58372c36583afec9543f088dcc434ce8df47cf7fd04c943d4f519f583d56f55a8d5c9b292562960cdc68ebbc4c6fa2668376c0bfe77e4e0fde8652409b8ed5f0d797e28856a1824e69abc0848ab6a98410c24ae0dfceb39113de869c8de82702d2e47ded82e0a6fd4ddcea4d2fd889096cd370f8b4cd8d966dc6c79f47bf049b2ab6264e66ac0a0cb3a087e52093719c77849169a873a85f69606c6bb04a85ca67318bbac0150035ba00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def values28_17 (t : ℕ) := Fold.recover 26 2 0x16d73e11846318c65294a539ce94a5280 0xe4fa0001031f0000a6980000b0cf0000c93300011a26000134b4000148310001bb9000024b0800019c680002ce520002c9d60003b2ac0003a42e0004796c0006429700062a1c0008944500084ff90004a83b00000000 (if t<70 then Fold.c28_17p0 t else Fold.c28_17p1 t)
def label28 (t : ℕ) := values28_17 t * Cmp.unit
def plan28 : Plan := ⟨data28,label28⟩
def pays (v t : ℕ) := Cmp.below 512 (label28 t) (refund17 data28 fee28 t v)
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 65536 in
theorem cap28 : ∀ t : Fin 105, vec 1 (atN R (label28 t.val)) 512 < Cmp.guard := by decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Multi.Third
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Multi.Third
open Finset
variable {a : Book} {t u v i k w : ℕ}
def pay (a : Book) (w k p : ℕ) : ℝ := 1/(p:ℝ) * W w (k-(bin p-a.y))
def claim (a : Book) (w k p : ℕ) : ℕ := E / p * W w (k-(bin p-a.y))
def fresh (a : Book) (t u v : ℕ) := (atom a t v 0).filter (fun p => ¬banned u p)
variable (h : Sound a) (hz : lane32 w 0 = 0)
include h hz
set_option maxHeartbeats 2100000 in
theorem raw_payment (hu : u < 120) (hk : k < a.width) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ a.y ≤ bin p ∧ bin p < a.top ∧ pass t (cls p) ∧ ¬banned u p) :
    (∑ p ∈ s, pay a w k p) * (E:ℝ) ≤ Cmp.lane (main a w t) k := by
  refine le_trans ?_ (Nat.cast_le.mpr (Multi.pool_le h.base t (le_refl 120) hu hk w))
  rw [Multi.packet_eq h.base hu t hz,Nat.cast_sum,←sum_fiberwise_of_maps_to
    (t:=range a.len) (g:=fun p => bin p-a.y)
    (fun p h => mem_range.mpr (by have := hs p h; unfold Ext.Data.len; omega)),sum_mul]
  refine sum_le_sum fun i hi => ?_
  let U := group s a.y i
  have hu' (p : ℕ) (hp : p ∈ U) : p.Prime ∧ bin p = a.y+i ∧ pass t (cls p) ∧ ¬banned u p := by
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨hp,hy,-,hp'⟩ := hs p hp
    exact ⟨hp,by omega,hp'⟩
  have hb : (∑ p ∈ U, 1/(p:ℝ)) * E ≤ (Multi.net a.toGrid t u i:ℝ) := by
    have he := Multi.paid_less h.base hu (mem_range.mp hi) U hu'
    rw [Multi.net,Nat.cast_sub (Multi.debit_le h.base hu (mem_range.mp hi))]
    linarith only [he]
  rw [Nat.cast_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _))
  rw [mul_right_comm (∑ p ∈ U, 1/(p:ℝ))]
  simp only [sum_mul]
  exact sum_le_sum fun p hp => by rw [pay,(mem_filter.mp hp).2]
set_option maxHeartbeats 2200000 in
theorem fresh_bound (hu : u < 120) (hv : v < 16) (t : ℕ) (hk : k < a.width) :
    Cmp.lane (refund17 a w t v) k ≤ ∑ p ∈ fresh a t u v, claim a w k p := by
  rw [refund_eq h hz t hv hk,Nat.sub_le_iff_le_add]
  have h₁ := (raw11 h hz t hv).2 (u % 10) (by omega) k hk
  have h₂ := (raw13 h hz t hv).2 (u/10) (by omega) k hk
  refine le_trans ?_ (Nat.add_le_add_left (Nat.add_le_add h₁ h₂) _)
  rw [amount_eq h hv t 0 hz,amount_eq h hv t (u % 10+1) hz,amount_eq h hv t (u/10+11) hz]
  have he (g : ℕ) : atom a t v g = (atom a t v 0).filter (select g) := by
    ext p
    rw [atom_iff,mem_filter]
  rw [he (u % 10+1),he (u/10+11),fresh]
  simp only [sum_filter,←sum_add_distrib]
  apply sum_le_sum
  intro p _
  unfold claim
  by_cases hp : p % 11=u % 10+1
  · have hs : select (u % 10+1) p := Or.inr (Or.inl ⟨by omega,hp⟩)
    rw [ite_eq_left hs]
    omega
  by_cases hp' : p % 13=u/10+1
  · have hs : select (u/10+11) p := Or.inr (Or.inr ⟨by omega,by omega⟩)
    rw [ite_eq_left hs]
    omega
  have hh : ¬banned u p := not_or.mpr ⟨hp,hp'⟩
  rw [ite_eq_left hh]
  omega
set_option maxHeartbeats 2400000 in
theorem reduced_pay (hu : u < 120) (hv : v < 16) (hk : k < a.width) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ a.y ≤ bin p ∧ bin p < a.top ∧ pass t (cls p) ∧
      ¬banned u p ∧ p % 17 ≠ v+1) :
    (∑ p ∈ s, pay a w k p) * (E:ℝ) ≤ Cmp.lane (reduced a w t v) k := by
  let A := fresh a t u v
  have ha (p : ℕ) (hp : p ∈ A) := atom_spec h hv (mem_filter.mp hp).1
  have hd : Disjoint s A := disjoint_left.mpr (fun p hp hq =>
    (hs p hp).2.2.2.2.2 (ha p hq).2.2.1)
  have hm : (∑ p ∈ s ∪ A, pay a w k p) * E ≤ (Cmp.lane (main a w t) k:ℝ) := by
    refine raw_payment h hz hu hk _ ?_
    intro p hp
    rcases mem_union.mp hp with hp|hp
    · obtain ⟨hp,hl,hh,hy,hb,_⟩ := hs p hp
      exact ⟨hp,hl,hh,hy,hb⟩
    obtain ⟨hp',ht,_,hl,hh⟩ := ha p hp
    exact ⟨hp',hl,hh,ht,(mem_filter.mp hp).2⟩
  rw [sum_union hd,add_mul] at hm
  have hc : (Cmp.lane (refund17 a w t v) k:ℝ) ≤ (∑ p ∈ A, pay a w k p) * E := by
    refine le_trans (Nat.cast_le.mpr (fresh_bound h hz hu hv t hk)) ?_
    rw [Nat.cast_sum,sum_mul]
    refine sum_le_sum fun p hp => ?_
    have hp' := (ha p hp).1.pos
    rw [claim,pay,Nat.cast_mul,mul_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self E p
  have hp : 0 ≤ (∑ p ∈ s, pay a w k p) * (E:ℝ) :=
    mul_nonneg (sum_nonneg fun _ _ => by unfold pay; positivity) (Nat.cast_nonneg _)
  have h₀ : Cmp.lane (refund17 a w t v) k ≤ Cmp.lane (main a w t) k :=
    (Nat.cast_le (α:=ℝ)).mp (by linarith only [hm,hc,hp])
  rw [reduced_eq h hz t hv hk,Nat.cast_sub h₀]
  linarith only [hm,hc]
end SignedReflection.Reciprocal.Micro.Joint.Multi.Third
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Multi.Third
open Finset
variable {a : Plan} {w n H N q r i j k t u : ℕ}
def jointAtom (a : Plan) (w t j : ℕ) := Ext.stripAt a.toData j * Cmp.clip a.width (planned a w (turn t j))
theorem term_eq (hv : Receipt a w)  (hj : j < 105)
    (hz : lane32 w 0 = 0) (hk : k < a.width) (t : ℕ) :
    Cmp.lane (jointAtom a w t j) k =
      ∑ i ∈ range a.len, Ext.prices a.toData j i * Cmp.lane (planned a w (turn t j)) (k-i) := by
  let x := planned a w (turn t j)
  have hx : Cmp.Limited a.width small x := planned_limit hv hz (turn t j)
  have ha : vec 1 (Cmp.lane x) a.width ≤ a.width * small := by
    rw [vec_one]
    exact (sum_le_sum (s:=range a.width) (fun i hi => hx i (mem_range.mp hi))).trans
      (by simp)
  have hb := Nat.mul_le_mul (Ext.funds hv.base.base hj) ha
  rw [jointAtom,Ext.stripAt,Ext.clipped,conv_lane _ _ _ _ _ (planned_zero hv hz (turn t j))
    (hb.trans_lt ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_right small hv.base.base.width.2)).trans_lt
      (by decide : 20000000000 * (1024 * small) < R)))]
  exact sum_congr rfl fun i _ => by rw [cutoff,ite_eq_left (by omega)]
theorem atom_bound (hv : Receipt a w)  (hj : j < 105)
    (hz : lane32 w 0 = 0) (hk : k < a.width) (t : ℕ) :
    Cmp.lane (jointAtom a w t j) k ≤ singleCap := by
  rw [term_eq hv hj hz hk]
  refine le_trans ?_ (Nat.mul_le_mul_right small (Ext.funds hv.base.base hj))
  rw [vec_one,sum_mul]
  exact sum_le_sum fun i _ => Nat.mul_le_mul_left _
    (planned_limit hv hz (turn t j) _ (by omega))
def joint (a : Plan) (w t : ℕ) := vec 1 (jointAtom a w t) 105
theorem joint_eq (hv : Receipt a w)
    (hz : lane32 w 0 = 0) (hk : k < a.width) (t : ℕ) :
    Cmp.lane (joint a w t) k =
      ∑ j ∈ range 105, ∑ i ∈ range a.len,
        Ext.prices a.toData j i * Cmp.lane (planned a w (turn t j)) (k-i) := by
  rw [joint,(Ext.lane_sum (fun _ hj _ hi => atom_bound hv hj hz hi t) le_rfl hk).1]
  exact sum_congr rfl fun _ hj => term_eq hv (mem_range.mp hj) hz hk t
theorem joint_cap (hv : Receipt a w)
    (hz : lane32 w 0 = 0) (hk : k < a.width) (t : ℕ) :
    Cmp.lane (joint a w t) k * 15 < Cmp.guard :=
  (Nat.mul_le_mul_right 15 (Ext.lane_sum
    (f:=jointAtom a w t) (fun _ hj _ hi => atom_bound hv hj hz hi t) le_rfl hk).2).trans_lt
    (by decide)
structure Sieve (a : Plan) (w n H : ℕ) : Prop where
  sound : Receipt a w
  len : n ≤ a.width
  zero : lane32 w 0 = 0
  cap : vec 1 (atN R H) n * 48 < Cmp.guard
  bound : ∀ t : Fin 105, Cmp.below n (joint a w t.val * 15) (H * score t.val) = true
theorem Sieve.spec (h : Sieve a w n H) (ht : t < 105) (hk : k < n) :
    Cmp.lane (joint a w t) k * 15 ≤ atN R H k * score t := by
  have hp : ∀ i < n, Cmp.lane (joint a w t) i * 15 < Cmp.guard :=
    fun _ hi => joint_cap h.sound h.zero (hi.trans_le h.len) t
  have hs : ∀ i < n, Cmp.lane H i * score t < Cmp.guard := fun _ hi =>
    (Nat.mul_le_mul (sum_cap (atN R H) hi) (score_range t).2).trans_lt h.cap
  have hx : Cmp.Small n (joint a w t * 15) := by
    intro u hu
    rw [Cmp.lane_mul hu (fun i hi => (hp i hi).trans Cmp.guard_lt)]
    exact hp _ hu
  have hy : Cmp.Small n (H * score t) := by
    intro u hu
    rw [Cmp.lane_mul hu (fun i hi => (hs i hi).trans Cmp.guard_lt)]
    exact hs _ hu
  have he := Cmp.below_spec hx hy (h.bound ⟨t,ht⟩) hk
  rw [Cmp.lane_mul hk (fun i hi => (hp i hi).trans Cmp.guard_lt),
    Cmp.lane_mul hk (fun i hi => (hs i hi).trans Cmp.guard_lt)] at he
  exact he
theorem Sieve.outer (h : Sieve a w n H) (ht : t < 105) (hk : k < n) (s : Finset ℕ)
    (hs : ∀ r ∈ s, r.Prime ∧ a.y ≤ bin r ∧ bin r < a.top) :
    (∑ r ∈ s, 1/(r:ℝ) * (Cmp.lane (planned a w (turn t (cls r))) (k-(bin r-a.y)):ℝ)) ≤
      1/(E:ℝ) * ((score t:ℝ)/15 * atN R H k) := by
  have he := h.spec ht hk
  have hc : (Cmp.lane (joint a w t) k:ℝ) * 15 ≤ (atN R H k:ℝ) * score t := by
    exact_mod_cast he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (show (Cmp.lane (joint a w t) k:ℝ) ≤ (score t:ℝ)/15 * atN R H k by linarith only [hc])
    (by positivity : (0:ℝ) ≤ 1/(E:ℝ)))
  rw [joint_eq h.sound h.zero (hk.trans_le h.len),Nat.cast_sum,mul_sum,
    ←sum_fiberwise_of_maps_to (t:=range 105) (g:=cls)
      (fun r _ => mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 105)))]
  refine sum_le_sum fun j hj => ?_
  let A := s.filter fun r => cls r = j
  have hA (r : ℕ) (hr : r ∈ A) := hs r (mem_filter.mp hr).1
  have hm : ∀ r ∈ A, bin r-a.y ∈ range a.len :=
    fun r hr => mem_range.mpr (by have := hA r hr; unfold Ext.Data.len; omega)
  rw [Nat.cast_sum,mul_sum,
    ←sum_fiberwise_of_maps_to (t:=range a.len) (g:=fun r => bin r-a.y) hm]
  refine sum_le_sum fun i hi => ?_
  let U := A.filter fun r => bin r-a.y=i
  have hu (r : ℕ) (hr : r ∈ U) : r.Prime ∧ cls r = j ∧ bin r=a.y+i := by
    obtain ⟨hr,he⟩ := mem_filter.mp hr
    exact ⟨(hA r hr).1,(mem_filter.mp hr).2,by have := hA r hr; omega⟩
  have hb : ∑ r ∈ U, 1/(r:ℝ) ≤ (Ext.prices a.toData j i:ℝ)/E := by
    apply h.sound.base.base.band i (mem_range.mp hi) j
    intro r hr
    obtain ⟨hp,he,hb⟩ := hu r hr
    rw [←hb]
    exact ⟨hp,he,bin_exp hp⟩
  rw [Nat.cast_mul,←mul_assoc,one_div,inv_mul_eq_div]
  apply le_trans _ (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _))
  rw [sum_mul]
  refine sum_le_sum fun r hr => ?_
  rw [(hu r hr).2.1,(mem_filter.mp hr).2]
theorem Sieve.inner {v : ℕ} (hu : u < 120) (hv : v < 16)
    (h : Sieve a w n H) (hk : k < a.width) (hj : j ≤ 6) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ a.y ≤ bin p ∧ bin p < a.top ∧ pass t (cls p) ∧
      ¬banned u p ∧ p % 17 ≠ v+1) :
    (∑ p ∈ s, 1/(p:ℝ) * (W w (k-j-(bin p-a.y)):ℝ)) ≤
      (Cmp.unit:ℝ) / E * Cmp.lane (planned a w t) k := by
  have he := planned_spec h.sound h.zero t hv hk hj
  have hc := reduced_pay h.sound.toSound h.zero hu hv (by omega : k-j<a.width) s hs
  have hm := hc.trans (Nat.cast_le.mpr he)
  rw [Nat.cast_mul,mul_comm _ (Cmp.unit:ℝ)] at hm
  rw [div_mul_eq_mul_div,le_div_iff₀ E_pos]
  exact hm
end SignedReflection.Reciprocal.Micro.Joint.Multi.Third
end
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq
def middle : ℕ → ℕ
  | 887 => row887
  | 888 => row888
  | 889 => row889
  | 890 => row890
  | 891 => row891
  | 892 => row892
  | 893 => row893
  | 894 => row894
  | 895 => row895
  | 896 => row896
  | 897 => row897
  | 898 => row898
  | 899 => row899
  | 900 => row900
  | 901 => row901
  | 902 => row902
  | 903 => row903
  | 904 => row904
  | 905 => row905
  | 906 => row906
  | 907 => row907
  | 908 => row908
  | 909 => row909
  | 910 => row910
  | 911 => row911
  | 912 => row912
  | 913 => row913
  | 914 => row914
  | 915 => row915
  | 916 => row916
  | 917 => row917
  | 918 => row918
  | 919 => row919
  | 920 => row920
  | 921 => row921
  | 922 => row922
  | 923 => row923
  | 924 => row924
  | 925 => row925
  | 926 => row926
  | 927 => row927
  | 928 => row928
  | 929 => row929
  | 930 => row930
  | 931 => row931
  | 932 => row932
  | 933 => row933
  | 934 => row934
  | 935 => row935
  | 936 => row936
  | 937 => row937
  | i => Ext.boxes28 i
set_option maxHeartbeats 26000000 in
theorem middle_band {i : ℕ} (hi : 96 ≤ i) (ht : i < 1014) : Band i (middle i) := by
  by_cases hz : i < 887 ∨ 938 ≤ i
  · have hb : middle i = Ext.boxes28 i := by
      unfold middle
      split <;> omega
    rw [hb]
    exact Ext.boxes28_band hi (by omega)
  have hl : 887 ≤ i := by omega
  have hu : i < 938 := by omega
  interval_cases i
  · exact band887
  · exact band888
  · exact band889
  · exact band890
  · exact band891
  · exact band892
  · exact band893
  · exact band894
  · exact band895
  · exact band896
  · exact band897
  · exact band898
  · exact band899
  · exact band900
  · exact band901
  · exact band902
  · exact band903
  · exact band904
  · exact band905
  · exact band906
  · exact band907
  · exact band908
  · exact band909
  · exact band910
  · exact band911
  · exact band912
  · exact band913
  · exact band914
  · exact band915
  · exact band916
  · exact band917
  · exact band918
  · exact band919
  · exact band920
  · exact band921
  · exact band922
  · exact band923
  · exact band924
  · exact band925
  · exact band926
  · exact band927
  · exact band928
  · exact band929
  · exact band930
  · exact band931
  · exact band932
  · exact band933
  · exact band934
  · exact band935
  · exact band936
  · exact band937
def boxes29 : ℕ → ℕ
  | 1014 => row1014
  | 1015 => row1015
  | 1016 => row1016
  | 1017 => row1017
  | 1018 => row1018
  | 1019 => row1019
  | 1020 => row1020
  | 1021 => row1021
  | 1022 => row1022
  | 1023 => row1023
  | 1024 => row1024
  | 1025 => row1025
  | 1026 => row1026
  | 1027 => row1027
  | 1028 => row1028
  | 1029 => row1029
  | 1030 => row1030
  | 1031 => row1031
  | 1032 => row1032
  | 1033 => row1033
  | 1034 => row1034
  | 1035 => row1035
  | 1036 => row1036
  | 1037 => row1037
  | 1038 => row1038
  | 1039 => row1039
  | 1040 => row1040
  | 1041 => row1041
  | i => middle i
set_option maxHeartbeats 26000000 in
theorem boxes29_band {i : ℕ} (hi : 96 ≤ i) (ht : i < 1042) : Band i (boxes29 i) := by
  by_cases hz : i < 1014 ∨ 1042 ≤ i
  · have hb : boxes29 i = middle i := by
      unfold boxes29
      split <;> omega
    rw [hb]
    exact middle_band hi (by omega)
  have hl : 1014 ≤ i := by omega
  have hu : i < 1042 := by omega
  interval_cases i
  · exact band1014
  · exact band1015
  · exact band1016
  · exact band1017
  · exact band1018
  · exact band1019
  · exact band1020
  · exact band1021
  · exact band1022
  · exact band1023
  · exact band1024
  · exact band1025
  · exact band1026
  · exact band1027
  · exact band1028
  · exact band1029
  · exact band1030
  · exact band1031
  · exact band1032
  · exact band1033
  · exact band1034
  · exact band1035
  · exact band1036
  · exact band1037
  · exact band1038
  · exact band1039
  · exact band1040
  · exact band1041
end SignedReflection.Reciprocal.Micro.Joint.Seq
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq
def d29 : Multi.Grid := ⟨⟨596,1042,512,boxes29,fun _ _ => []⟩,fun _ _ => []⟩
set_option maxHeartbeats 650000000 in
set_option maxRecDepth 65536 in
theorem ok29 : Ext.Sound d29.toData := by
  refine ⟨by decide,by decide,by decide,?_,?_,?_⟩
  · intro i hi
    change i < 1042-596 at hi
    change Band (596+i) (boxes29 (596+i))
    exact boxes29_band (by omega) (by omega)
  · decide +kernel
  · unfold Ext.Checked
    decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Seq
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq
def boxes30 : ℕ → ℕ
  | 1042 => row1042
  | 1043 => row1043
  | 1044 => row1044
  | 1045 => row1045
  | 1046 => row1046
  | 1047 => row1047
  | 1048 => row1048
  | 1049 => row1049
  | 1050 => row1050
  | 1051 => row1051
  | 1052 => row1052
  | 1053 => row1053
  | 1054 => row1054
  | 1055 => row1055
  | 1056 => row1056
  | 1057 => row1057
  | 1058 => row1058
  | 1059 => row1059
  | 1060 => row1060
  | 1061 => row1061
  | 1062 => row1062
  | 1063 => row1063
  | 1064 => row1064
  | 1065 => row1065
  | 1066 => row1066
  | 1067 => row1067
  | 1068 => row1068
  | 1069 => row1069
  | 1070 => row1070
  | 1071 => row1071
  | 1072 => row1072
  | 1073 => row1073
  | 1074 => row1074
  | 1075 => row1075
  | 1076 => row1076
  | 1077 => row1077
  | i => boxes29 i
set_option maxHeartbeats 26000000 in
theorem boxes30_band {i : ℕ} (hi : 96 ≤ i) (ht : i < 1078) : Band i (boxes30 i) := by
  by_cases hz : i < 1042
  · have hb : boxes30 i = boxes29 i := by
      unfold boxes30
      split <;> omega
    rw [hb]
    exact boxes29_band hi hz
  have hl : 1042 ≤ i := by omega
  interval_cases i
  · exact band1042
  · exact band1043
  · exact band1044
  · exact band1045
  · exact band1046
  · exact band1047
  · exact band1048
  · exact band1049
  · exact band1050
  · exact band1051
  · exact band1052
  · exact band1053
  · exact band1054
  · exact band1055
  · exact band1056
  · exact band1057
  · exact band1058
  · exact band1059
  · exact band1060
  · exact band1061
  · exact band1062
  · exact band1063
  · exact band1064
  · exact band1065
  · exact band1066
  · exact band1067
  · exact band1068
  · exact band1069
  · exact band1070
  · exact band1071
  · exact band1072
  · exact band1073
  · exact band1074
  · exact band1075
  · exact band1076
  · exact band1077
end SignedReflection.Reciprocal.Micro.Joint.Seq
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq
def d30 : Multi.Grid := ⟨⟨616,1078,512,boxes30,fun _ _ => []⟩,fun _ _ => []⟩
set_option maxHeartbeats 650000000 in
set_option maxRecDepth 65536 in
theorem ok30 : Ext.Sound d30.toData := by
  refine ⟨by decide,by decide,by decide,?_,?_,?_⟩
  · intro i hi
    change i < 1078-616 at hi
    change Band (616+i) (boxes30 (616+i))
    exact boxes30_band (by omega) (by omega)
  · decide +kernel
  · unfold Ext.Checked
    decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Seq
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq
def d31 : Multi.Grid := ⟨⟨640,976,512,boxes29,fun _ _ => []⟩,fun _ _ => []⟩
set_option maxHeartbeats 650000000 in
set_option maxRecDepth 65536 in
theorem ok31 : Ext.Sound d31.toData := by
  refine ⟨by decide,by decide,by decide,?_,?_,?_⟩
  · intro i hi
    change i < 976-640 at hi
    change Band (640+i) (boxes29 (640+i))
    exact boxes29_band (by omega) (by omega)
  · decide +kernel
  · unfold Ext.Checked
    decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Seq
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq
def d32 : Multi.Grid := ⟨⟨672,976,512,boxes29,fun _ _ => []⟩,fun _ _ => []⟩
set_option maxHeartbeats 650000000 in
set_option maxRecDepth 65536 in
theorem ok32 : Ext.Sound d32.toData := by
  refine ⟨by decide,by decide,by decide,?_,?_,?_⟩
  · intro i hi
    change i < 976-672 at hi
    change Band (672+i) (boxes29 (672+i))
    exact boxes29_band (by omega) (by omega)
  · decide +kernel
  · unfold Ext.Checked
    decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Seq
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq
def d33 : Multi.Grid := ⟨⟨700,976,512,boxes29,fun _ _ => []⟩,fun _ _ => []⟩
set_option maxHeartbeats 650000000 in
set_option maxRecDepth 65536 in
theorem ok33 : Ext.Sound d33.toData := by
  refine ⟨by decide,by decide,by decide,?_,?_,?_⟩
  · intro i hi
    change i < 976-700 at hi
    change Band (700+i) (boxes29 (700+i))
    exact boxes29_band (by omega) (by omega)
  · decide +kernel
  · unfold Ext.Checked
    decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Seq
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq
def d34 : Multi.Grid := ⟨⟨728,976,512,boxes29,fun _ _ => []⟩,fun _ _ => []⟩
set_option maxHeartbeats 650000000 in
set_option maxRecDepth 65536 in
theorem ok34 : Ext.Sound d34.toData := by
  refine ⟨by decide,by decide,by decide,?_,?_,?_⟩
  · intro i hi
    change i < 976-728 at hi
    change Band (728+i) (boxes29 (728+i))
    exact boxes29_band (by omega) (by omega)
  · decide +kernel
  · unfold Ext.Checked
    decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Seq
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq
def d35 : Multi.Grid := ⟨⟨752,976,512,boxes29,fun _ _ => []⟩,fun _ _ => []⟩
set_option maxHeartbeats 650000000 in
set_option maxRecDepth 65536 in
theorem ok35 : Ext.Sound d35.toData := by
  refine ⟨by decide,by decide,by decide,?_,?_,?_⟩
  · intro i hi
    change i < 976-752 at hi
    change Band (752+i) (boxes29 (752+i))
    exact boxes29_band (by omega) (by omega)
  · decide +kernel
  · unfold Ext.Checked
    decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Seq
end
