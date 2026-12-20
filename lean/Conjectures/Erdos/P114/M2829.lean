import Conjectures.Erdos.P114.M2827
import Conjectures.Erdos.P114.M2804
open EHP.Certificates.FineStrip EHP.Certificates.QuinticPaired
namespace EHP.Certificates.SexticCubic
structure Mark where
  band : Band
  anchor : ℤ
structure Row where
  both : List Mark
  one : List Band
  deriving Inhabited
def Row.two (r : Row) : List Band := r.both.map Mark.band
def Row.units (r : Row) : ℕ := bandUnits r.two + bandUnits r.one
def scaled (scale : ℕ) (w : Band) : Band := ⟨w.lo*scale,w.hi*scale⟩
def Row.check (c : CubicHeightColumn) (scale cap : ℕ) (r : Row) : Bool :=
  (HeightBands.ordered cap 0 r.two && HeightBands.ordered cap 0 r.one) &&
  (r.both.all (fun m => c.bothPass (scaled scale m.band) m.anchor) &&
   r.one.all (fun w => c.onePass (scaled scale w)))
def run (N scale cap : ℕ) (b : Phase) (f g : IntSpan) (i : ℕ) : List Row → Bool
  | [] => true
  | r::rs => Row.check (column N i b f g) scale cap r && run N scale cap b f g (i+1) rs
def Block (N scale cap : ℕ) (b : Phase) (f g : IntSpan) (start stop units : ℕ) : Prop :=
  ∃ rs : List Row, start+rs.length=stop ∧ (rs.map Row.units).sum=units ∧ run N scale cap b f g start rs=true
theorem block_checked (N scale cap : ℕ) (b : Phase) (f g : IntSpan)
    (start stop units : ℕ) (rs : List Row) (checked : run N scale cap b f g start rs=true)
    (extent : start+rs.length=stop) (mass : (rs.map Row.units).sum=units) :
    Block N scale cap b f g start stop units := ⟨rs,extent,mass,checked⟩
private theorem run_append (N scale cap : ℕ) (b : Phase) (f g : IntSpan)
    (rs ss : List Row) (i : ℕ) (left : run N scale cap b f g i rs=true)
    (right : run N scale cap b f g (i+rs.length) ss=true) :
    run N scale cap b f g i (rs++ss)=true := by
  induction rs generalizing i with
  | nil => simpa using right
  | cons r rs ih =>
    have H := Bool.and_eq_true_iff.mp left
    change _ && _ = true
    apply Bool.and_eq_true_iff.mpr
    refine ⟨H.1,ih (i+1) H.2 ?_⟩
    rwa [show i+1+rs.length=i+(r::rs).length by simp; omega]
theorem block_join {N scale cap : ℕ} {b : Phase} {f g : IntSpan} {i j k u v : ℕ}
    (left : Block N scale cap b f g i j u) (right : Block N scale cap b f g j k v) :
    Block N scale cap b f g i k (u+v) := by
  obtain ⟨rs,rlen,mass,first⟩ := left
  obtain ⟨ss,slen,weight,second⟩ := right
  refine ⟨rs++ss,by rw [List.length_append]; omega,?_,?_⟩
  · simp only [List.map_append,List.sum_append,mass,weight]
  · exact run_append _ _ _ _ _ _ rs ss i first (rlen.symm ▸ second)
def rowAt (rs : List Row) (i : ℕ) : Row := rs[i]?.getD ⟨[],[]⟩
theorem checked_at {N scale cap : ℕ} {b : Phase} {f g : IntSpan} (rs : List Row)
    (j i : ℕ) (hi : i<rs.length) (ok : run N scale cap b f g j rs=true) :
    Row.check (column N (j+i) b f g) scale cap (rowAt rs i)=true := by
  induction rs generalizing j i with
  | nil => simp at hi
  | cons r rs ih =>
    have H := Bool.and_eq_true_iff.mp ok
    cases i with
    | zero => simpa [rowAt] using H.1
    | succ i =>
      have tail := ih (j+1) i (by simpa using hi) H.2
      rwa [show j+1+i=j+(i+1) by omega] at tail
theorem sum_row_units (rs : List Row) :
    ∑ i ∈ Finset.range rs.length, (rowAt rs i).units = (rs.map Row.units).sum := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rw [List.length_cons,Finset.sum_range_succ']
    simpa [rowAt,add_comm] using congrArg (fun t : ℕ => t+r.units) ih
end EHP.Certificates.SexticCubic
