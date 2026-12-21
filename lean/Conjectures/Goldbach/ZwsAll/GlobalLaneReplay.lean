import Conjectures.Goldbach.ZwsAll.Batch20

/- Adapted and regrouped from Zhe Wei, Higgsinos/goldbach, c8c2428650c432de7b09617d66e92834a3c541fa,
spectral-chen-grh. Apache-2.0. Sources and additional credits in ZwsAll.lean. -/

/- SpectralChen.Clocks.GlobalLaneReplay -/
section
noncomputable section
namespace SpectralChen.Lanes
open SpectralChen.Intervals.Rows.Ordered.Grid (tick extra)
structure Job where
  n : ℕ
  c : ℕ
  m : ℕ
  K : ℕ
  x : Pair

namespace Job
variable (b : Job)
def state := stream b.n b.c b.m b.K b.x
def safe := validStream b.n b.c b.m b.K b.x
def out := finish b.n b.c b.m b.K b.x
def len (r : ℕ) := lengthTo b.K r

def run (i : ℕ) (x : Pair) : ℕ → Pair
  | 0 => x
  | k+1 =>
    let j := firstBin b.K + (i+(k+1))
    cross b.n b.c (price (tick b.K j)) j (run i x k) b.m

def test (i : ℕ) (x : Pair) : ℕ → Bool
  | 0 => x.check b.n
  | k+1 => test i x k && pays (tick b.K (firstBin b.K+(i+(k+1)))) &&
           (b.run i x (k+1)).check b.n

def resume (i : ℕ) (x : Pair) (r : ℕ) :=
  cross b.n b.c (price (extra b.K r)) r (b.run i x (b.len r - i)) 1

def matchesPair (i : ℕ) (x : Pair) (k : ℕ) (y : Pair) :=
  b.test i x k && ((b.run i x k).u == y.u) && ((b.run i x k).d == y.d)

structure Point (i : ℕ) (x : Pair) : Prop where
  guard : b.safe i = true
  eq : b.state i = x

variable {b : Job} {i j k : ℕ} {x y : Pair}

theorem start (b : Job) (h : b.x.check b.n = true) : b.Point 0 b.x :=
  ⟨h,rfl⟩

theorem Point.run (h : b.Point i x) (k : ℕ) : b.run i x k = b.state (i+k) := by
  induction k with
  | zero => exact h.eq.symm
  | succ k ih =>
    rw [Job.run,ih]
    rfl

theorem Point.test (h : b.Point i x) (hp : b.test i x k = true) : b.safe (i+k) = true := by
  induction k with
  | zero => exact h.guard
  | succ k ih =>
    rw [Job.test,Bool.and_eq_true,Bool.and_eq_true] at hp
    have hh := hp.2
    rw [h.run] at hh
    change (b.safe (i+k) && pays (tick b.K (firstBin b.K+(i+(k+1)))) &&
      (b.state (i+(k+1))).check b.n) = true
    exact (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨ih hp.1.1,hp.1.2⟩,hh⟩

theorem Point.next (h : b.Point i x) (k : ℕ) (hv : b.matchesPair i x k y = true) :
    b.Point (i+k) y := by
  simp only [matchesPair,Bool.and_eq_true,beq_iff_eq] at hv
  refine ⟨h.test hv.1.1,?_⟩
  rw [← h.run k]
  exact (show ∀ X Y : Pair, X.u = Y.u → X.d = Y.d → X = Y by
    rintro ⟨u,d⟩ ⟨v,w⟩ (rfl : u = v) (rfl : d = w)
    rfl) _ _ hv.1.2 hv.2

theorem Point.finish (h : b.Point i x) (hle : i ≤ b.len j) :
    b.resume i x j = b.out j := by
  rw [resume,h.run,Nat.add_sub_of_le hle]
  rfl

def pack (n : Nat) (x : Pair) : Nat := (x.d <<< (width*n)) + x.u

end Job

end SpectralChen.Lanes
end
end
