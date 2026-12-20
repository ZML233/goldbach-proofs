namespace Landau511TripleR233to299Fast

def scale : Nat := 1000000000000
def omegaLower : Nat := 560700000000

def floorScaled (num den : Nat) : Nat := scale * num / den
def ceilScaled (num den : Nat) : Nat := (scale * num + den - 1) / den
def mulDown (x y : Nat) : Nat := x * y / scale
def commonBetaNum (n b i k : Nat) : Nat :=
  8 * b * (n - i) + k * (4 * n + 5 * i - 3)

structure WI where
  lo : Nat
  hi : Nat
  weight : Nat

def withNat {α : Type} (v : Nat) (f : Nat → α) : α :=
  match v with
  | 0 => f 0
  | n + 1 => f (n + 1)

def forceWIList {α : Type} : List WI → (List WI → α) → α
  | [], f => f []
  | ⟨l, h, w⟩ :: xs, f =>
    withNat l fun l' => withNat h fun h' => withNat w fun w' =>
      forceWIList xs fun xs' => f (⟨l', h', w'⟩ :: xs')

def insertDistinct (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
      match Nat.blt x y with
      | true => x :: y :: ys
      | false =>
        match Nat.beq x y with
        | true => y :: ys
        | false => y :: insertDistinct x ys

def clipped (lo hi weight domainLo domainHi : Nat) : Option WI :=
  withNat (match Nat.blt lo domainLo with | true => domainLo | false => lo) fun lo' =>
  withNat (match Nat.blt hi domainHi with | true => hi | false => domainHi) fun hi' =>
  withNat weight fun w =>
    match Nat.blt lo' hi' with
    | true =>
      match Nat.blt 0 w with
      | true => some ⟨lo', hi', w⟩
      | false => none
    | false => none

def consOpt : Option WI → List WI → List WI
  | none, xs => xs
  | some x, xs => x :: xs

def typeIntervals (b1lo b1hi b2lo b2hi lo hi aMax sigmaMin : Nat) : List WI :=
  match Nat.ble aMax (b1lo + b2lo) with
  | true =>
    match Nat.ble (b1hi + b2hi) sigmaMin with
    | true => consOpt (clipped lo hi omegaLower lo hi) []
    | false =>
      consOpt (clipped (aMax - b1lo - b2lo) (sigmaMin - b1hi - b2hi) omegaLower lo hi)
        (consOpt (clipped (aMax - b2lo) (sigmaMin - b2hi) omegaLower lo hi)
          (consOpt (clipped (aMax - b1lo) (sigmaMin - b1hi) omegaLower lo hi) []))
  | false =>
    consOpt (clipped (aMax - b1lo - b2lo) (sigmaMin - b1hi - b2hi) omegaLower lo hi)
      (consOpt (clipped (aMax - b2lo) (sigmaMin - b2hi) omegaLower lo hi)
        (consOpt (clipped (aMax - b1lo) (sigmaMin - b1hi) omegaLower lo hi) []))

def sieveRev : List (Nat × Nat × Nat) :=
  [(5, 1, 500000000000),
   (49, 10, 499671268902),
   (24, 5, 498614958448),
   (47, 10, 496712929145),
   (23, 5, 493827160493),
   (9, 2, 489795918367),
   (22, 5, 484429065743),
   (43, 10, 477502295684),
   (21, 5, 468750000000),
   (41, 10, 457856399583),
   (4, 1, 444444444444),
   (39, 10, 428061831153),
   (19, 5, 408163265306),
   (37, 10, 384087791495),
   (18, 5, 355029585798),
   (7, 2, 320000000000),
   (17, 5, 277777777777),
   (33, 10, 226843100189),
   (16, 5, 165289256198),
   (31, 10, 90702947845),
   (301, 100, 9900745031)]

def sieveClipGo (lo hi residual : Nat) : List (Nat × Nat × Nat) → List WI
  | [] => []
  | (pq, q, w) :: rest =>
    consOpt (clipped lo (q * residual / pq) w lo hi) (sieveClipGo lo hi residual rest)

def insertEndpoints : List WI → List Nat → List Nat
  | [], acc => acc
  | x :: xs, acc => insertEndpoints xs (insertDistinct x.lo (insertDistinct x.hi acc))

def firstCover (lo hi : Nat) : List WI → Nat
  | [] => 0
  | x :: xs =>
    match Nat.ble x.lo lo with
    | true =>
      match Nat.ble hi x.hi with
      | true => x.weight
      | false => firstCover lo hi xs
    | false => firstCover lo hi xs

def segmentsAcc (xs : List WI) (den current acc : Nat) : List Nat → Nat
  | [] => acc
  | next :: rest =>
    match Nat.blt 0 current with
    | true =>
      match Nat.blt current next with
      | true =>
        withNat (firstCover current next xs) fun weight =>
          match Nat.blt 0 weight with
          | true =>
            withNat (acc + mulDown (floorScaled den current - ceilScaled den next) weight) fun acc' =>
              segmentsAcc xs den next acc' rest
          | false => segmentsAcc xs den next acc rest
      | false => segmentsAcc xs den next acc rest
    | false => segmentsAcc xs den next acc rest

def reciprocal (b1lo b1hi b2lo b2hi lo hi aMax sigmaMin half den : Nat) : Nat :=
  withNat (half - b1hi - b2hi) fun residual =>
    forceWIList (typeIntervals b1lo b1hi b2lo b2hi lo hi aMax sigmaMin ++ sieveClipGo lo hi residual sieveRev) fun all =>
      match insertEndpoints all [] with
      | [] => 0
      | first :: rest => segmentsAcc all den first 0 rest

def rowBoxesGo (n b i den b1lo b1hi domainLo aMax sigmaMin half : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, j, acc =>
    withNat (commonBetaNum n b i (j + 1)) fun b2lo =>
    withNat (commonBetaNum n b i (j + 2)) fun b2hi =>
    withNat (reciprocal b1lo b1hi b2lo b2hi domainLo b2lo aMax sigmaMin half den) fun lower =>
    withNat (acc + mulDown lower (floorScaled (den * den) (b1hi * b2hi))) fun acc' =>
      rowBoxesGo n b i den b1lo b1hi domainLo aMax sigmaMin half k (j + 1) acc'

def rowBoxes (n b i den i1 : Nat) : Nat :=
  withNat (commonBetaNum n b i i1) fun b1lo =>
  withNat (commonBetaNum n b i (i1 + 1)) fun b1hi =>
  withNat (commonBetaNum n b i 0) fun domainLo =>
  withNat ((2 * n + i + 1) * 6 * b) fun aMax =>
  withNat ((10 * n - i - 1) * 2 * b) fun sigmaMin =>
  withNat (den / 2) fun half =>
    rowBoxesGo n b i den b1lo b1hi domainLo aMax sigmaMin half (i1 - 1) 0 0

def tripleChunkGo (n b i den square : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, cur, acc =>
    withNat (acc + mulDown square (rowBoxes n b i den (cur + 1))) fun acc' =>
      tripleChunkGo n b i den square k (cur + 1) acc'

def tripleChunk (n b i den width start len : Nat) : Nat :=
  withNat (mulDown width width) fun square =>
    tripleChunkGo n b i den square len start 0

end Landau511TripleR233to299Fast
