/-
SPDX-License-Identifier: Apache-2.0

Arithmetic for the finite exclusion.

Each collection is a natural number with a length and fixed-width fields.
Windows, permutations, residual tables, and range checks are justified in
the companion proofs. Index hints are checked at the relevant boundaries.
Every computed value is stored together with its defining equality.
-/

namespace OrderTriple.Witness.Packed

def rep (w n : Nat) : Nat := ((1 <<< (w*n)) - 1) / ((1 <<< w) - 1)

def raw (w n a b c : Nat) := rep (w+1) n * (a % 2^w) + b + c

def bits (w n a b c : Nat) : Nat :=
  let r := rep (w+1) n
  let f := 1 <<< w
  let x := raw w n a b c
  (((x &&& (r * (f-1))) + r * (f-4)) &&& (r * f))

def good (w n a b c : Nat) : Bool :=
  bits w n a b c == rep (w+1) n * (1 <<< w)

def copies (w m k b : Nat) := rep (w*m) (k+1)*b

def tag (w a : Nat) := (16*a) % 2^w

def query (w m k b c a : Nat) :=
  good w (m*k) (16*a) (copies (w+1) m k b >>> ((w+1)*(m-a % m))) c

def firstOnly (w h t : Nat) := t ^^^ (t &&& (t <<< (w*h)))

def picks (w n h q : Nat) : Nat := firstOnly w h (q &&& rep w n)

def diff (w h x t : Nat) :=
  (x ^^^ (x >>> (w*h))) &&& (t*(2^w-1))

def swap (w h x t : Nat) :=
  let d := diff w h x t
  x ^^^ d ^^^ (d <<< (w*h))

def periodic (w n h : Nat) : Nat :=
  Nat.div (rep w n) (1 + (1 <<< (w*h))) <<< (w-1)

def step (w n h f x : Nat) : Nat :=
  let full := rep w n <<< (w-1)
  let y := x >>> (h*w)
  let mark := (((full+x)-y) ^^^ f) &&& periodic w n h
  swap w h x (picks w n h (mark >>> (w-1)))

def band (w n f : Nat) : Nat → Nat → Nat
  | 0,x => x
  | k+1,x => band w n f k (step w n (1 <<< k) f x)

def stages (w n x : Nat) : Nat → Nat
  | 0 => x
  | k+1 =>
    let f := (rep w n <<< (w-1)) - periodic w n (1 <<< (k+1))
    band w n f (k+1) (stages w n x k)

def network (w k x : Nat) := band w (1 <<< k) 0 k (stages w (1 <<< k) x (k-1))

def flags (w n f : Nat) : Nat := (f &&& rep w n) * ((1 <<< w)-1)

def choose (w n f x : Nat) := x &&& flags w n f

def except (w n f x : Nat) := x ^^^ choose w n f x

def slide (up : Bool) (d x : Nat) : Nat := if up then x <<< d else x >>> d

def flow (up : Bool) (w n h f x : Nat) : Bool × Nat :=
  let m := flags w n f
  let a := x &&& m
  let b := x ^^^ a
  let d := w*h
  let y := slide up d a
  ((b &&& slide up d m == 0) && (up || y <<< d == a), b ^^^ y)

def forecast (up : Bool) (w n h f d : Nat) : Nat :=
  let p := choose w n f d
  d ^^^ p ^^^ slide up (w*h) p

def route (up : Bool) (w n j : Nat) : Nat → Nat → Nat → Bool × Nat
  | 0,x,_ => (true,x)
  | k+1,x,d =>
    let b := if up then k else j-k
    let h := 1 <<< b
    let f := d >>> b
    let a := flow up w n h f x
    let r := route up w n j k a.2 (forecast up w n h f d)
    (a.1 && r.1, r.2)

def collectPrefix (w n holes : Nat) : Nat :=
  (holes*rep w n) &&& ((1 <<< (w*n))-1)

def condense (w n k f x : Nat) : Bool × Nat :=
  let holes := rep w n ^^^ (f &&& rep w n)
  let d := choose w n f (collectPrefix w n holes)
  route false w n (k-1) k x d

def indices (w n : Nat) : Nat :=
  ((n <<< (w*n)) - rep w (n+1) + 1) / ((1 <<< w)-1)

def nz (w n x : Nat) : Nat :=
  ((x+rep w n*((1 <<< (w-1))-1)) >>> (w-1)) &&& rep w n

def colors (w b n x : Nat) : Nat :=
  (x >>> b) &&& (rep w n * ((1 <<< (w-b-1))-1))

def takeFirst (w b n x : Nat) : Nat :=
  let y := colors w b n x
  nz w n y &&& nz w n (y ^^^ (y <<< w))

def spread (w b n m k x : Nat) : Bool × Nat :=
  let y := colors w b n x
  let d := (y + (rep w n <<< (w-1))) - (indices w n + rep w n)
  route true w m 0 k x (choose w n (nz w n y) d)

def mask (n b : Nat) := rep 96 n * ((1 <<< b)-1)

def clip (n b x : Nat) := x &&& mask n b

def halfQuo (n m x : Nat) :=
  let c := (1 <<< 90) / m + 1
  let r := rep 192 ((n+1)/2)*((1 <<< 66)-1)
  (((x &&& r)*c) >>> 90) &&& r

def quotient (n m x : Nat) :=
  halfQuo n m x ^^^ (halfQuo n m (x >>> 96) <<< 96)

def belowMask (n m r : Nat) :=
  let y := r+rep 96 n*((1 <<< 24)-m)
  clip n 24 y == y

def stamp (n m x : Nat) : Bool × Nat :=
  let q := clip n 66 (quotient n m x)
  let r := clip n 24 (x - q*m)
  let f := nz 96 n x
  let b := (clip n 66 x == x) && (q*m+r == x) && (choose 96 n f x == x) && (belowMask n m r)
  (b,x+(r+(f &&& rep 96 n))*(1 <<< 66))

def word (m a : Nat) := a+(a % m+1)*2^66

def ticks (n : Nat) := (((n+1) <<< (96*n)) - rep 96 (n+1)) / ((1 <<< 96)-1)

def aligned (m x : Nat) : Bool :=
  let f := nz 96 m x
  (x >>> (96*m) == 0) && (clip m 66 x + choose 96 m f (ticks m)*(1 <<< 66) == x)

structure Row where
  len : Nat
  dense : Nat
  slots : Nat

def stampRow (n m k f x : Nat) : Bool × Row :=
  let a := condense 96 n k f (choose 96 n f x)
  let j := f % ((1 <<< 96)-1)
  let b := spread 96 66 j m (Nat.log2 m + 1) a.2
  (a.1 && (a.2 >>> (96*j) == 0) && b.1 && aligned m b.2, ⟨j,a.2,b.2⟩)

def peel (n m k : Nat) : Nat → Nat → Bool × List Row
  | 0,x => (x == 0,[])
  | d+1,x =>
    let f := takeFirst 96 66 n x
    let a := stampRow n m k f x
    let b := peel n m k d (except 96 n f x)
    (a.1 && b.1, a.2 :: b.2)

def buildRows (m k d x : Nat) : Bool × List Row :=
  let n := 1 <<< k
  let a := stamp n m x
  let b := peel n m k d (network 96 k a.2)
  (a.1 && b.1,b.2)

def stripe (n h : Nat) :=
  copies 24 (2*h) (n/(2*h)) ((1 <<< (24*h))-1)

def weave (n h x y : Nat) := y ^^^ (stripe n h &&& (x ^^^ y))

def flatten (n x : Nat) : Nat → Nat
  | 0 => x
  | k+1 =>
    let h := 1 <<< k
    let z := flatten n x k
    weave (4*n) h z (z >>> (24*(3*h)))

def loc (i h : Nat) : Nat := i+3*(h*(i/h))

def mirror (n : Nat) : Nat → Nat → Nat
  | 0,x => x
  | k+1,x =>
    let h := 1 <<< k
    mirror n k (weave n h (x >>> (24*h)) (x <<< (24*h)))

def backwards (m x : Nat) : Nat :=
  let k := Nat.log2 m+1
  let n := 1 <<< k
  mirror n k x >>> (24*(n-m))

def padded (m s x : Nat) : Nat :=
  let e := rep 96 m ^^^ nz 96 m x
  clip m 19 x * 16 + e*s

def labels (m s x : Nat) : Nat :=
  flatten m (padded m s x) (Nat.log2 m+1) % (1 <<< (24*m))

def turned (rev : Bool) (m x : Nat) :=
  let z := labels m 8 x
  if rev then backwards m z else (1 <<< (24*m))-1-z

def locate (x : Nat) : Nat :=
  let t := (x ^^^ ((x-1) &&& x)) >>> 23
  let r := (1 <<< 24)-1
  (t % (r*r)) / r

def inspect (test : Nat → Bool) : Nat → Nat → Bool
  | 0,x => x == 0
  | f+1,x =>
    (x == 0) || (let i := locate x
                 test i && inspect test f (x ^^^ ((1 <<< 23) <<< (24*i))))

def fetch (x i : Nat) : Nat := (x >>> (96*i)) % (1 <<< 66)

def offset (rev : Bool) (m a : Nat) := if rev then (a+1) % m else m-a % m

def place (rev : Bool) (n i : Nat) := if rev then n-1-i else i

def exactAt (rev : Bool) (m n b c a i : Nat) : Bool :=
  let u := fetch b ((i+offset rev m a) % m)
  let v := fetch c (place rev n i)
  (i < n) && (!(if rev then a == u+v else a+u == v) || !(Nat.gcd a u == 1))

def amount (rev : Bool) (a : Nat) :=
  if rev then (2^19-a % 2^19)*16 else a*16+1

def report (rev : Bool) (m k b c a : Nat) :=
  let n := m*k
  let y := copies 24 m k (labels m 4 b) >>> (24*offset rev m a)
  let t := turned rev n c
  (rep 24 n * (1 <<< 23)) ^^^ bits 23 n (amount rev a) y t

def clear (rev : Bool) (m k b c a : Nat) : Bool :=
  let e := report rev m k b c a
  (e == 0) || inspect (exactAt rev m (m*k) b c a) 256 e

structure Ready where
  len : Nat
  dense : Nat
  slots : Nat
  ltag : Nat
  rtag : Nat

def prep (positive : Bool) (m : Nat) (z : Row) : Ready :=
  ⟨z.len,z.dense,z.slots,if positive then labels m 4 z.slots else 0,
    turned positive m z.slots % (1 <<< (24*m))⟩

def detect (rev : Bool) (m k bx cx a : Nat) :=
  let n := m*k
  let y := copies 24 m k bx >>> (24*offset rev m a)
  (rep 24 n * (1 <<< 23)) ^^^ bits 23 n (amount rev a) y cx

def verifyOne (rev : Bool) (m k b c bx cx a : Nat) : Bool :=
  let e := detect rev m k bx cx a
  (e == 0) || inspect (exactAt rev m (m*k) b c a) 256 e

def mount (w m x y : Nat) := x % (1 <<< (w*m)) + (y <<< (w*m))

def pile (m : Nat) : List Ready → Nat
  | [] => 0
  | b::bs => mount 96 m b.slots (pile m bs)

def sigPile (rev : Bool) (m : Nat) : List Ready → Nat
  | [] => 0
  | b::bs =>
    if rev then mount 24 (m*bs.length) (sigPile rev m bs) b.rtag
    else mount 24 m b.rtag (sigPile rev m bs)

def runLane (rev : Bool) (m k b c bx cx d : Nat) : Nat → Bool
  | 0 => true
  | i+1 => verifyOne rev m k b c bx cx (fetch d i) && runLane rev m k b c bx cx d i

def runBox (rev : Bool) (m : Nat) (z : Ready) (a len : Nat) (bs cs : List Ready) : Bool :=
  let c := pile m cs
  let cx := sigPile rev m cs
  let d := (z.dense >>> (96*a)) % (1 <<< (96*len))
  bs.all (fun b => runLane rev m cs.length b.slots c b.ltag cx d len)

structure Job where
  rev : Bool
  z : Ready
  bs : List Ready
  cs : List Ready

def pairJob (rev : Bool) (z : Ready) (bs cs : List Ready) :=
  if bs.length ≤ cs.length then Job.mk rev z bs cs else Job.mk rev z cs bs

def orderedJob (z : Ready) (bs cs : List Ready) := Job.mk false z bs cs

def longer (z : Ready) (bs : List Ready) : List Ready := bs.filter (fun b => z.len < b.len)

def atLeast (z : Ready) (bs : List Ready) : List Ready := bs.filter (fun b => z.len ≤ b.len)

def jobs (as bs cs : List Ready) : List Job :=
  (as.map fun z => orderedJob z (atLeast z bs) (atLeast z cs)) ++
  (bs.map fun z => orderedJob z (longer z as) (atLeast z cs)) ++
  (cs.map fun z => pairJob true z (longer z as) (longer z bs))

def stride (m : Nat) (p : Job) : Nat :=
  if p.bs.isEmpty || p.cs.isEmpty then 0 else max 1536 (m*p.bs.length*p.cs.length)

def work (m : Nat) : List Job → Nat
  | [] => 0
  | p::ps => stride m p*p.z.len + work m ps

def roundUp (a d : Nat) := (a+d-1)/d

def sectionOK (m lo hi : Nat) (p : Job) : Bool :=
  let d := stride m p
  let a := roundUp lo d
  let b := min p.z.len (roundUp hi d)
  decide (b ≤ a) || runBox p.rev m p.z a (b-a) p.bs p.cs

def intervalOK (m : Nat) : List Job → Nat → Nat → Bool
  | [],_,_ => true
  | p::ps,lo,hi =>
    let d := stride m p*p.z.len
    (hi == 0) || ((decide (d ≤ lo) || sectionOK m lo hi p) &&
                  intervalOK m ps (lo-d) (hi-d))

def consBits (b x y : Nat) := x + (y <<< b)

def headBits (b x : Nat) := x % (1 <<< b)

def canStore (m : Nat) (z : Ready) : Bool :=
  decide (z.len < 2^24) && (z.dense >>> (96*z.len) == 0) && (z.slots >>> (96*m) == 0) &&
    (z.ltag >>> (24*m) == 0) && (z.rtag >>> (24*m) == 0)

def emit (m : Nat) : List Ready → Nat
  | [] => 0
  | z::zs => consBits 24 z.len (consBits (96*m) z.slots
      (consBits (96*z.len) z.dense (consBits (24*m) z.ltag (consBits (24*m) z.rtag (emit m zs)))))

def parse (m : Nat) : Nat → Nat → List Ready
  | 0,_ => []
  | d+1,x =>
    let l := headBits 24 x
    let z := x >>> 24
    let y := z >>> (96*m)
    let u := y >>> (96*l)
    let w := u >>> (24*m)
    ⟨l,headBits (96*l) y,headBits (96*m) z,headBits (24*m) u,headBits (24*m) w⟩ ::
      parse m d (w >>> (24*m))

def make (rev : Bool) (m k d x : Nat) : Nat :=
  let q := buildRows m k d x
  let zs := q.2.map (prep rev m)
  if q.1 && zs.all (canStore m) then consBits 1 1 (emit m zs) else 0

def readRows (m d z : Nat) : List Ready := parse m d (z >>> 1)

structure Cache (n : Nat) where
  val : Nat
  eq : val = n

def fromSum {n v : Nat} (h : Nat.succ v = 1+n) : Cache n :=
  ⟨v,by omega⟩

end OrderTriple.Witness.Packed

/-
Tabulation of rational cubic majorants and logarithmic upper bounds.
-/
namespace OrderTriple.Witness

def allN (test : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => test n && allN test n

def denArch : Nat := 16777216
def bdArch (s : Nat) : Nat :=
  (18054884884532616788458055551161053023342326332398267291514389259447141631275580650757648489990771136564521903603200925273777779197721302480283358336397198331031207158488837713088096000815602819084817988734128277859145166823426927691623535607751557791676797806436755019033267412662411470214303447436107578488818574031363468627931879196060038933558845176495683210838016 >>> (25*s)) % 33554432
def zArch (s : Nat) : Nat :=
  (129269559029539995212952079110962102520222850629282221196937884254973747547647138497886644394461478315285643301128285005472127466604463545109104999084114245275280995369853876222224886677623977195995431345004737811554171243101571069556575071420019076007849200406344063262514941566045340477202208470439815021142361307314289670985378460665641938563443967345474410788388301846531318743041 >>> (26*s)) % 67108864
def costArch (s : Nat) : Nat :=
  (51921655130365178877880520724975687081101513273198763177352556770424116862176538291742967311832751083401945476361405531102986764399850174597087900008889797784075781786677191360327559558285397806650605462329726773129997237451206819890001 >>> (16*s)) % 65536
def maxArch (s : Nat) : Nat :=
  (246007249889455901197251490910205404013020340139158140865981396216767952628085029505640912115889513654863907161233203681548087339983804481541990736645984410042231357265229451922951519011632933971992391276800261775171202713844246491802623560554420485214076925856 >>> (18*s)) % 262144
def powArch (x n : Nat) := x^n

def testArchRow (s b z m k g : Nat) : Bool :=
  0 < b && b ≤ z && m^12 ≤ b^12*2^s &&
    3*b^2*z + 4*m^3 < z^3 + 2*b^3 &&
    powArch z 50000 ≤ 2^k*powArch m 50000 &&
    (if s == 0 then g == 260000 else
      b < m && powArch m 12000 ≤ 2^g*powArch (m^3-b^3) 4000)

def testArch (s : Nat) := testArchRow s (bdArch s) (zArch s) denArch (costArch s) (maxArch s)

theorem arch_tabulated : allN testArch 49 = true := by decide +kernel

end OrderTriple.Witness

/-

Exact fourth-root ceilings of powers of two.
-/
namespace OrderTriple.Witness

def quarter (r : Nat) :=
  if r == 0 then 36893488147419103231
  else if r == 1 then 43873998602179356093
  else if r == 2 then 52175271301331128849
  else 62047203858740259792
def endpoint (i : Nat) := (quarter (i % 4) >>> (65-i/4)) + 1
def testEndpoint (i : Nat) : Bool :=
  (endpoint i-1)^4 < 2^i && 2^i ≤ (endpoint i)^4

theorem endpoint_tabulated : allN testEndpoint 261 = true := by decide +kernel

end OrderTriple.Witness

namespace OrderTriple.Witness.Packed

def dTape (w n : Nat) : Nat → (Nat → Nat) → Nat
  | 0,p => rep w n * p 0
  | k+1,p =>
    ((p n <<< (w*n)) - p 0 - (dTape w n k (fun i => p (i+1) - p i) <<< w)) /
      ((1 <<< w) - 1)

def seqP (w n k r : Nat) := dTape w n k (fun i => (r+6*i)^k)

def record (c p : Nat) := c+p*2^72

def sheetOK (l h r n k C : Nat) : Bool :=
  let c := clip l 72 C
  let t := (r+6*(n-1))^k
  let W := 96*l
  0 < l && h ≤ 72 && 2^h * t ≤ 2^72 &&
    clip l h C == c && C >>> W == 0 && (C ^^^ c) >>> W == 0 && (c*t) >>> W == 0

def sheet (l r n k C : Nat) :=
  let c := clip l 72 C
  let W := 96*l
  seqP W n k r * c ^^^ rep W n * (C ^^^ c)

def count96 (p : Nat) := headBits 24 p - 1

def unpack (p : Nat) := p >>> 24

def crate (n x : Nat) :=
  if n+1 < 2^24 && x >>> (96*n) == 0 then consBits 24 (n+1) x else 0

def glue (p q : Nat) :=
  if p == 0 || q == 0 then 0
  else crate (count96 p+count96 q) (unpack p ^^^ (unpack q <<< (96*count96 p)))

def sublist (x i n : Nat) := (x >>> (96*i)) % (1 <<< (96*n))

def guards (n : Nat) := rep 96 n * 2^95

def orderOK (n x : Nat) : Bool :=
  let t := guards n
  let y := clip n 95 (x <<< 96)
  clip n 95 x == x && ((t + x - y) &&& t == t)

def validate (n x : Nat) := if orderOK n x then crate n x else 0

def arrange (k p : Nat) :=
  if p == 0 then 0 else validate (1 <<< k) (network 96 k (unpack p))

def at96 (p i : Nat) := headBits 96 (p >>> (24+96*i))

def window (p L H l h : Nat) :=
  if p != 0 && l ≤ h && h ≤ count96 p &&
      (l == 0 || at96 p (l-1) < L) &&
      (h == count96 p || H ≤ at96 p h)
  then crate (h-l) (sublist (unpack p) l (h-l))
  else 0

def clearCost (p : Nat) :=
  if p == 0 then 0 else crate (count96 p) (clip (count96 p) 66 (unpack p))

def crossed (n y e : Nat) :=
  ((y + rep 96 n * (2^95 - endpoint e*2^23)) >>> 95) &&& rep 96 n

def tally (n y e : Nat) : Nat → Nat
  | 0 => rep 96 n * e
  | k+1 => tally n y e k + crossed n y (e+k+1)

def labelBands (n e d x : Nat) :=
  let y := clip n 72 x * 2^23
  clip n 85 x + tally n y e d * 2^85

def entry (c p j : Nat) := record c (p + 8192*j)

end OrderTriple.Witness.Packed

namespace OrderTriple.Witness
open Packed

def orderBit : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,x =>
    let b := 1 <<< k
    let y := x >>> b
    if y == 0 then orderBit k x else b + orderBit k y

def scaleLog (u : Nat) := orderBit 10 (u^16)

def band (u : Nat) := orderBit 9 (u^4)

def fee3 (a : Nat) := 720*a + 897*(a-3)

def fee4 (a : Nat) := 2475*(a-4)

def credit3 (b : Nat) := if 3 ≤ b then if b=3 then 13400 else 1200 else 0

def cut (x : Nat) := min 8191 (x*1024/16000000000)

def price3 (a b y z : Nat) := cut (160000*fee3 a + 253584*fee3 b +
  10000*(2880*scaleLog y+5230*scaleLog z))

def price4 (a b y z w : Nat) := cut (160000*fee4 a + 253584*(fee4 b + credit3 b) +
  10000*(4460*scaleLog y+8150*scaleLog z+11470*scaleLog w))

def prime6 (i : Nat) := 3*i+1+i % 2

def logStart (k : Nat) := (3277917647010681398066592409343724689350514154342196024992123644892177865723493884025614834745571915874314906165524865204140290068369844268724563370077227169798009418065036796397932388531885974929362176044601257431203786061866663297998388674851010776751115740957673300598165713695890721580971349033992883506114957421277470489682089734216137515903644656439734593546448632442135423778648685743845343346472647150056645291514112059518965646897330462646652036916644081861417536221016310820195571959921710172827769380707019687269287060159678150871031613909892586892914963771454071976326618515963292859634973823282425592235156870699193777280640504677074430636290191516025249797139093077721172416926568220932904051746750239083960465648124925943982091229942260697150280114040544976871601935157552636940703921883718814441867562599109352788478697519705559427780753852802102054981626969545120205443356053264977807422605554884767860256287584567404924258352407279054117058622300615830676678935097450773758043967899167786169878716933605029417233003152729506162758270994595580503569708386612682721520317129705443904520731559898976349789406464221130677688558813320227916038772796582985416567393544282582086548867100559259558327272505667343527370062817027254813839229422794175638338556675749749975647653003264 >>> (16*k)) % 65536

def logCheck (k : Nat) : Bool :=
  let a := logStart k
  let b := logStart (k+1)
  a ≤ b && (a == b || (2^k ≤ (prime6 a)^16 && (prime6 (b-1))^16 < 2^(k+1)))

def logTab : Nat → Nat
  | 0 => 0
  | k+1 =>
    let a := logStart k
    logTab k ^^^ ((Packed.rep 9 (logStart (k+1)-a)*k) <<< (9*a))

def logAt (t i : Nat) := (t >>> (9*i)) % 512

set_option maxRecDepth 8192 in
def digitLog : Packed.Cache (logTab 267) :=
  Packed.fromSum (Eq.refl (1+logTab 267))

def caseExp (r : Nat) := if r=1 ∨ r=2 then 3 else 4

def caseBits (r : Nat) := if r=2 ∨ r=4 then 57 else 65

def aMin (r : Nat) := if r=2 ∨ r=3 then 3 else if r=4 then 4 else 0

def aEnd (r : Nat) := if r=2 ∨ r=4 then 57 else if r=3 then 4 else 1

def bVal (b : Nat) := if b=0 then 0 else b+2

structure Coord where
  a : Nat
  b : Nat
  w : Nat
  z : Nat
  y : Nat

def key (s : Coord) :=
  (((s.a*64+s.b)*1024+s.w)*4096+s.z)*32768+s.y

def pre (r : Nat) (s : Coord) :=
  2^s.a * 3^bVal s.b * (prime6 s.w)^7 * (prime6 s.z)^(caseExp r+2)

def coeff (r : Nat) (s : Coord) := pre r s * (prime6 s.y)^(caseExp r+1)

def priceOf (r : Nat) (s : Coord) :=
  if caseExp r = 3 then price3 s.a (bVal s.b) (prime6 s.y) (prime6 s.z)
  else price4 s.a (bVal s.b) (prime6 s.y) (prime6 s.z) (prime6 s.w)

def sqPart (s : Coord) := prime6 s.y * prime6 s.z * prime6 s.w

def firstKey (r : Nat) := key ⟨aMin r,0,0,0,0⟩

def lastKey (r : Nat) := key ⟨aEnd r,0,0,0,0⟩

def goY (s : Coord) (n : Nat) : Coord := ⟨s.a,s.b,s.w,s.z,s.y+n⟩

def goZ (s : Coord) : Coord := ⟨s.a,s.b,s.w,s.z+1,0⟩

def goW (s : Coord) : Coord := ⟨s.a,s.b,s.w+1,0,0⟩

def goB (s : Coord) : Coord := ⟨s.a,s.b+1,0,0,0⟩

def goA (s : Coord) : Coord := ⟨s.a+1,0,0,0,0⟩

def stepKey (r : Nat) (s : Coord) (n : Nat) : Nat :=
  if coeff r (goY s n) < 2^caseBits r then key (goY s n)
  else if coeff r (goZ s) < 2^caseBits r then key (goZ s)
  else if caseExp r = 4 ∧ coeff r (goW s) < 2^caseBits r then key (goW s)
  else if coeff r (goB s) < 2^caseBits r then key (goB s)
  else key (goA s)

def fits (s : Coord) (n : Nat) : Bool :=
  s.b < 64 && s.w < 1024 && s.z < 4096 && s.y+n ≤ 32768

def cleanPart (m : Nat) : Bool := m % 25 != 0 && m % 49 != 0 && m % 121 != 0

def rowFee (r : Nat) (s : Coord) :=
  let Z := logAt digitLog.val s.z
  let b := bVal s.b
  if caseExp r = 3 then 160000*fee3 s.a + 253584*fee3 b + 52300000*Z
  else 160000*fee4 s.a + 253584*(fee4 b+credit3 b) +
    81500000*Z + 114700000*logAt digitLog.val s.w

def yFee (r : Nat) := if caseExp r = 3 then 28800000 else 44600000

def seedWord (C k m F S i : Nat) :=
  let y := prime6 i
  if cleanPart (y*m) then
    record (C*y^k) (cut (F+S*logAt digitLog.val i))
  else 0

def seeds (C k m F S y : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => consBits 96 (headBits 96 (seedWord C k m F S (y+n))) (seeds C k m F S y n)

def rowWords (r : Nat) (s : Coord) (n : Nat) :=
  seeds (pre r s) (caseExp r + 1) (prime6 s.z*prime6 s.w) (rowFee r s) (yFee r) s.y n

def item (r : Nat) (v : Coord) := record (coeff r v) (priceOf r v)

def lineAt (data i : Nat) := (data >>> (64*i)) % (1 <<< 64)

def placeAt (data i : Nat) : Coord :=
  let t := (lineAt data i) >>> 9
  ⟨t >>> 43,(t >>> 37) % 64,(t >>> 27) % 1024,(t >>> 15) % 4096,t % 32768⟩

def startAt (data i : Nat) := key (placeAt data i)

def ledgerLine (r data i : Nat) :=
  let s := placeAt data i
  let n := lineAt data i % 512
  if fits s n && startAt data (i+1) ≤ stepKey r s n then
    crate n (rowWords r s n)
  else 0

def ledger (r data i : Nat) : Nat → Nat
  | 0 => ledgerLine r data i
  | k+1 => glue (ledger r data i k) (ledger r data (i+(1 <<< k)) k)

def checkLedger (r lo hi data k : Nat) :=
  if startAt data 0 ≤ lo && hi ≤ startAt data (1 <<< k)
  then ledger r data 0 k else 0

def shelve (k e d x : Nat) :=
  if x == 0 then 0 else
    arrange k (crate (count96 x) (labelBands (count96 x) e d (unpack x)))

end OrderTriple.Witness

/-

Verified finite lists.
-/
namespace OrderTriple.Witness
open Packed

def gather (L H : Nat) : List Nat → Nat → Nat
  | [],_ => 1
  | p::ps,u =>
    let l := u % 1048576
    let h := (u >>> 20) % 1048576
    glue (window p L H l h) (gather L H ps (u >>> 40))

def edge (i : Nat) := 2^85*i

def collectStock (xs : List Nat) (l h u k : Nat) := arrange k (gather (edge l) (edge h) xs u)

def tileWidth (r : Nat) := if caseExp r = 3 then 1 else 2

def spanQ (r : Nat) := 4*tileWidth r

def startQ (r d : Nat) := spanQ r*d

def eraseBand (p : Nat) :=
  if p == 0 then 0 else crate (count96 p) (clip (count96 p) 85 (unpack p))

def bucket (xs : List Nat) (r d u k : Nat) :=
  arrange k (eraseBand (gather (max 1 (edge (startQ r d))) (edge (startQ r (d+1))) xs u))

end OrderTriple.Witness

/-

Verified finite lists.
-/
namespace OrderTriple.Witness
open Packed

def permit (r : Nat) :=
  if r = 1 then 96*97887 + 200000*260
  else if r = 2 then 96*85408 + 200000*228
  else 200000000

def ceilingCost (r f : Nat) := (permit r - 240216*f + 9374)/9375

def powerAt (r i : Nat) := (prime6 i)^caseExp r

def valueAt (r : Nat) (s : Coord) (i : Nat) := coeff r s * powerAt r i

def tileNo (r x : Nat) := band x / spanQ r

def diagonal (r : Nat) (s : Coord) (i : Nat) :=
  tileNo r (coeff r s) + tileNo r (powerAt r i)

def colNo (r : Nat) (s : Coord) (i : Nat) := 2*tileNo r (coeff r s) + i % 2

def progression (j i : Nat) := (if j % 2 = 0 then 1 else 5) + 6*i

def extentOK (r f j a b : Nat) : Bool :=
  let d := f-j/2
  (a == 0 || (progression j (a-1))^caseExp r < 2^(tileWidth r*d)) &&
    2^(tileWidth r*(d+1)) ≤ (progression j b)^caseExp r

def batchPrice (r f : Nat) := 2^72 * ceilingCost r (startQ r f)

def project (r f j a b x : Nat) :=
  let l := count96 x
  let k := caseExp r
  let y := progression j a
  if x != 0 && extentOK r f j a b then
    if l == 0 || b ≤ a then 1
    else if sheetOK l (tileWidth r*(j/2+1)) y (b-a) k (unpack x) then
      crate (l*(b-a)) (sheet l y (b-a) k (unpack x))
    else 0
  else 0

def panel (r f j t : Nat) (xs : List Nat) :=
  let p := xs[j/2]?.getD 0
  let x := window p 1 (batchPrice r f) (t % 65536) ((t >>> 16) % 65536)
  project r f j ((t >>> 32) % 1048576) ((t >>> 52) % 1048576) x

def bare (r : Nat) (s : Coord) (i : Nat) := record (valueAt r s i) (priceOf r s)

def columnSpan (r f j data : Nat) (xs : List Nat) : Nat → Nat
  | 0 => 1
  | n+1 =>
    let t := (data >>> (72*n)) % (1 <<< 72)
    glue (panel r f (j+n) t xs) (columnSpan r f j data xs n)

def polish (r f k x : Nat) :=
  let e := startQ r f
  let d := min (4*caseBits r) (startQ r (f+2)) - e
  if k == 0 then
    if x == 0 then 0 else validate (count96 x) (labelBands (count96 x) e d (unpack x))
  else shelve k e d x

def covered (r : Nat) (v : Coord) (i : Nat) :=
  entry (valueAt r v i) (priceOf r v) (Witness.band (valueAt r v i))

end OrderTriple.Witness

/-

Verified finite lists.
-/
namespace OrderTriple.Witness
open Packed

def adjacent (r i : Nat) (bs : List (List Nat)) :=
  let j := i / spanQ r
  bs[j]?.getD [] ++ if j = 0 then [] else bs[j-1]?.getD []

def flattenBand (r i u k : Nat) (bs : List (List Nat)) :=
  let x := gather (edge i) (edge (i+1)) (adjacent r i bs) u
  let y := arrange k (eraseBand x)
  let m := 1 <<< k
  window y 1 (2^85) (m-count96 x) m

end OrderTriple.Witness

/-

Checked interval and row predicates.
-/
namespace OrderTriple.Witness
open Packed

def regime (q r : Nat) := max q r

def bits (g : Nat) := if g = 3 then 65 else 57

def cap (g : Nat) := 4*bits g

def allowance (g : Nat) (sum : Bool) :=
  if g = 3 then (if sum then 97887 else 97483) else (if sum then 85408 else 85004)

def loadX (e p : Nat) := 40216*e + 9375*p

def grace (g : Nat) (sum : Bool) := 96*allowance g sum

def shiftX (g e p : Nat) := (loadX e p - grace g false)/200000

def twoKind (a : Nat) := min 4 a

def markKind (a : Nat) := if a = 0 then 0 else 1

def needKind (g : Nat) := if g = 0 then 1 else 0

def charge (g q : Nat) :=
  if g = 0 then 30769 else if q = 0 then 30810 else if g = 3 then 23830 else 30650

def sector (E h i : Nat) := min 48 (max h (i-E))

def delta (s i j : Nat) := min (maxArch s) (1000*(i+1-j))

def owed (g q i p : Nat) := 400000000*p + 4096000*(charge g q+161*i)

def offerD (k d w : Nat) := 1024*(4000*(k+16916)+w*d)

def markedCase (g : Nat) := if g = 0 then 2 else 1

structure Pattern where
  q : Nat
  r : Nat
  sum : Bool

def Pattern.g (k : Pattern) := regime k.q k.r

def Pattern.size (k : Pattern) := cap k.g

def Pattern.first (k : Pattern) := markedCase k.g

def cutU (M i : Nat) := (M >>> (64*i)) % 65536

def cutV (M i : Nat) := (M >>> (64*i+16)) % 65536

def sizeU (M i : Nat) := (M >>> (64*i+32)) % 65536

def sizeV (M i : Nat) := (M >>> (64*i+48)) % 65536

def columnU (M : Nat) := M &&& (rep 64 260 * 65535)

def slopeIdx := indices 64 260

def blanket (l h b : Nat) := (rep 64 (h-l) * b) <<< (64*l)

def covers (l h b x : Nat) : Bool :=
  let mask := blanket l h b
  (x &&& mask) == mask

def cash (M g q i : Nat) :=
  rep 64 260 * (2^63+4096000*(charge g q+161*i)) + columnU M*400000000

def cashLinear (M g q i : Nat) := cash M g q i + columnU slopeIdx * 12491776000

def canPay (M g q s i l h : Nat) :=
  let k := costArch s
  let capCost := rep 64 260 * offerD k (maxArch s) 12199
  let lineCost := rep 64 260 * offerD k (1000*(i+1)) 12199
  covers l h (2^63) ((cash M g q i - capCost) ||| (cashLinear M g q i - lineCost))

structure Zone where
  e : Nat
  E : Nat
  L : Nat
  H : Nat
  jl : Nat
  jh : Nat

def hurdle (k : Pattern) (z : Zone) := shiftX k.g z.e z.L

def vStart (k : Pattern) (z : Zone) :=
  if k.sum then z.e-4 else z.e + hurdle k z

def vEnd (k : Pattern) (z : Zone) :=
  if k.sum then z.E else k.size

def beyond (k : Pattern) (z : Zone) : Bool :=
  if k.sum then grace k.g true ≤ loadX z.e z.L
  else k.size ≤ z.e + hurdle k z

def lowGuard (k : Pattern) (z : Zone) (i l : Nat) : Bool :=
  l ≤ z.jl || (l ≤ 260 &&
    (if k.sum then endpoint l + endpoint i.succ < endpoint z.e+2
    else endpoint z.E + endpoint l < endpoint i+2 ||
      1000*l+maxArch (sector z.E (hurdle k z) i) ≤ 1000*i))

def unaffordable (k : Pattern) (s i j : Nat) : Bool :=
  let d := delta s i j
  let c := costArch s
  offerD c d 12199 ≤ owed k.g k.q i 0 || offerD c d 5112 ≤ owed k.g k.r i 0

def highGuard (k : Pattern) (z : Zone) (i h : Nat) : Bool :=
  z.jh ≤ h || i < h ||
    (if k.sum then endpoint z.E ≤ endpoint h + endpoint i
    else endpoint i.succ ≤ endpoint z.e+endpoint h ||
      unaffordable k (sector z.E (hurdle k z) i) i h)

def feesOK (k : Pattern) (z : Zone) (M i l h : Nat) : Bool :=
  if k.sum then 8192 ≤ cutV M i && covers l h 8192 (columnU M)
  else
    let s := sector z.E (hurdle k z) i
    offerD (costArch s) (delta s i l) 5112 ≤ owed k.g k.r i (cutV M i) &&
      canPay M k.g k.q s i l h

def testBand (k : Pattern) (z : Zone) (M i l h : Nat) : Bool :=
  lowGuard k z i l && highGuard k z i h && (h ≤ l || feesOK k z M i l h)

def readBand (k : Pattern) (z : Zone) (M R d : Nat) : Bool :=
  let r := R >>> (18*d)
  testBand k z M (vStart k z + d) (r % 512) ((r >>> 9) % 512)

def profileOK (k : Pattern) (z : Zone) (M R : Nat) : Bool :=
  z.E ≤ 260 && allN (readBand k z M R) (vEnd k z - vStart k z)

def unitCut (v : Bool) (M j : Nat) := if v then cutV M j else cutU M j

def unitSize (v : Bool) (M j : Nat) := if v then sizeV M j else sizeU M j

def includeShelf (v : Bool) (M j p x : Nat) :=
  let c := unitCut v M j
  if c == 0 then x else glue x (window p 0 (2^72*c) 0 (unitSize v M j))

def pool (v : Bool) (M : Nat) : List Nat → Nat → Nat → Nat
  | [], _, x => x
  | p::ps, j, x => pool v M ps (j+1) (includeShelf v M j p x)

def fetch (v : Bool) (M : Nat) (xs : List Nat) := clearCost (pool v M xs 0 1)

def line (i p : Nat) := edge i + 2^72*p

def takeT (r L H : Nat) (bs : List (List Nat)) : Nat → Nat → List Nat → Nat
  | 0, _, _ => 1
  | n+1, i, hs =>
    let x := gather (line i L) (line i H) (adjacent r i bs) (hs.headD 0)
    glue x (takeT r L H bs n (i+1) hs.tail)

def markedList (r e E L H : Nat) (bs : List (List Nat)) (hs : List Nat) :=
  clearCost (takeT r L H bs (E-e) e hs)

def makeCrate (rev : Bool) (m k d p : Nat) :=
  if p == 0 then 0 else make rev m k d (unpack p)

structure Bundle where
  m : Nat
  dt : Nat
  du : Nat
  dv : Nat
  T : Nat
  U : Nat
  V : Nat

def schedule (sum : Bool) (w : Bundle) :=
  let ts := readRows w.m w.dt w.T
  let us := readRows w.m w.du w.U
  let vs := readRows w.m w.dv w.V
  if sum then jobs us vs ts else jobs ts us vs

def checkBundle (w : Bundle) (sum : Bool) (limit : Nat) : Bool :=
  0 < w.m && w.m < 2^24 && w.T != 0 && w.U != 0 && w.V != 0 &&
    work w.m (schedule sum w) ≤ limit

def patrol (k : Pattern) (z : Zone) (M R : Nat) (w : Bundle) (limit : Nat) : Bool :=
  profileOK k z M R && checkBundle w k.sum limit

end OrderTriple.Witness
