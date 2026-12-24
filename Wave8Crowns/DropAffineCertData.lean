/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

Exact integer DP1 (piecewise-linear curvature-sound) sub-eigenvector certificate
for the strict drop_w = 1/8 affine Behrend operator (M09 / Tao 4c).

  Grid resolution : K = 320 (L: 179 knots, H: 274 knots, total 453 knots)
                    530x smaller than [Cir2026]'s 240,000-bin DP0 grid.
  Auxiliary grid  : K_aux = 640 (exact trapezoidal + hyperbolic tangent curvature bounds).
  Certified rate  : lambda_cert = 5605769 / 10000000 = 0.5605769
                    => C_2 = sqrt(8 * log_2(1 / lambda_cert)) < 2.584595* < 2.58461356* ([Cir2026]).
  Verification    : 100% pure-kernel Lean 4 (`decide`), ZERO `native_decide`, ZERO Mathlib.
-/

namespace Wave8Crowns.DropAffineCert

/-- Lightweight reduced rational for fast pure-kernel reduction (`den > 0` invariant). -/
structure RRat where
  num : Int
  den : Nat
  deriving Repr, DecidableEq

namespace RRat

def norm (n : Int) (d : Nat) : RRat :=
  if n == 0 || d == 0 then ⟨0, 1⟩
  else
    let g := Nat.gcd n.natAbs d
    if g > 1 then ⟨n / (g : Int), d / g⟩ else ⟨n, d⟩

def ofInt (z : Int) : RRat := ⟨z, 1⟩
def ofFrac (n : Int) (d : Nat) : RRat := norm n d

def zero : RRat := ⟨0, 1⟩
def one : RRat := ⟨1, 1⟩
def neg (a : RRat) : RRat := ⟨-a.num, a.den⟩

def add (a b : RRat) : RRat :=
  norm (a.num * (b.den : Int) + b.num * (a.den : Int)) (a.den * b.den)

def sub (a b : RRat) : RRat :=
  norm (a.num * (b.den : Int) - b.num * (a.den : Int)) (a.den * b.den)

def mul (a b : RRat) : RRat :=
  norm (a.num * b.num) (a.den * b.den)

def inv (a : RRat) : RRat :=
  if a.num > 0 then norm (a.den : Int) a.num.toNat
  else if a.num < 0 then norm (-(a.den : Int)) (-a.num).toNat
  else zero

def div (a b : RRat) : RRat := mul a (inv b)

def ble (a b : RRat) : Bool := decide (a.num * (b.den : Int) ≤ b.num * (a.den : Int))
def blt (a b : RRat) : Bool := decide (a.num * (b.den : Int) < b.num * (a.den : Int))
def bmax (a b : RRat) : RRat := if ble a b then b else a
def bmin (a b : RRat) : RRat := if ble a b then a else b

def floorInt (a : RRat) : Int := Int.fdiv a.num (a.den : Int)
def ceilInt (a : RRat) : Int := -Int.fdiv (-a.num) (a.den : Int)

end RRat

/-- Complete binary tree for O(log n) kernel-native table lookup (depth <= 9!). -/
inductive ITree where
  | leaf (v : Int)
  | node (l r : ITree)

def ITree.get : Nat → ITree → Nat → Int
  | _, ITree.leaf v, _ => v
  | 0, ITree.node l _, _ => ITree.get 0 l 0
  | d + 1, ITree.node l r, idx =>
    let half := Nat.shiftLeft 1 d
    if idx < half then ITree.get d l idx
    else ITree.get d r (idx - half)

/-- Balanced divide-and-conquer boolean conjunction over `[lo, lo + len)` (recursion depth <= 10). -/
def allRange (f : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | _ + 1, _, 0 => true
  | _ + 1, lo, 1 => f lo
  | fuel + 1, lo, len =>
    let half := len / 2
    allRange f fuel lo half && allRange f fuel (lo + half) (len - half)

/-- Balanced divide-and-conquer integer summation over `[lo, lo + len)` (recursion depth <= 10). -/
def sumRange (f : Nat → Int) : Nat → Nat → Nat → Int
  | 0, _, _ => 0
  | _ + 1, _, 0 => 0
  | _ + 1, lo, 1 => f lo
  | fuel + 1, lo, len =>
    let half := len / 2
    sumRange f fuel lo half + sumRange f fuel (lo + half) (len - half)

abbrev K_grid : Nat := 320
abbrev K_aux_grid : Nat := 640
abbrev S_scale : Nat := 1000000000
abbrev i_bot : Int := -95
abbrev i_top : Int := 178
abbrev k_start : Nat := 25
abbrev nL_len : Nat := 179
abbrev nH_len : Nat := 274
abbrev dL : Nat := 8
abbrev dH : Nat := 9

def lam_cert : RRat := RRat.ofFrac 5605769 10000000
def sM : RRat := RRat.ofFrac 1484 1000
def c0 : RRat := RRat.ofFrac 13074 100000
def c1 : RRat := RRat.ofFrac 5353 100000
def u0 : RRat := RRat.ofFrac 17070 100000
def u1 : RRat := RRat.ofFrac 11629 10000
def a0 : RRat := RRat.ofFrac 13199 100000
def a1 : RRat := RRat.ofFrac 2317 100000
def q_quarter : RRat := ⟨1, 4⟩
def q_eighth  : RRat := ⟨1, 8⟩
def q_half    : RRat := ⟨1, 2⟩
def q_3q      : RRat := ⟨3, 4⟩
def h_step    : RRat := ⟨1, K_grid⟩
def inv_sM    : RRat := RRat.ofFrac 1000 1484

def skyVerts : List (RRat × RRat) :=
  [ (⟨1, 8⟩, RRat.ofFrac 2117 10000),
    (⟨11, 80⟩, RRat.ofFrac 2275 10000),
    (⟨3, 20⟩, RRat.ofFrac 2408 10000),
    (⟨4, 25⟩, ⟨1, 4⟩) ]

def F_int : Int := 1000000000
def G_int : Int := 560576950
def F_q : RRat := RRat.ofFrac F_int S_scale
def G_q : RRat := RRat.ofFrac G_int S_scale

def XL_tree : ITree :=
  ITree.node
  (ITree.node
    (ITree.node
      (ITree.node
        (ITree.node
          (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (2497324))) (ITree.node (ITree.leaf (5116700)) (ITree.leaf (7859947)))) (ITree.node (ITree.node (ITree.leaf (10728850)) (ITree.leaf (13725047))) (ITree.node (ITree.leaf (16850098)) (ITree.leaf (20105483)))))
          (ITree.node (ITree.node (ITree.node (ITree.leaf (23492565)) (ITree.leaf (27012672))) (ITree.node (ITree.leaf (30667002)) (ITree.leaf (34456726)))) (ITree.node (ITree.node (ITree.leaf (38382914)) (ITree.leaf (42446588))) (ITree.node (ITree.leaf (46648709)) (ITree.leaf (50990166))))))
        (ITree.node
          (ITree.node (ITree.node (ITree.node (ITree.leaf (55471826)) (ITree.leaf (60094478))) (ITree.node (ITree.leaf (64858898)) (ITree.leaf (69765795)))) (ITree.node (ITree.node (ITree.leaf (74815861)) (ITree.leaf (80009746))) (ITree.node (ITree.leaf (85348066)) (ITree.leaf (90831425)))))
          (ITree.node (ITree.node (ITree.node (ITree.leaf (96460379)) (ITree.leaf (102217067))) (ITree.node (ITree.leaf (108138834)) (ITree.leaf (114207075)))) (ITree.node (ITree.node (ITree.leaf (120413824)) (ITree.leaf (126750833))) (ITree.node (ITree.leaf (133217075)) (ITree.leaf (139809460)))))))
      (ITree.node
        (ITree.node
          (ITree.node (ITree.node (ITree.node (ITree.leaf (146525659)) (ITree.leaf (153362437))) (ITree.node (ITree.leaf (160317408)) (ITree.leaf (167387185)))) (ITree.node (ITree.node (ITree.leaf (174569110)) (ITree.leaf (181860426))) (ITree.node (ITree.leaf (189257667)) (ITree.leaf (196758260)))))
          (ITree.node (ITree.node (ITree.node (ITree.leaf (204358661)) (ITree.leaf (212056277))) (ITree.node (ITree.leaf (219847463)) (ITree.leaf (227729368)))) (ITree.node (ITree.node (ITree.leaf (235699064)) (ITree.leaf (243752879))) (ITree.node (ITree.leaf (251888103)) (ITree.leaf (260101021))))))
        (ITree.node
          (ITree.node (ITree.node (ITree.node (ITree.leaf (268388935)) (ITree.leaf (276748209))) (ITree.node (ITree.leaf (285176256)) (ITree.leaf (293670484)))) (ITree.node (ITree.node (ITree.leaf (302227737)) (ITree.leaf (310845808))) (ITree.node (ITree.leaf (319521750)) (ITree.leaf (328253528)))))
          (ITree.node (ITree.node (ITree.node (ITree.leaf (337038380)) (ITree.leaf (345874277))) (ITree.node (ITree.leaf (354759220)) (ITree.leaf (363690807)))) (ITree.node (ITree.node (ITree.leaf (372667399)) (ITree.leaf (381686826))) (ITree.node (ITree.leaf (390747627)) (ITree.leaf (399847848))))))))
    (ITree.node
      (ITree.node
        (ITree.node
          (ITree.node (ITree.node (ITree.node (ITree.leaf (408986085)) (ITree.leaf (418160977))) (ITree.node (ITree.leaf (427370900)) (ITree.leaf (436614765)))) (ITree.node (ITree.node (ITree.leaf (445891140)) (ITree.leaf (455199066))) (ITree.node (ITree.leaf (464537267)) (ITree.leaf (473904823)))))
          (ITree.node (ITree.node (ITree.node (ITree.leaf (483300848)) (ITree.leaf (492724283))) (ITree.node (ITree.leaf (502174417)) (ITree.leaf (511650309)))) (ITree.node (ITree.node (ITree.leaf (521151325)) (ITree.leaf (530676614))) (ITree.node (ITree.leaf (540225554)) (ITree.leaf (549797542))))))
        (ITree.node
          (ITree.node (ITree.node (ITree.node (ITree.leaf (559391848)) (ITree.leaf (568131475))) (ITree.node (ITree.leaf (576752272)) (ITree.leaf (585254886)))) (ITree.node (ITree.node (ITree.leaf (593637295)) (ITree.leaf (601897503))) (ITree.node (ITree.leaf (610033692)) (ITree.leaf (618044076)))))
          (ITree.node (ITree.node (ITree.node (ITree.leaf (625927022)) (ITree.leaf (633680966))) (ITree.node (ITree.leaf (641304431)) (ITree.leaf (648796053)))) (ITree.node (ITree.node (ITree.leaf (656154507)) (ITree.leaf (663378593))) (ITree.node (ITree.leaf (670467141)) (ITree.leaf (677419083)))))))
      (ITree.node
        (ITree.node
          (ITree.node (ITree.node (ITree.node (ITree.leaf (684233396)) (ITree.leaf (690909120))) (ITree.node (ITree.leaf (697445365)) (ITree.leaf (703841266)))) (ITree.node (ITree.node (ITree.leaf (710096034)) (ITree.leaf (716208896))) (ITree.node (ITree.leaf (722179141)) (ITree.leaf (728006079)))))
          (ITree.node (ITree.node (ITree.node (ITree.leaf (733689060)) (ITree.leaf (739227466))) (ITree.node (ITree.leaf (744620697)) (ITree.leaf (749868195)))) (ITree.node (ITree.node (ITree.leaf (754969406)) (ITree.leaf (759923817))) (ITree.node (ITree.leaf (764731643)) (ITree.leaf (769402534))))))
        (ITree.node
          (ITree.node (ITree.node (ITree.node (ITree.leaf (773941634)) (ITree.leaf (778351614))) (ITree.node (ITree.leaf (782635109)) (ITree.leaf (786794921)))) (ITree.node (ITree.node (ITree.leaf (790833800)) (ITree.leaf (794754626))) (ITree.node (ITree.leaf (798560284)) (ITree.leaf (802253685)))))
          (ITree.node (ITree.node (ITree.node (ITree.leaf (805837843)) (ITree.leaf (809315708))) (ITree.node (ITree.leaf (812690377)) (ITree.leaf (815964862)))) (ITree.node (ITree.node (ITree.leaf (819142293)) (ITree.leaf (822225774))) (ITree.node (ITree.leaf (825218427)) (ITree.leaf (828123455)))))))))
  (ITree.node
    (ITree.node
      (ITree.node
        (ITree.node
          (ITree.node (ITree.node (ITree.node (ITree.leaf (830943980)) (ITree.leaf (833683265))) (ITree.node (ITree.leaf (836344466)) (ITree.leaf (838930845)))) (ITree.node (ITree.node (ITree.leaf (841445448)) (ITree.leaf (843891157))) (ITree.node (ITree.leaf (846270808)) (ITree.leaf (848587066)))))
          (ITree.node (ITree.node (ITree.node (ITree.leaf (850842613)) (ITree.leaf (853039936))) (ITree.node (ITree.leaf (855181514)) (ITree.leaf (857269681)))) (ITree.node (ITree.node (ITree.leaf (859306684)) (ITree.leaf (861294704))) (ITree.node (ITree.leaf (863235765)) (ITree.leaf (865131868))))))
        (ITree.node
          (ITree.node (ITree.node (ITree.node (ITree.leaf (866984838)) (ITree.leaf (868796461))) (ITree.node (ITree.leaf (870568381)) (ITree.leaf (872302162)))) (ITree.node (ITree.node (ITree.leaf (873999290)) (ITree.leaf (875661129))) (ITree.node (ITree.leaf (877289012)) (ITree.leaf (878884143)))))
          (ITree.node (ITree.node (ITree.node (ITree.leaf (880447696)) (ITree.leaf (881980745))) (ITree.node (ITree.leaf (883484312)) (ITree.leaf (884959367)))) (ITree.node (ITree.node (ITree.leaf (886406802)) (ITree.leaf (887827486))) (ITree.node (ITree.leaf (889222211)) (ITree.leaf (890591754)))))))
      (ITree.node
        (ITree.node
          (ITree.node (ITree.node (ITree.node (ITree.leaf (891936832)) (ITree.leaf (891936832))) (ITree.node (ITree.leaf (891936832)) (ITree.leaf (891936832)))) (ITree.node (ITree.node (ITree.leaf (891936832)) (ITree.leaf (891936832))) (ITree.node (ITree.leaf (891936832)) (ITree.leaf (891936832)))))
          (ITree.node (ITree.node (ITree.node (ITree.leaf (891936832)) (ITree.leaf (891936832))) (ITree.node (ITree.leaf (891936832)) (ITree.leaf (891936832)))) (ITree.node (ITree.node (ITree.leaf (891936832)) (ITree.leaf (891936832))) (ITree.node (ITree.leaf (891936832)) (ITree.leaf (891936832))))))
        (ITree.node
          (ITree.node (ITree.node (ITree.node (ITree.leaf (891936832)) (ITree.leaf (891936832))) (ITree.node (ITree.leaf (891936832)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))
          (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0))))))))
    (ITree.node
      (ITree.node
        (ITree.node
          (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))
          (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0))))))
        (ITree.node
          (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))
          (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))))
      (ITree.node
        (ITree.node
          (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))
          (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0))))))
        (ITree.node
          (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))
          (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))))))

def XH_tree : ITree :=
  ITree.node
  (ITree.node
    (ITree.node
      (ITree.node
        (ITree.node
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (983602667)) (ITree.leaf (983622284))) (ITree.node (ITree.leaf (983641761)) (ITree.leaf (983661098)))) (ITree.node (ITree.node (ITree.leaf (983680295)) (ITree.leaf (983699352))) (ITree.node (ITree.leaf (983718269)) (ITree.leaf (983737046)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (983755683)) (ITree.leaf (983774179))) (ITree.node (ITree.leaf (983792536)) (ITree.leaf (983810752)))) (ITree.node (ITree.node (ITree.leaf (983828829)) (ITree.leaf (983846765))) (ITree.node (ITree.leaf (983864560)) (ITree.leaf (983882216))))))
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (983899731)) (ITree.leaf (983917105))) (ITree.node (ITree.leaf (983934339)) (ITree.leaf (983951434)))) (ITree.node (ITree.node (ITree.leaf (983968389)) (ITree.leaf (983985205))) (ITree.node (ITree.leaf (984001881)) (ITree.leaf (984018417)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (984034814)) (ITree.leaf (984051071))) (ITree.node (ITree.leaf (984067189)) (ITree.leaf (984083167)))) (ITree.node (ITree.node (ITree.leaf (984099006)) (ITree.leaf (984114705))) (ITree.node (ITree.leaf (984130264)) (ITree.leaf (984145684)))))))
        (ITree.node
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (984160964)) (ITree.leaf (984176104))) (ITree.node (ITree.leaf (984191104)) (ITree.leaf (984205965)))) (ITree.node (ITree.node (ITree.leaf (984220685)) (ITree.leaf (984235266))) (ITree.node (ITree.leaf (984249709)) (ITree.leaf (984264012)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (984278176)) (ITree.leaf (984292201))) (ITree.node (ITree.leaf (984306087)) (ITree.leaf (984319834)))) (ITree.node (ITree.node (ITree.leaf (984333442)) (ITree.leaf (984346911))) (ITree.node (ITree.leaf (984360241)) (ITree.leaf (984373432))))))
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (984386484)) (ITree.leaf (984399397))) (ITree.node (ITree.leaf (984412171)) (ITree.leaf (984424806)))) (ITree.node (ITree.node (ITree.leaf (984437301)) (ITree.leaf (984449657))) (ITree.node (ITree.leaf (984461874)) (ITree.leaf (984473951)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (984485890)) (ITree.leaf (984497691))) (ITree.node (ITree.leaf (984509353)) (ITree.leaf (984520876)))) (ITree.node (ITree.node (ITree.leaf (984532261)) (ITree.leaf (984543508))) (ITree.node (ITree.leaf (984554617)) (ITree.leaf (984565587))))))))
      (ITree.node
        (ITree.node
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (984576418)) (ITree.leaf (984587112))) (ITree.node (ITree.leaf (984597666)) (ITree.leaf (984608083)))) (ITree.node (ITree.node (ITree.leaf (984618361)) (ITree.leaf (984628500))) (ITree.node (ITree.leaf (984638501)) (ITree.leaf (984648363)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (984658086)) (ITree.leaf (984667671))) (ITree.node (ITree.leaf (984677117)) (ITree.leaf (984686425)))) (ITree.node (ITree.node (ITree.leaf (984695596)) (ITree.leaf (984704628))) (ITree.node (ITree.leaf (984713523)) (ITree.leaf (984722281))))))
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (984730900)) (ITree.leaf (984739382))) (ITree.node (ITree.leaf (984747726)) (ITree.leaf (984755932)))) (ITree.node (ITree.node (ITree.leaf (984764001)) (ITree.leaf (984771931))) (ITree.node (ITree.leaf (984779724)) (ITree.leaf (984787379)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (984794896)) (ITree.leaf (984802275))) (ITree.node (ITree.leaf (984809516)) (ITree.leaf (984816619)))) (ITree.node (ITree.node (ITree.leaf (984823584)) (ITree.leaf (984830412))) (ITree.node (ITree.leaf (984837102)) (ITree.leaf (984843655)))))))
        (ITree.node
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (983601409)) (ITree.leaf (982298000))) (ITree.node (ITree.leaf (980932519)) (ITree.leaf (979504072)))) (ITree.node (ITree.node (ITree.leaf (978011841)) (ITree.leaf (976455046))) (ITree.node (ITree.leaf (974832948)) (ITree.leaf (973144863)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (971390129)) (ITree.leaf (969568146))) (ITree.node (ITree.leaf (967678332)) (ITree.leaf (965720162)))) (ITree.node (ITree.node (ITree.leaf (963693126)) (ITree.leaf (961596744))) (ITree.node (ITree.leaf (959430570)) (ITree.leaf (957194172))))))
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (954887156)) (ITree.leaf (952509135))) (ITree.node (ITree.leaf (950059752)) (ITree.leaf (947538664)))) (ITree.node (ITree.node (ITree.leaf (944945544)) (ITree.leaf (942280085))) (ITree.node (ITree.leaf (939541984)) (ITree.leaf (936730964)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (933846748)) (ITree.leaf (930889077))) (ITree.node (ITree.leaf (927858048)) (ITree.leaf (924758464)))) (ITree.node (ITree.node (ITree.leaf (921592921)) (ITree.leaf (918362755))) (ITree.node (ITree.leaf (915069284)) (ITree.leaf (911713906)))))))))
    (ITree.node
      (ITree.node
        (ITree.node
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (908298000)) (ITree.leaf (904823002))) (ITree.node (ITree.leaf (901290356)) (ITree.leaf (897701517)))) (ITree.node (ITree.node (ITree.leaf (894057993)) (ITree.leaf (890361257))) (ITree.node (ITree.leaf (886612859)) (ITree.leaf (882814305)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (878967158)) (ITree.leaf (875072972))) (ITree.node (ITree.leaf (871133306)) (ITree.leaf (867149763)))) (ITree.node (ITree.node (ITree.leaf (863123902)) (ITree.leaf (859057356))) (ITree.node (ITree.leaf (854951704)) (ITree.leaf (850808575))))))
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (846629493)) (ITree.leaf (842415900))) (ITree.node (ITree.leaf (838169214)) (ITree.leaf (833890768)))) (ITree.node (ITree.node (ITree.leaf (829581903)) (ITree.leaf (825243864))) (ITree.node (ITree.leaf (820877888)) (ITree.leaf (816485145)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (812066758)) (ITree.leaf (807623817))) (ITree.node (ITree.leaf (803157335)) (ITree.leaf (798668313)))) (ITree.node (ITree.node (ITree.leaf (794157662)) (ITree.leaf (789626278))) (ITree.node (ITree.leaf (785074982)) (ITree.leaf (780504555)))))))
        (ITree.node
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (775915741)) (ITree.leaf (771309224))) (ITree.node (ITree.leaf (766685669)) (ITree.leaf (762045679)))) (ITree.node (ITree.node (ITree.leaf (757389840)) (ITree.leaf (752718691))) (ITree.node (ITree.leaf (748032743)) (ITree.leaf (743332479)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (738618347)) (ITree.leaf (733890782))) (ITree.node (ITree.leaf (729150179)) (ITree.leaf (724396928)))) (ITree.node (ITree.node (ITree.leaf (719631386)) (ITree.leaf (714853899))) (ITree.node (ITree.leaf (710064796)) (ITree.leaf (705264386))))))
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (699917233)) (ITree.leaf (694569892))) (ITree.node (ITree.leaf (689222362)) (ITree.leaf (683874648)))) (ITree.node (ITree.node (ITree.leaf (678526748)) (ITree.leaf (673178666))) (ITree.node (ITree.leaf (667830402)) (ITree.leaf (662481958)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (657133335)) (ITree.leaf (651784536))) (ITree.node (ITree.leaf (646435561)) (ITree.leaf (641086412)))) (ITree.node (ITree.node (ITree.leaf (635737091)) (ITree.leaf (630387599))) (ITree.node (ITree.leaf (625037937)) (ITree.leaf (619688108))))))))
      (ITree.node
        (ITree.node
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (614338113)) (ITree.leaf (608987953))) (ITree.node (ITree.leaf (603637629)) (ITree.leaf (598287145)))) (ITree.node (ITree.node (ITree.leaf (592936500)) (ITree.leaf (587585696))) (ITree.node (ITree.leaf (582234735)) (ITree.leaf (576883619)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (571532349)) (ITree.leaf (566180925))) (ITree.node (ITree.leaf (560829351)) (ITree.leaf (555477627)))) (ITree.node (ITree.node (ITree.leaf (550125755)) (ITree.leaf (544773736))) (ITree.node (ITree.leaf (539421573)) (ITree.leaf (534069265))))))
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (528716816)) (ITree.leaf (523364226))) (ITree.node (ITree.leaf (518011497)) (ITree.leaf (512658631)))) (ITree.node (ITree.node (ITree.leaf (507305628)) (ITree.leaf (501952492))) (ITree.node (ITree.leaf (496599222)) (ITree.leaf (491245821)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (485892290)) (ITree.leaf (480538631))) (ITree.node (ITree.leaf (475184845)) (ITree.leaf (469830933)))) (ITree.node (ITree.node (ITree.leaf (464476898)) (ITree.leaf (459122740))) (ITree.node (ITree.leaf (453768461)) (ITree.leaf (448414062)))))))
        (ITree.node
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (443059546)) (ITree.leaf (437704913))) (ITree.node (ITree.leaf (432350165)) (ITree.leaf (426995304)))) (ITree.node (ITree.node (ITree.leaf (421640330)) (ITree.leaf (416285247))) (ITree.node (ITree.leaf (410930054)) (ITree.leaf (405573568)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (400218427)) (ITree.leaf (394870160))) (ITree.node (ITree.leaf (389532054)) (ITree.leaf (384204688)))) (ITree.node (ITree.node (ITree.leaf (378888874)) (ITree.leaf (373585273))) (ITree.node (ITree.leaf (368294540)) (ITree.leaf (363017536))))))
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (357754881)) (ITree.leaf (352507449))) (ITree.node (ITree.leaf (347275881)) (ITree.leaf (342061063)))) (ITree.node (ITree.node (ITree.leaf (336863715)) (ITree.leaf (331684541))) (ITree.node (ITree.leaf (326524463)) (ITree.leaf (321384141)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (316264498)) (ITree.leaf (311166209))) (ITree.node (ITree.leaf (306090211)) (ITree.leaf (301037247)))) (ITree.node (ITree.node (ITree.leaf (296008013)) (ITree.leaf (291003356))) (ITree.node (ITree.leaf (286023864)) (ITree.leaf (281070319))))))))))
  (ITree.node
    (ITree.node
      (ITree.node
        (ITree.node
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (276143281)) (ITree.leaf (271243477))) (ITree.node (ITree.leaf (266371475)) (ITree.leaf (261527809)))) (ITree.node (ITree.node (ITree.leaf (256713139)) (ITree.leaf (251927917))) (ITree.node (ITree.leaf (247172736)) (ITree.leaf (242448016)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (237754287)) (ITree.leaf (233091926))) (ITree.node (ITree.leaf (228461410)) (ITree.leaf (223863096)))) (ITree.node (ITree.node (ITree.leaf (219297327)) (ITree.leaf (214764503))) (ITree.node (ITree.leaf (210264901)) (ITree.leaf (205798874))))))
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (201366668)) (ITree.leaf (196968615))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))))
        (ITree.node
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0))))))
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0))))))))
      (ITree.node
        (ITree.node
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0))))))
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))))
        (ITree.node
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0))))))
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))))))
    (ITree.node
      (ITree.node
        (ITree.node
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0))))))
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))))
        (ITree.node
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0))))))
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0))))))))
      (ITree.node
        (ITree.node
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0))))))
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))))
        (ITree.node
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0))))))
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0))))))))))

def prefL_tree : ITree :=
  ITree.node
  (ITree.node
    (ITree.node
      (ITree.node
        (ITree.node
          (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (2497324))) (ITree.node (ITree.leaf (10111348)) (ITree.leaf (23087995)))) (ITree.node (ITree.node (ITree.leaf (41676792)) (ITree.leaf (66130689))) (ITree.node (ITree.leaf (96705834)) (ITree.leaf (133661415)))))
          (ITree.node (ITree.node (ITree.node (ITree.leaf (177259463)) (ITree.leaf (227764700))) (ITree.node (ITree.leaf (285444374)) (ITree.leaf (350568102)))) (ITree.node (ITree.node (ITree.leaf (423407742)) (ITree.leaf (504237244))) (ITree.node (ITree.leaf (593332541)) (ITree.leaf (690971416))))))
        (ITree.node
          (ITree.node (ITree.node (ITree.node (ITree.leaf (797433408)) (ITree.leaf (912999712))) (ITree.node (ITree.leaf (1037953088)) (ITree.leaf (1172577781)))) (ITree.node (ITree.node (ITree.leaf (1317159437)) (ITree.leaf (1471985044))) (ITree.node (ITree.leaf (1637342856)) (ITree.leaf (1813522347)))))
          (ITree.node (ITree.node (ITree.node (ITree.leaf (2000814151)) (ITree.leaf (2199491597))) (ITree.node (ITree.leaf (2409847498)) (ITree.leaf (2632193407)))) (ITree.node (ITree.node (ITree.leaf (2866814306)) (ITree.leaf (3113978963))) (ITree.node (ITree.leaf (3373946871)) (ITree.leaf (3646973406)))))))
      (ITree.node
        (ITree.node
          (ITree.node (ITree.node (ITree.node (ITree.leaf (3933308525)) (ITree.leaf (4233196621))) (ITree.node (ITree.leaf (4546876466)) (ITree.leaf (4874581059)))) (ITree.node (ITree.node (ITree.leaf (5216537354)) (ITree.leaf (5572966890))) (ITree.node (ITree.leaf (5944084983)) (ITree.leaf (6330100910)))))
          (ITree.node (ITree.node (ITree.node (ITree.leaf (6731217831)) (ITree.leaf (7147632769))) (ITree.node (ITree.leaf (7579536509)) (ITree.leaf (8027113340)))) (ITree.node (ITree.node (ITree.leaf (8490541772)) (ITree.leaf (8969993715))) (ITree.node (ITree.leaf (9465634697)) (ITree.leaf (9977623821))))))
        (ITree.node
          (ITree.node (ITree.node (ITree.node (ITree.leaf (10506113777)) (ITree.leaf (11051250921))) (ITree.node (ITree.leaf (11613175386)) (ITree.leaf (12192022126)))) (ITree.node (ITree.node (ITree.leaf (12787920347)) (ITree.leaf (13400993892))) (ITree.node (ITree.leaf (14031361450)) (ITree.leaf (14679136728)))))
          (ITree.node (ITree.node (ITree.node (ITree.leaf (15344428636)) (ITree.leaf (16027341293))) (ITree.node (ITree.leaf (16727974790)) (ITree.leaf (17446424817)))) (ITree.node (ITree.node (ITree.leaf (18182783023)) (ITree.leaf (18937137248))) (ITree.node (ITree.leaf (19709571701)) (ITree.leaf (20500167176))))))))
    (ITree.node
      (ITree.node
        (ITree.node
          (ITree.node (ITree.node (ITree.node (ITree.leaf (21309001109)) (ITree.leaf (22136148171))) (ITree.node (ITree.leaf (22981680048)) (ITree.leaf (23845665713)))) (ITree.node (ITree.node (ITree.leaf (24728171618)) (ITree.leaf (25629261824))) (ITree.node (ITree.leaf (26548998157)) (ITree.leaf (27487440247)))))
          (ITree.node (ITree.node (ITree.node (ITree.leaf (28444645918)) (ITree.leaf (29420671049))) (ITree.node (ITree.leaf (30415569749)) (ITree.leaf (31429394475)))) (ITree.node (ITree.node (ITree.leaf (32462196109)) (ITree.leaf (33514024048))) (ITree.node (ITree.leaf (34584926216)) (ITree.leaf (35674949312))))))
        (ITree.node
          (ITree.node (ITree.node (ITree.node (ITree.leaf (36784138702)) (ITree.leaf (37911662025))) (ITree.node (ITree.leaf (39056545772)) (ITree.leaf (40218552930)))) (ITree.node (ITree.node (ITree.leaf (41397445111)) (ITree.leaf (42592979909))) (ITree.node (ITree.leaf (43804911104)) (ITree.leaf (45032988872)))))
          (ITree.node (ITree.node (ITree.node (ITree.leaf (46276959970)) (ITree.leaf (47536567958))) (ITree.node (ITree.leaf (48811553355)) (ITree.leaf (50101653839)))) (ITree.node (ITree.node (ITree.leaf (51406604399)) (ITree.leaf (52726137499))) (ITree.node (ITree.leaf (54059983233)) (ITree.leaf (55407869457)))))))
      (ITree.node
        (ITree.node
          (ITree.node (ITree.node (ITree.node (ITree.leaf (56769521936)) (ITree.leaf (58144664452))) (ITree.node (ITree.leaf (59533018937)) (ITree.leaf (60934305568)))) (ITree.node (ITree.node (ITree.leaf (62348242868)) (ITree.leaf (63774547798))) (ITree.node (ITree.leaf (65212935835)) (ITree.leaf (66663121055)))))
          (ITree.node (ITree.node (ITree.node (ITree.leaf (68124816194)) (ITree.leaf (69597732720))) (ITree.node (ITree.leaf (71081580883)) (ITree.leaf (72576069775)))) (ITree.node (ITree.node (ITree.leaf (74080907376)) (ITree.leaf (75595800599))) (ITree.node (ITree.leaf (77120456059)) (ITree.leaf (78654590236))))))
        (ITree.node
          (ITree.node (ITree.node (ITree.node (ITree.leaf (80197934404)) (ITree.leaf (81750227652))) (ITree.node (ITree.leaf (83311214375)) (ITree.leaf (84880644405)))) (ITree.node (ITree.node (ITree.leaf (86458273126)) (ITree.leaf (88043861552))) (ITree.node (ITree.leaf (89637176462)) (ITree.leaf (91237990431)))))
          (ITree.node (ITree.node (ITree.node (ITree.leaf (92846081959)) (ITree.leaf (94461235510))) (ITree.node (ITree.leaf (96083241595)) (ITree.leaf (97711896834)))) (ITree.node (ITree.node (ITree.leaf (99347003989)) (ITree.leaf (100988372056))) (ITree.node (ITree.leaf (102635816257)) (ITree.leaf (104289158139)))))))))
  (ITree.node
    (ITree.node
      (ITree.node
        (ITree.node
          (ITree.node (ITree.node (ITree.node (ITree.leaf (105948225574)) (ITree.leaf (107612852819))) (ITree.node (ITree.leaf (109282880550)) (ITree.leaf (110958155861)))) (ITree.node (ITree.node (ITree.leaf (112638532154)) (ITree.leaf (114323868759))) (ITree.node (ITree.leaf (116014030724)) (ITree.leaf (117708888598)))))
          (ITree.node (ITree.node (ITree.node (ITree.leaf (119408318277)) (ITree.leaf (121112200826))) (ITree.node (ITree.leaf (122820422276)) (ITree.leaf (124532873471)))) (ITree.node (ITree.node (ITree.leaf (126249449836)) (ITree.leaf (127970051224))) (ITree.node (ITree.leaf (129694581693)) (ITree.leaf (131422949326))))))
        (ITree.node
          (ITree.node (ITree.node (ITree.node (ITree.leaf (133155066032)) (ITree.leaf (134890847331))) (ITree.node (ITree.leaf (136630212173)) (ITree.leaf (138373082716)))) (ITree.node (ITree.node (ITree.leaf (140119384168)) (ITree.leaf (141869044587))) (ITree.node (ITree.leaf (143621994728)) (ITree.leaf (145378167883)))))
          (ITree.node (ITree.node (ITree.node (ITree.leaf (147137499722)) (ITree.leaf (148899928163))) (ITree.node (ITree.leaf (150665393220)) (ITree.leaf (152433836899)))) (ITree.node (ITree.node (ITree.leaf (154205203068)) (ITree.leaf (155979437356))) (ITree.node (ITree.leaf (157756487053)) (ITree.leaf (159536301018)))))))
      (ITree.node
        (ITree.node
          (ITree.node (ITree.node (ITree.node (ITree.leaf (161318829604)) (ITree.leaf (163102703268))) (ITree.node (ITree.leaf (164886576932)) (ITree.leaf (166670450596)))) (ITree.node (ITree.node (ITree.leaf (168454324260)) (ITree.leaf (170238197924))) (ITree.node (ITree.leaf (172022071588)) (ITree.leaf (173805945252)))))
          (ITree.node (ITree.node (ITree.node (ITree.leaf (175589818916)) (ITree.leaf (177373692580))) (ITree.node (ITree.leaf (179157566244)) (ITree.leaf (180941439908)))) (ITree.node (ITree.node (ITree.leaf (182725313572)) (ITree.leaf (184509187236))) (ITree.node (ITree.leaf (186293060900)) (ITree.leaf (188076934564))))))
        (ITree.node
          (ITree.node (ITree.node (ITree.node (ITree.leaf (189860808228)) (ITree.leaf (191644681892))) (ITree.node (ITree.leaf (193428555556)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))
          (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0))))))))
    (ITree.node
      (ITree.node
        (ITree.node
          (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))
          (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0))))))
        (ITree.node
          (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))
          (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))))
      (ITree.node
        (ITree.node
          (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))
          (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0))))))
        (ITree.node
          (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))
          (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))))))

def prefH_tree : ITree :=
  ITree.node
  (ITree.node
    (ITree.node
      (ITree.node
        (ITree.node
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (1967224951))) (ITree.node (ITree.leaf (3934488996)) (ITree.leaf (5901791855)))) (ITree.node (ITree.node (ITree.leaf (7869133248)) (ITree.leaf (9836512895))) (ITree.node (ITree.leaf (11803930516)) (ITree.leaf (13771385831)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (15738878560)) (ITree.leaf (17706408422))) (ITree.node (ITree.leaf (19673975137)) (ITree.leaf (21641578425)))) (ITree.node (ITree.node (ITree.leaf (23609218006)) (ITree.leaf (25576893600))) (ITree.node (ITree.leaf (27544604925)) (ITree.leaf (29512351701))))))
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (31480133648)) (ITree.leaf (33447950484))) (ITree.node (ITree.leaf (35415801928)) (ITree.leaf (37383687701)))) (ITree.node (ITree.node (ITree.leaf (39351607524)) (ITree.leaf (41319561118))) (ITree.node (ITree.leaf (43287548204)) (ITree.leaf (45255568502)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (47223621733)) (ITree.leaf (49191707618))) (ITree.node (ITree.leaf (51159825878)) (ITree.leaf (53127976234)))) (ITree.node (ITree.node (ITree.leaf (55096158407)) (ITree.leaf (57064372118))) (ITree.node (ITree.leaf (59032617087)) (ITree.leaf (61000893035)))))))
        (ITree.node
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (62969199683)) (ITree.leaf (64937536751))) (ITree.node (ITree.leaf (66905903959)) (ITree.leaf (68874301028)))) (ITree.node (ITree.node (ITree.leaf (70842727678)) (ITree.leaf (72811183629))) (ITree.node (ITree.leaf (74779668604)) (ITree.leaf (76748182325)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (78716724513)) (ITree.leaf (80685294890))) (ITree.node (ITree.leaf (82653893178)) (ITree.leaf (84622519099)))) (ITree.node (ITree.node (ITree.leaf (86591172375)) (ITree.leaf (88559852728))) (ITree.node (ITree.leaf (90528559880)) (ITree.leaf (92497293553))))))
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (94466053469)) (ITree.leaf (96434839350))) (ITree.node (ITree.leaf (98403650918)) (ITree.leaf (100372487895)))) (ITree.node (ITree.node (ITree.leaf (102341350002)) (ITree.leaf (104310236960))) (ITree.node (ITree.leaf (106279148491)) (ITree.leaf (108248084316)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (110217044157)) (ITree.leaf (112186027738))) (ITree.node (ITree.leaf (114155034782)) (ITree.leaf (116124065011)))) (ITree.node (ITree.node (ITree.leaf (118093118148)) (ITree.leaf (120062193917))) (ITree.node (ITree.leaf (122031292042)) (ITree.leaf (124000412246))))))))
      (ITree.node
        (ITree.node
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (125969554251)) (ITree.leaf (127938717781))) (ITree.node (ITree.leaf (129907902559)) (ITree.leaf (131877108308)))) (ITree.node (ITree.node (ITree.leaf (133846334752)) (ITree.leaf (135815581613))) (ITree.node (ITree.leaf (137784848614)) (ITree.leaf (139754135478)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (141723441927)) (ITree.leaf (143692767684))) (ITree.node (ITree.leaf (145662112472)) (ITree.leaf (147631476014)))) (ITree.node (ITree.node (ITree.leaf (149600858035)) (ITree.leaf (151570258259))) (ITree.node (ITree.leaf (153539676410)) (ITree.leaf (155509112214))))))
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (157478565395)) (ITree.leaf (159448035677))) (ITree.node (ITree.leaf (161417522785)) (ITree.leaf (163387026443)))) (ITree.node (ITree.node (ITree.leaf (165356546376)) (ITree.leaf (167326082308))) (ITree.node (ITree.leaf (169295633963)) (ITree.leaf (171265201066)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (173234783341)) (ITree.leaf (175204380512))) (ITree.node (ITree.leaf (177173992303)) (ITree.leaf (179143618438)))) (ITree.node (ITree.node (ITree.leaf (181113258641)) (ITree.leaf (183082912637))) (ITree.node (ITree.leaf (185052580151)) (ITree.leaf (187022260908)))))))
        (ITree.node
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (188990705972)) (ITree.leaf (190956605381))) (ITree.node (ITree.leaf (192919835900)) (ITree.leaf (194880272491)))) (ITree.node (ITree.node (ITree.leaf (196837788404)) (ITree.leaf (198792255291))) (ITree.node (ITree.leaf (200743543285)) (ITree.leaf (202691521096)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (204636056088)) (ITree.leaf (206577014363))) (ITree.node (ITree.leaf (208514260841)) (ITree.leaf (210447659335)))) (ITree.node (ITree.node (ITree.leaf (212377072623)) (ITree.leaf (214302362493))) (ITree.node (ITree.leaf (216223389807)) (ITree.leaf (218140014549))))))
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (220052095877)) (ITree.leaf (221959492168))) (ITree.node (ITree.leaf (223862061055)) (ITree.leaf (225759659471)))) (ITree.node (ITree.node (ITree.leaf (227652143679)) (ITree.leaf (229539369308))) (ITree.node (ITree.leaf (231421191377)) (ITree.leaf (233297464325)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (235168042037)) (ITree.leaf (237032777862))) (ITree.node (ITree.leaf (238891524987)) (ITree.leaf (240744141499)))) (ITree.node (ITree.node (ITree.leaf (242590492884)) (ITree.leaf (244430448560))) (ITree.node (ITree.leaf (246263880599)) (ITree.leaf (248090663789)))))))))
    (ITree.node
      (ITree.node
        (ITree.node
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (249910675695)) (ITree.leaf (251723796697))) (ITree.node (ITree.leaf (253529910055)) (ITree.leaf (255328901928)))) (ITree.node (ITree.node (ITree.leaf (257120661438)) (ITree.leaf (258905080688))) (ITree.node (ITree.leaf (260682054804)) (ITree.leaf (262451481968)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (264213263431)) (ITree.leaf (265967303561))) (ITree.node (ITree.leaf (267713509839)) (ITree.leaf (269451792908)))) (ITree.node (ITree.node (ITree.leaf (271182066573)) (ITree.leaf (272904247831))) (ITree.node (ITree.leaf (274618256891)) (ITree.leaf (276324017170))))))
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (278021455238)) (ITree.leaf (279710500631))) (ITree.node (ITree.leaf (281391085745)) (ITree.leaf (283063145727)))) (ITree.node (ITree.node (ITree.leaf (284726618398)) (ITree.leaf (286381444165))) (ITree.node (ITree.leaf (288027565917)) (ITree.leaf (289664928950)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (291293480853)) (ITree.leaf (292913171428))) (ITree.node (ITree.leaf (294523952580)) (ITree.leaf (296125778228)))) (ITree.node (ITree.node (ITree.leaf (297718604203)) (ITree.leaf (299302388143))) (ITree.node (ITree.leaf (300877089403)) (ITree.leaf (302442668940)))))))
        (ITree.node
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (303999089236)) (ITree.leaf (305546314201))) (ITree.node (ITree.leaf (307084309094)) (ITree.leaf (308613040442)))) (ITree.node (ITree.node (ITree.leaf (310132475961)) (ITree.leaf (311642584492))) (ITree.node (ITree.leaf (313143335926)) (ITree.leaf (314634701148)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (316116651974)) (ITree.leaf (317589161103))) (ITree.node (ITree.leaf (319052202064)) (ITree.leaf (320505749171)))) (ITree.node (ITree.node (ITree.leaf (321949777485)) (ITree.leaf (323384262770))) (ITree.node (ITree.leaf (324809181465)) (ITree.leaf (326224510647))))))
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (327629692266)) (ITree.leaf (329024179391))) (ITree.node (ITree.leaf (330407971645)) (ITree.leaf (331781068655)))) (ITree.node (ITree.node (ITree.leaf (333143470051)) (ITree.leaf (334495175465))) (ITree.node (ITree.leaf (335836184533)) (ITree.leaf (337166496893)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (338486112186)) (ITree.leaf (339795030057))) (ITree.node (ITree.leaf (341093250154)) (ITree.leaf (342380772127)))) (ITree.node (ITree.node (ITree.leaf (343657595630)) (ITree.leaf (344923720320))) (ITree.node (ITree.leaf (346179145856)) (ITree.leaf (347423871901))))))))
      (ITree.node
        (ITree.node
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (348657898122)) (ITree.leaf (349881224188))) (ITree.node (ITree.leaf (351093849770)) (ITree.leaf (352295774544)))) (ITree.node (ITree.node (ITree.leaf (353486998189)) (ITree.leaf (354667520385))) (ITree.node (ITree.leaf (355837340816)) (ITree.leaf (356996459170)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (358144875138)) (ITree.leaf (359282588412))) (ITree.node (ITree.leaf (360409598688)) (ITree.leaf (361525905666)))) (ITree.node (ITree.node (ITree.leaf (362631509048)) (ITree.leaf (363726408539))) (ITree.node (ITree.leaf (364810603848)) (ITree.leaf (365884094686))))))
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (366946880767)) (ITree.leaf (367998961809))) (ITree.node (ITree.leaf (369040337532)) (ITree.leaf (370071007660)))) (ITree.node (ITree.node (ITree.leaf (371090971919)) (ITree.leaf (372100230039))) (ITree.node (ITree.leaf (373098781753)) (ITree.leaf (374086626796)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (375063764907)) (ITree.leaf (376030195828))) (ITree.node (ITree.leaf (376985919304)) (ITree.leaf (377930935082)))) (ITree.node (ITree.node (ITree.leaf (378865242913)) (ITree.leaf (379788842551))) (ITree.node (ITree.leaf (380701733752)) (ITree.leaf (381603916275)))))))
        (ITree.node
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (382495389883)) (ITree.leaf (383376154342))) (ITree.node (ITree.leaf (384246209420)) (ITree.leaf (385105554889)))) (ITree.node (ITree.node (ITree.leaf (385954190523)) (ITree.leaf (386792116100))) (ITree.node (ITree.leaf (387619331401)) (ITree.leaf (388435835023)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (389241627018)) (ITree.leaf (390036715605))) (ITree.node (ITree.leaf (390821117819)) (ITree.leaf (391594854561)))) (ITree.node (ITree.node (ITree.leaf (392357948123)) (ITree.leaf (393110422270))) (ITree.node (ITree.leaf (393852302083)) (ITree.leaf (394583614159))))))
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (395304386576)) (ITree.leaf (396014648906))) (ITree.node (ITree.leaf (396714432236)) (ITree.leaf (397403769180)))) (ITree.node (ITree.node (ITree.leaf (398082693958)) (ITree.leaf (398751242214))) (ITree.node (ITree.leaf (399409451218)) (ITree.leaf (400057359822)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (400695008461)) (ITree.leaf (401322439168))) (ITree.node (ITree.leaf (401939695588)) (ITree.leaf (402546823046)))) (ITree.node (ITree.node (ITree.leaf (403143868306)) (ITree.leaf (403730879675))) (ITree.node (ITree.leaf (404307906895)) (ITree.leaf (404875001078))))))))))
  (ITree.node
    (ITree.node
      (ITree.node
        (ITree.node
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (405432214678)) (ITree.leaf (405979601436))) (ITree.node (ITree.leaf (406517216388)) (ITree.leaf (407045115672)))) (ITree.node (ITree.node (ITree.leaf (407563356620)) (ITree.leaf (408071997676))) (ITree.node (ITree.leaf (408571098329)) (ITree.leaf (409060719081)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (409540921384)) (ITree.leaf (410011767597))) (ITree.node (ITree.leaf (410473320933)) (ITree.leaf (410925645439)))) (ITree.node (ITree.node (ITree.leaf (411368805862)) (ITree.leaf (411802867692))) (ITree.node (ITree.leaf (412227897096)) (ITree.leaf (412643960871))))))
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (413051126413)) (ITree.leaf (413449461696))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))))
        (ITree.node
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0))))))
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0))))))))
      (ITree.node
        (ITree.node
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0))))))
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))))
        (ITree.node
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0))))))
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))))))
    (ITree.node
      (ITree.node
        (ITree.node
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0))))))
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))))
        (ITree.node
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0))))))
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0))))))))
      (ITree.node
        (ITree.node
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0))))))
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))))
        (ITree.node
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0))))))
          (ITree.node
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))
            (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0))))))))))

def getL (j : Nat) : Int := ITree.get dL XL_tree j
def getH (j : Nat) : Int := ITree.get dH XH_tree j
def getPL (j : Nat) : Int := ITree.get dL prefL_tree j
def getPH (j : Nat) : Int := ITree.get dH prefH_tree j

def checkPrefs : Bool :=
  (getPL 0 == 0) && (getPH 0 == 0) &&
  allRange (fun j => getPL (j + 1) == getPL j + getL j + getL (j + 1)) 10 0 (nL_len - 1) &&
  allRange (fun j => getPH (j + 1) == getPH j + getH j + getH (j + 1)) 10 0 (nH_len - 1)

def evalAntideriv (getV getP : Nat → Int) (len : Nat) (i0 : Int) (q : RRat) : RRat :=
  let u := RRat.sub (RRat.mul q (RRat.ofInt (K_grid : Int))) (RRat.ofInt i0)
  let maxJ : Int := (len : Int) - 1
  if RRat.ble u RRat.zero then RRat.zero
  else if RRat.ble (RRat.ofInt maxJ) u then
    RRat.ofFrac (getP (len - 1)) (2 * K_grid * S_scale)
  else
    let jInt := RRat.floorInt u
    let j := jInt.toNat
    let t := RRat.sub u (RRat.ofInt jInt)
    let base := RRat.ofFrac (getP j) (2 * K_grid * S_scale)
    let vj := RRat.ofFrac (getV j) S_scale
    let dv := RRat.ofFrac (getV (j + 1) - getV j) S_scale
    let term1 := RRat.mul t vj
    let term2 := RRat.mul (RRat.mul t t) (RRat.mul dv ⟨1, 2⟩)
    RRat.add base (RRat.mul h_step (RRat.add term1 term2))

def integratePwl (getV getP : Nat → Int) (len : Nat) (i0 : Int) (qa qb : RRat) : RRat :=
  if RRat.ble qb qa then RRat.zero
  else RRat.sub (evalAntideriv getV getP len i0 qb) (evalAntideriv getV getP len i0 qa)

def slopeLoop (getV : Nat → Int) (j : Nat) : Nat → Bool → Int → Int → Int × Int
  | 0, _, smin, smax => (smin, smax)
  | steps + 1, has, smin, smax =>
    let d := getV (j + 1) - getV j
    let (smin', smax') :=
      if !has then (d, d)
      else (if d < smin then d else smin, if d > smax then d else smax)
    slopeLoop getV (j + 1) steps true smin' smax'

def slopeBounds (getV : Nat → Int) (len : Nat) (i0 : Int) (qa qb : RRat) : RRat × RRat :=
  let u1 := RRat.sub (RRat.mul qa (RRat.ofInt (K_grid : Int))) (RRat.ofInt i0)
  let u2 := RRat.sub (RRat.mul qb (RRat.ofInt (K_grid : Int))) (RRat.ofInt i0)
  let nM1 : Int := (len : Int) - 1
  let j1Int := max (0 : Int) (RRat.floorInt u1)
  let j2Int := min (nM1 - 1) (RRat.ceilInt u2 - 1)
  let has0 : Bool := RRat.blt u1 RRat.zero || RRat.blt (RRat.ofInt nM1) u2
  if j1Int ≤ j2Int then
    let j1 := j1Int.toNat
    let steps := (j2Int - j1Int + 1).toNat
    let (smin, smax) := slopeLoop getV j1 steps has0 0 0
    (RRat.ofFrac (smin * (K_grid : Int)) S_scale, RRat.ofFrac (smax * (K_grid : Int)) S_scale)
  else
    (RRat.zero, RRat.zero)

def ewExact (st l u : RRat) : RRat :=
  let freePart :=
    if RRat.blt q_quarter u then
      RRat.mul (RRat.sub u (RRat.bmax l q_quarter)) F_q
    else RRat.zero
  let mainPart :=
    if RRat.blt l q_quarter then
      let uc := RRat.bmin u q_quarter
      RRat.mul inv_sM (integratePwl getL getPL nL_len 0
        (RRat.add st (RRat.mul sM l)) (RRat.add st (RRat.mul sM uc)))
    else RRat.zero
  RRat.add freePart mainPart

def ehExact (st q : RRat) : RRat :=
  let a1 := RRat.bmax RRat.zero q
  let p1 :=
    if RRat.blt a1 q_quarter then
      RRat.mul inv_sM (integratePwl getL getPL nL_len 0
        (RRat.add st (RRat.mul sM a1)) (RRat.add st (RRat.mul sM q_quarter)))
    else RRat.zero
  let a2 := RRat.bmax q_quarter q
  let p2 :=
    if RRat.blt a2 q_3q then
      RRat.mul inv_sM (integratePwl getH getPH nH_len i_bot
        (RRat.add st (RRat.mul sM (RRat.sub a2 q_half))) (RRat.add st (RRat.mul sM q_quarter)))
    else RRat.zero
  RRat.add p1 p2

def sM_minus_c1 : RRat := RRat.sub sM c1
def sM_minus_c1_sq : RRat := RRat.mul sM_minus_c1 sM_minus_c1
def c1_sq : RRat := RRat.mul c1 c1
def a1_sq : RRat := RRat.mul a1 a1
def h_sq_div8 : RRat := RRat.mul (RRat.mul h_step h_step) ⟨1, 8⟩
def sM_q4 : RRat := RRat.mul sM q_quarter
def sM_q2 : RRat := RRat.mul sM q_half

def checkOneL (k : Nat) : Bool :=
  let qa := RRat.ofFrac (k : Int) K_grid
  let qb := RRat.ofFrac ((k + 1 : Nat) : Int) K_grid
  let fxa := RRat.mul (RRat.ofInt 2)
    (ewExact (RRat.sub c0 (RRat.mul c1 qa))
             (RRat.bmax RRat.zero (RRat.sub (RRat.bmin q_half qa) q_quarter))
             (RRat.bmin q_half qa))
  let fxb := RRat.mul (RRat.ofInt 2)
    (ewExact (RRat.sub c0 (RRat.mul c1 qb))
             (RRat.bmax RRat.zero (RRat.sub (RRat.bmin q_half qb) q_quarter))
             (RRat.bmin q_half qb))
  let mUp :=
    if RRat.ble qb q_quarter then
      let (amin, _) := slopeBounds getL nL_len 0 (RRat.sub c0 (RRat.mul c1 qb)) (RRat.sub c0 (RRat.mul c1 qa))
      let (_, bmax) := slopeBounds getL nL_len 0 (RRat.add c0 (RRat.mul sM_minus_c1 qa)) (RRat.add c0 (RRat.mul sM_minus_c1 qb))
      RRat.mul (RRat.mul (RRat.ofInt 2) inv_sM) (RRat.sub (RRat.mul sM_minus_c1_sq bmax) (RRat.mul c1_sq amin))
    else if RRat.ble q_quarter qa && RRat.ble qb q_half then
      let (amin, _) := slopeBounds getL nL_len 0
        (RRat.sub (RRat.add c0 (RRat.mul sM_minus_c1 qa)) sM_q4)
        (RRat.sub (RRat.add c0 (RRat.mul sM_minus_c1 qb)) sM_q4)
      let (_, bmax) := slopeBounds getL nL_len 0
        (RRat.add (RRat.sub c0 (RRat.mul c1 qb)) sM_q4)
        (RRat.add (RRat.sub c0 (RRat.mul c1 qa)) sM_q4)
      RRat.mul (RRat.mul (RRat.ofInt 2) inv_sM) (RRat.sub (RRat.mul c1_sq bmax) (RRat.mul sM_minus_c1_sq amin))
    else RRat.zero
  let err := RRat.mul (RRat.bmax RRat.zero mUp) h_sq_div8
  let xa := RRat.ofFrac (getL k) S_scale
  let xb := RRat.ofFrac (getL (k + 1)) S_scale
  RRat.ble (RRat.mul lam_cert xa) (RRat.sub fxa err) &&
  RRat.ble (RRat.mul lam_cert xb) (RRat.sub fxb err)

def checkAllL : Bool := allRange checkOneL 10 k_start (nL_len - 1 - k_start)

def checkOneH (k : Nat) : Bool :=
  let qa := RRat.ofFrac (i_bot + (k : Int)) K_grid
  let qb := RRat.ofFrac (i_bot + ((k + 1 : Nat) : Int)) K_grid
  let fxa := ehExact (RRat.sub c0 (RRat.mul c1 qa)) qa
  let fxb := ehExact (RRat.sub c0 (RRat.mul c1 qb)) qb
  let mUp :=
    if RRat.ble qb RRat.zero then
      let (amin, _) := slopeBounds getL nL_len 0 (RRat.sub c0 (RRat.mul c1 qb)) (RRat.sub c0 (RRat.mul c1 qa))
      let (_, bmax) := slopeBounds getL nL_len 0 (RRat.add (RRat.sub c0 (RRat.mul c1 qb)) sM_q4) (RRat.add (RRat.sub c0 (RRat.mul c1 qa)) sM_q4)
      let (cmin, _) := slopeBounds getH nH_len i_bot (RRat.sub (RRat.sub c0 (RRat.mul c1 qb)) sM_q4) (RRat.sub (RRat.sub c0 (RRat.mul c1 qa)) sM_q4)
      let (_, dmax) := slopeBounds getH nH_len i_bot (RRat.add (RRat.sub c0 (RRat.mul c1 qb)) sM_q4) (RRat.add (RRat.sub c0 (RRat.mul c1 qa)) sM_q4)
      RRat.mul (RRat.mul c1_sq inv_sM) (RRat.add (RRat.sub bmax amin) (RRat.sub dmax cmin))
    else if RRat.ble RRat.zero qa && RRat.ble qb q_quarter then
      let (amin, _) := slopeBounds getL nL_len 0 (RRat.add c0 (RRat.mul sM_minus_c1 qa)) (RRat.add c0 (RRat.mul sM_minus_c1 qb))
      let (_, bmax) := slopeBounds getL nL_len 0 (RRat.add (RRat.sub c0 (RRat.mul c1 qb)) sM_q4) (RRat.add (RRat.sub c0 (RRat.mul c1 qa)) sM_q4)
      let (cmin, _) := slopeBounds getH nH_len i_bot (RRat.sub (RRat.sub c0 (RRat.mul c1 qb)) sM_q4) (RRat.sub (RRat.sub c0 (RRat.mul c1 qa)) sM_q4)
      let (_, dmax) := slopeBounds getH nH_len i_bot (RRat.add (RRat.sub c0 (RRat.mul c1 qb)) sM_q4) (RRat.add (RRat.sub c0 (RRat.mul c1 qa)) sM_q4)
      RRat.mul inv_sM (RRat.add (RRat.sub (RRat.mul c1_sq bmax) (RRat.mul sM_minus_c1_sq amin))
                                (RRat.mul c1_sq (RRat.sub dmax cmin)))
    else if RRat.ble q_quarter qa && RRat.ble qb q_3q then
      let (cmin, _) := slopeBounds getH nH_len i_bot
        (RRat.sub (RRat.add c0 (RRat.mul sM_minus_c1 qa)) sM_q2)
        (RRat.sub (RRat.add c0 (RRat.mul sM_minus_c1 qb)) sM_q2)
      let (_, dmax) := slopeBounds getH nH_len i_bot
        (RRat.add (RRat.sub c0 (RRat.mul c1 qb)) sM_q4)
        (RRat.add (RRat.sub c0 (RRat.mul c1 qa)) sM_q4)
      RRat.mul inv_sM (RRat.sub (RRat.mul c1_sq dmax) (RRat.mul sM_minus_c1_sq cmin))
    else RRat.zero
  let err := RRat.mul (RRat.bmax RRat.zero mUp) h_sq_div8
  let xa := RRat.ofFrac (getH k) S_scale
  let xb := RRat.ofFrac (getH (k + 1)) S_scale
  RRat.ble (RRat.mul lam_cert xa) (RRat.sub fxa err) &&
  RRat.ble (RRat.mul lam_cert xb) (RRat.sub fxb err)

def checkAllH : Bool := allRange checkOneH 10 0 (nH_len - 1)

def trapEwLower (wa wb la lb ua ub : RRat) : RRat :=
  let dw := RRat.sub wb wa
  let sta := RRat.sub a0 (RRat.mul a1 wa)
  let stb := RRat.sub a0 (RRat.mul a1 wb)
  let fa := ewExact sta la ua
  let fb := ewExact stb lb ub
  let uca := RRat.bmin ua q_quarter
  let ucb := RRat.bmin ub q_quarter
  let sl_l := RRat.div (RRat.sub lb la) dw
  let sl_uc := RRat.div (RRat.sub ucb uca) dw
  let pa := RRat.add sta (RRat.mul sM la)
  let pb := RRat.add stb (RRat.mul sM lb)
  let qa := RRat.add sta (RRat.mul sM uca)
  let qb := RRat.add stb (RRat.mul sM ucb)
  let psl := RRat.add (RRat.neg a1) (RRat.mul sM sl_l)
  let qsl := RRat.add (RRat.neg a1) (RRat.mul sM sl_uc)
  let (pmin, _) := slopeBounds getL nL_len 0 (RRat.bmin pa pb) (RRat.bmax pa pb)
  let (_, qmax) := slopeBounds getL nL_len 0 (RRat.bmin qa qb) (RRat.bmax qa qb)
  let mUp := RRat.mul inv_sM (RRat.sub (RRat.mul (RRat.mul qsl qsl) qmax) (RRat.mul (RRat.mul psl psl) pmin))
  let dw3 := RRat.mul dw (RRat.mul dw dw)
  let err := RRat.mul (RRat.bmax RRat.zero mUp) (RRat.mul dw3 ⟨1, 12⟩)
  RRat.sub (RRat.mul (RRat.add fa fb) (RRat.mul dw ⟨1, 2⟩)) err

def trapEhLower (wa wb : RRat) : RRat :=
  let dw := RRat.sub wb wa
  let sta := RRat.sub a0 (RRat.mul a1 (RRat.sub wa q_half))
  let stb := RRat.sub a0 (RRat.mul a1 (RRat.sub wb q_half))
  let qa := RRat.add u0 (RRat.mul u1 (RRat.sub wa q_half))
  let qb := RRat.add u0 (RRat.mul u1 (RRat.sub wb q_half))
  let fa := ehExact sta qa
  let fb := ehExact stb qb
  let psl := RRat.add (RRat.neg a1) (RRat.mul sM u1)
  let psl2 := RRat.mul psl psl
  let mUp :=
    if RRat.ble qb RRat.zero then
      let (pmin, _) := slopeBounds getL nL_len 0 stb sta
      let (_, qmax) := slopeBounds getL nL_len 0 (RRat.add stb sM_q4) (RRat.add sta sM_q4)
      let (cmin, _) := slopeBounds getH nH_len i_bot (RRat.sub stb sM_q4) (RRat.sub sta sM_q4)
      let (_, dmax) := slopeBounds getH nH_len i_bot (RRat.add stb sM_q4) (RRat.add sta sM_q4)
      RRat.mul (RRat.mul a1_sq inv_sM) (RRat.add (RRat.sub qmax pmin) (RRat.sub dmax cmin))
    else if RRat.ble RRat.zero qa && RRat.ble qb q_quarter then
      let pa := RRat.add sta (RRat.mul sM qa)
      let pb := RRat.add stb (RRat.mul sM qb)
      let (pmin, _) := slopeBounds getL nL_len 0 (RRat.bmin pa pb) (RRat.bmax pa pb)
      let (_, qmax) := slopeBounds getL nL_len 0 (RRat.add stb sM_q4) (RRat.add sta sM_q4)
      let (cmin, _) := slopeBounds getH nH_len i_bot (RRat.sub stb sM_q4) (RRat.sub sta sM_q4)
      let (_, dmax) := slopeBounds getH nH_len i_bot (RRat.add stb sM_q4) (RRat.add sta sM_q4)
      RRat.mul inv_sM (RRat.add (RRat.sub (RRat.mul a1_sq qmax) (RRat.mul psl2 pmin))
                                (RRat.mul a1_sq (RRat.sub dmax cmin)))
    else if RRat.ble q_quarter qa && RRat.ble qb q_3q then
      let ca := RRat.add sta (RRat.mul sM (RRat.sub qa q_half))
      let cb := RRat.add stb (RRat.mul sM (RRat.sub qb q_half))
      let (cmin, _) := slopeBounds getH nH_len i_bot (RRat.bmin ca cb) (RRat.bmax ca cb)
      let (_, dmax) := slopeBounds getH nH_len i_bot (RRat.add stb sM_q4) (RRat.add sta sM_q4)
      RRat.mul inv_sM (RRat.sub (RRat.mul a1_sq dmax) (RRat.mul psl2 cmin))
    else RRat.zero
  let dw3 := RRat.mul dw (RRat.mul dw dw)
  let err := RRat.mul (RRat.bmax RRat.zero mUp) (RRat.mul dw3 ⟨1, 12⟩)
  RRat.sub (RRat.mul (RRat.add fa fb) (RRat.mul dw ⟨1, 2⟩)) err

def skylineAt (w : RRat) : RRat :=
  match skyVerts with
  | [(x0, y0), (x1, y1), (x2, y2), (x3, y3)] =>
    if RRat.ble w x1 then
      RRat.add y0 (RRat.mul (RRat.sub w x0) (RRat.div (RRat.sub y1 y0) (RRat.sub x1 x0)))
    else if RRat.ble w x2 then
      RRat.add y1 (RRat.mul (RRat.sub w x1) (RRat.div (RRat.sub y2 y1) (RRat.sub x2 x1)))
    else if RRat.ble w x3 then
      RRat.add y2 (RRat.mul (RRat.sub w x2) (RRat.div (RRat.sub y3 y2) (RRat.sub x3 x2)))
    else q_quarter
  | _ => q_quarter

def notchTangentAt (wm w : RRat) : RRat :=
  skyVerts.foldl (fun acc (vx, vy) =>
    let d := RRat.add vx wm
    let t0 := RRat.div (RRat.mul (RRat.ofInt 2) (RRat.mul vy wm)) d
    let sl := RRat.div (RRat.mul (RRat.ofInt 2) (RRat.mul vx vy)) (RRat.mul d d)
    let val := RRat.add t0 (RRat.mul sl (RRat.sub w wm))
    RRat.bmax acc val) RRat.zero

/-- Balanced binary tree over `RRat` for O(log n) kernel-native access to partition knots. -/
inductive RTree where
  | leaf (v : RRat)
  | node (l r : RTree)

def RTree.get : Nat → RTree → Nat → RRat
  | _, RTree.leaf v, _ => v
  | 0, RTree.node l _, _ => RTree.get 0 l 0
  | d + 1, RTree.node l r, idx =>
    let half := Nat.shiftLeft 1 d
    if idx < half then RTree.get d l idx
    else RTree.get d r (idx - half)

abbrev nCutsLow : Nat := 163
abbrev nCutsHi : Nat := 323
def cutsLowTree : RTree :=
  RTree.node
  (RTree.node
    (RTree.node
      (RTree.node
        (RTree.node
          (RTree.node
            (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨1, 640⟩)) (RTree.node (RTree.leaf ⟨1, 320⟩) (RTree.leaf ⟨3, 640⟩)))
            (RTree.node (RTree.node (RTree.leaf ⟨1, 160⟩) (RTree.leaf ⟨1, 128⟩)) (RTree.node (RTree.leaf ⟨3, 320⟩) (RTree.leaf ⟨7, 640⟩))))
          (RTree.node
            (RTree.node (RTree.node (RTree.leaf ⟨1, 80⟩) (RTree.leaf ⟨9, 640⟩)) (RTree.node (RTree.leaf ⟨1, 64⟩) (RTree.leaf ⟨11, 640⟩)))
            (RTree.node (RTree.node (RTree.leaf ⟨3, 160⟩) (RTree.leaf ⟨13, 640⟩)) (RTree.node (RTree.leaf ⟨7, 320⟩) (RTree.leaf ⟨3, 128⟩)))))
        (RTree.node
          (RTree.node
            (RTree.node (RTree.node (RTree.leaf ⟨1, 40⟩) (RTree.leaf ⟨17, 640⟩)) (RTree.node (RTree.leaf ⟨9, 320⟩) (RTree.leaf ⟨19, 640⟩)))
            (RTree.node (RTree.node (RTree.leaf ⟨1, 32⟩) (RTree.leaf ⟨21, 640⟩)) (RTree.node (RTree.leaf ⟨11, 320⟩) (RTree.leaf ⟨23, 640⟩))))
          (RTree.node
            (RTree.node (RTree.node (RTree.leaf ⟨3, 80⟩) (RTree.leaf ⟨5, 128⟩)) (RTree.node (RTree.leaf ⟨13, 320⟩) (RTree.leaf ⟨27, 640⟩)))
            (RTree.node (RTree.node (RTree.leaf ⟨7, 160⟩) (RTree.leaf ⟨29, 640⟩)) (RTree.node (RTree.leaf ⟨3, 64⟩) (RTree.leaf ⟨31, 640⟩))))))
      (RTree.node
        (RTree.node
          (RTree.node
            (RTree.node (RTree.node (RTree.leaf ⟨1, 20⟩) (RTree.leaf ⟨33, 640⟩)) (RTree.node (RTree.leaf ⟨17, 320⟩) (RTree.leaf ⟨7, 128⟩)))
            (RTree.node (RTree.node (RTree.leaf ⟨9, 160⟩) (RTree.leaf ⟨37, 640⟩)) (RTree.node (RTree.leaf ⟨19, 320⟩) (RTree.leaf ⟨39, 640⟩))))
          (RTree.node
            (RTree.node (RTree.node (RTree.leaf ⟨1, 16⟩) (RTree.leaf ⟨41, 640⟩)) (RTree.node (RTree.leaf ⟨21, 320⟩) (RTree.leaf ⟨43, 640⟩)))
            (RTree.node (RTree.node (RTree.leaf ⟨793, 11629⟩) (RTree.leaf ⟨11, 160⟩)) (RTree.node (RTree.leaf ⟨9, 128⟩) (RTree.leaf ⟨23, 320⟩)))))
        (RTree.node
          (RTree.node
            (RTree.node (RTree.node (RTree.leaf ⟨47, 640⟩) (RTree.leaf ⟨3, 40⟩)) (RTree.node (RTree.leaf ⟨49, 640⟩) (RTree.leaf ⟨5, 64⟩)))
            (RTree.node (RTree.node (RTree.leaf ⟨51, 640⟩) (RTree.leaf ⟨13, 160⟩)) (RTree.node (RTree.leaf ⟨53, 640⟩) (RTree.leaf ⟨27, 320⟩))))
          (RTree.node
            (RTree.node (RTree.node (RTree.leaf ⟨11, 128⟩) (RTree.leaf ⟨7, 80⟩)) (RTree.node (RTree.leaf ⟨57, 640⟩) (RTree.leaf ⟨29, 320⟩)))
            (RTree.node (RTree.node (RTree.leaf ⟨59, 640⟩) (RTree.leaf ⟨3, 32⟩)) (RTree.node (RTree.leaf ⟨61, 640⟩) (RTree.leaf ⟨31, 320⟩)))))))
    (RTree.node
      (RTree.node
        (RTree.node
          (RTree.node
            (RTree.node (RTree.node (RTree.leaf ⟨63, 640⟩) (RTree.leaf ⟨1, 10⟩)) (RTree.node (RTree.leaf ⟨13, 128⟩) (RTree.leaf ⟨33, 320⟩)))
            (RTree.node (RTree.node (RTree.leaf ⟨67, 640⟩) (RTree.leaf ⟨17, 160⟩)) (RTree.node (RTree.leaf ⟨69, 640⟩) (RTree.leaf ⟨7, 64⟩))))
          (RTree.node
            (RTree.node (RTree.node (RTree.leaf ⟨71, 640⟩) (RTree.leaf ⟨9, 80⟩)) (RTree.node (RTree.leaf ⟨73, 640⟩) (RTree.leaf ⟨37, 320⟩)))
            (RTree.node (RTree.node (RTree.leaf ⟨15, 128⟩) (RTree.leaf ⟨19, 160⟩)) (RTree.node (RTree.leaf ⟨77, 640⟩) (RTree.leaf ⟨39, 320⟩)))))
        (RTree.node
          (RTree.node
            (RTree.node (RTree.node (RTree.leaf ⟨79, 640⟩) (RTree.leaf ⟨1, 8⟩)) (RTree.node (RTree.leaf ⟨81, 640⟩) (RTree.leaf ⟨41, 320⟩)))
            (RTree.node (RTree.node (RTree.leaf ⟨83, 640⟩) (RTree.leaf ⟨21, 160⟩)) (RTree.node (RTree.leaf ⟨17, 128⟩) (RTree.leaf ⟨43, 320⟩))))
          (RTree.node
            (RTree.node (RTree.node (RTree.leaf ⟨87, 640⟩) (RTree.leaf ⟨11, 80⟩)) (RTree.node (RTree.leaf ⟨89, 640⟩) (RTree.leaf ⟨9, 64⟩)))
            (RTree.node (RTree.node (RTree.leaf ⟨91, 640⟩) (RTree.leaf ⟨23, 160⟩)) (RTree.node (RTree.leaf ⟨93, 640⟩) (RTree.leaf ⟨47, 320⟩))))))
      (RTree.node
        (RTree.node
          (RTree.node
            (RTree.node (RTree.node (RTree.leaf ⟨19, 128⟩) (RTree.leaf ⟨3, 20⟩)) (RTree.node (RTree.leaf ⟨97, 640⟩) (RTree.leaf ⟨49, 320⟩)))
            (RTree.node (RTree.node (RTree.leaf ⟨99, 640⟩) (RTree.leaf ⟨5, 32⟩)) (RTree.node (RTree.leaf ⟨101, 640⟩) (RTree.leaf ⟨51, 320⟩))))
          (RTree.node
            (RTree.node (RTree.node (RTree.leaf ⟨4, 25⟩) (RTree.leaf ⟨103, 640⟩)) (RTree.node (RTree.leaf ⟨13, 80⟩) (RTree.leaf ⟨21, 128⟩)))
            (RTree.node (RTree.node (RTree.leaf ⟨53, 320⟩) (RTree.leaf ⟨107, 640⟩)) (RTree.node (RTree.leaf ⟨27, 160⟩) (RTree.leaf ⟨109, 640⟩)))))
        (RTree.node
          (RTree.node
            (RTree.node (RTree.node (RTree.leaf ⟨11, 64⟩) (RTree.leaf ⟨111, 640⟩)) (RTree.node (RTree.leaf ⟨7, 40⟩) (RTree.leaf ⟨113, 640⟩)))
            (RTree.node (RTree.node (RTree.leaf ⟨57, 320⟩) (RTree.leaf ⟨23, 128⟩)) (RTree.node (RTree.leaf ⟨29, 160⟩) (RTree.leaf ⟨117, 640⟩))))
          (RTree.node
            (RTree.node (RTree.node (RTree.leaf ⟨59, 320⟩) (RTree.leaf ⟨119, 640⟩)) (RTree.node (RTree.leaf ⟨3, 16⟩) (RTree.leaf ⟨121, 640⟩)))
            (RTree.node (RTree.node (RTree.leaf ⟨61, 320⟩) (RTree.leaf ⟨123, 640⟩)) (RTree.node (RTree.leaf ⟨31, 160⟩) (RTree.leaf ⟨25, 128⟩))))))))
  (RTree.node
    (RTree.node
      (RTree.node
        (RTree.node
          (RTree.node
            (RTree.node (RTree.node (RTree.leaf ⟨63, 320⟩) (RTree.leaf ⟨127, 640⟩)) (RTree.node (RTree.leaf ⟨1, 5⟩) (RTree.leaf ⟨129, 640⟩)))
            (RTree.node (RTree.node (RTree.leaf ⟨13, 64⟩) (RTree.leaf ⟨131, 640⟩)) (RTree.node (RTree.leaf ⟨33, 160⟩) (RTree.leaf ⟨133, 640⟩))))
          (RTree.node
            (RTree.node (RTree.node (RTree.leaf ⟨67, 320⟩) (RTree.leaf ⟨27, 128⟩)) (RTree.node (RTree.leaf ⟨17, 80⟩) (RTree.leaf ⟨137, 640⟩)))
            (RTree.node (RTree.node (RTree.leaf ⟨69, 320⟩) (RTree.leaf ⟨139, 640⟩)) (RTree.node (RTree.leaf ⟨7, 32⟩) (RTree.leaf ⟨141, 640⟩)))))
        (RTree.node
          (RTree.node
            (RTree.node (RTree.node (RTree.leaf ⟨71, 320⟩) (RTree.leaf ⟨143, 640⟩)) (RTree.node (RTree.leaf ⟨9, 40⟩) (RTree.leaf ⟨29, 128⟩)))
            (RTree.node (RTree.node (RTree.leaf ⟨73, 320⟩) (RTree.leaf ⟨147, 640⟩)) (RTree.node (RTree.leaf ⟨37, 160⟩) (RTree.leaf ⟨149, 640⟩))))
          (RTree.node
            (RTree.node (RTree.node (RTree.leaf ⟨15, 64⟩) (RTree.leaf ⟨151, 640⟩)) (RTree.node (RTree.leaf ⟨19, 80⟩) (RTree.leaf ⟨153, 640⟩)))
            (RTree.node (RTree.node (RTree.leaf ⟨77, 320⟩) (RTree.leaf ⟨31, 128⟩)) (RTree.node (RTree.leaf ⟨39, 160⟩) (RTree.leaf ⟨157, 640⟩))))))
      (RTree.node
        (RTree.node
          (RTree.node
            (RTree.node (RTree.node (RTree.leaf ⟨79, 320⟩) (RTree.leaf ⟨159, 640⟩)) (RTree.node (RTree.leaf ⟨1, 4⟩) (RTree.leaf ⟨0, 1⟩)))
            (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩))))
          (RTree.node
            (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)))
            (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)))))
        (RTree.node
          (RTree.node
            (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)))
            (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩))))
          (RTree.node
            (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)))
            (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)))))))
    (RTree.node
      (RTree.node
        (RTree.node
          (RTree.node
            (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)))
            (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩))))
          (RTree.node
            (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)))
            (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)))))
        (RTree.node
          (RTree.node
            (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)))
            (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩))))
          (RTree.node
            (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)))
            (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩))))))
      (RTree.node
        (RTree.node
          (RTree.node
            (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)))
            (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩))))
          (RTree.node
            (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)))
            (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)))))
        (RTree.node
          (RTree.node
            (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)))
            (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩))))
          (RTree.node
            (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)))
            (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩))))))))
def cutsHiTree : RTree :=
  RTree.node
  (RTree.node
    (RTree.node
      (RTree.node
        (RTree.node
          (RTree.node
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨1, 4⟩) (RTree.leaf ⟨161, 640⟩)) (RTree.node (RTree.leaf ⟨81, 320⟩) (RTree.leaf ⟨163, 640⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨41, 160⟩) (RTree.leaf ⟨33, 128⟩)) (RTree.node (RTree.leaf ⟨83, 320⟩) (RTree.leaf ⟨167, 640⟩))))
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨21, 80⟩) (RTree.leaf ⟨169, 640⟩)) (RTree.node (RTree.leaf ⟨17, 64⟩) (RTree.leaf ⟨171, 640⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨43, 160⟩) (RTree.leaf ⟨173, 640⟩)) (RTree.node (RTree.leaf ⟨87, 320⟩) (RTree.leaf ⟨35, 128⟩)))))
          (RTree.node
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨11, 40⟩) (RTree.leaf ⟨177, 640⟩)) (RTree.node (RTree.leaf ⟨89, 320⟩) (RTree.leaf ⟨179, 640⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨9, 32⟩) (RTree.leaf ⟨181, 640⟩)) (RTree.node (RTree.leaf ⟨91, 320⟩) (RTree.leaf ⟨183, 640⟩))))
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨23, 80⟩) (RTree.leaf ⟨37, 128⟩)) (RTree.node (RTree.leaf ⟨93, 320⟩) (RTree.leaf ⟨187, 640⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨47, 160⟩) (RTree.leaf ⟨189, 640⟩)) (RTree.node (RTree.leaf ⟨19, 64⟩) (RTree.leaf ⟨191, 640⟩))))))
        (RTree.node
          (RTree.node
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨3, 10⟩) (RTree.leaf ⟨193, 640⟩)) (RTree.node (RTree.leaf ⟨97, 320⟩) (RTree.leaf ⟨39, 128⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨49, 160⟩) (RTree.leaf ⟨197, 640⟩)) (RTree.node (RTree.leaf ⟨99, 320⟩) (RTree.leaf ⟨199, 640⟩))))
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨5, 16⟩) (RTree.leaf ⟨201, 640⟩)) (RTree.node (RTree.leaf ⟨101, 320⟩) (RTree.leaf ⟨203, 640⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨51, 160⟩) (RTree.leaf ⟨41, 128⟩)) (RTree.node (RTree.leaf ⟨103, 320⟩) (RTree.leaf ⟨207, 640⟩)))))
          (RTree.node
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨13, 40⟩) (RTree.leaf ⟨209, 640⟩)) (RTree.node (RTree.leaf ⟨21, 64⟩) (RTree.leaf ⟨211, 640⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨53, 160⟩) (RTree.leaf ⟨213, 640⟩)) (RTree.node (RTree.leaf ⟨107, 320⟩) (RTree.leaf ⟨43, 128⟩))))
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨27, 80⟩) (RTree.leaf ⟨217, 640⟩)) (RTree.node (RTree.leaf ⟨109, 320⟩) (RTree.leaf ⟨219, 640⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨11, 32⟩) (RTree.leaf ⟨221, 640⟩)) (RTree.node (RTree.leaf ⟨111, 320⟩) (RTree.leaf ⟨223, 640⟩)))))))
      (RTree.node
        (RTree.node
          (RTree.node
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨7, 20⟩) (RTree.leaf ⟨45, 128⟩)) (RTree.node (RTree.leaf ⟨113, 320⟩) (RTree.leaf ⟨8215, 23258⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨227, 640⟩) (RTree.leaf ⟨57, 160⟩)) (RTree.node (RTree.leaf ⟨229, 640⟩) (RTree.leaf ⟨23, 64⟩))))
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨231, 640⟩) (RTree.leaf ⟨29, 80⟩)) (RTree.node (RTree.leaf ⟨233, 640⟩) (RTree.leaf ⟨117, 320⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨47, 128⟩) (RTree.leaf ⟨59, 160⟩)) (RTree.node (RTree.leaf ⟨237, 640⟩) (RTree.leaf ⟨119, 320⟩)))))
          (RTree.node
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨239, 640⟩) (RTree.leaf ⟨3, 8⟩)) (RTree.node (RTree.leaf ⟨241, 640⟩) (RTree.leaf ⟨121, 320⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨243, 640⟩) (RTree.leaf ⟨61, 160⟩)) (RTree.node (RTree.leaf ⟨49, 128⟩) (RTree.leaf ⟨123, 320⟩))))
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨247, 640⟩) (RTree.leaf ⟨31, 80⟩)) (RTree.node (RTree.leaf ⟨249, 640⟩) (RTree.leaf ⟨25, 64⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨251, 640⟩) (RTree.leaf ⟨63, 160⟩)) (RTree.node (RTree.leaf ⟨253, 640⟩) (RTree.leaf ⟨127, 320⟩))))))
        (RTree.node
          (RTree.node
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨51, 128⟩) (RTree.leaf ⟨2, 5⟩)) (RTree.node (RTree.leaf ⟨257, 640⟩) (RTree.leaf ⟨129, 320⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨259, 640⟩) (RTree.leaf ⟨13, 32⟩)) (RTree.node (RTree.leaf ⟨261, 640⟩) (RTree.leaf ⟨131, 320⟩))))
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨263, 640⟩) (RTree.leaf ⟨33, 80⟩)) (RTree.node (RTree.leaf ⟨53, 128⟩) (RTree.leaf ⟨133, 320⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨267, 640⟩) (RTree.leaf ⟨67, 160⟩)) (RTree.node (RTree.leaf ⟨269, 640⟩) (RTree.leaf ⟨27, 64⟩)))))
          (RTree.node
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨271, 640⟩) (RTree.leaf ⟨17, 40⟩)) (RTree.node (RTree.leaf ⟨273, 640⟩) (RTree.leaf ⟨137, 320⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨55, 128⟩) (RTree.leaf ⟨69, 160⟩)) (RTree.node (RTree.leaf ⟨277, 640⟩) (RTree.leaf ⟨139, 320⟩))))
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨279, 640⟩) (RTree.leaf ⟨7, 16⟩)) (RTree.node (RTree.leaf ⟨281, 640⟩) (RTree.leaf ⟨141, 320⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨283, 640⟩) (RTree.leaf ⟨71, 160⟩)) (RTree.node (RTree.leaf ⟨57, 128⟩) (RTree.leaf ⟨143, 320⟩))))))))
    (RTree.node
      (RTree.node
        (RTree.node
          (RTree.node
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨287, 640⟩) (RTree.leaf ⟨9, 20⟩)) (RTree.node (RTree.leaf ⟨289, 640⟩) (RTree.leaf ⟨29, 64⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨291, 640⟩) (RTree.leaf ⟨73, 160⟩)) (RTree.node (RTree.leaf ⟨293, 640⟩) (RTree.leaf ⟨147, 320⟩))))
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨59, 128⟩) (RTree.leaf ⟨37, 80⟩)) (RTree.node (RTree.leaf ⟨297, 640⟩) (RTree.leaf ⟨149, 320⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨299, 640⟩) (RTree.leaf ⟨15, 32⟩)) (RTree.node (RTree.leaf ⟨301, 640⟩) (RTree.leaf ⟨151, 320⟩)))))
          (RTree.node
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨303, 640⟩) (RTree.leaf ⟨19, 40⟩)) (RTree.node (RTree.leaf ⟨61, 128⟩) (RTree.leaf ⟨153, 320⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨307, 640⟩) (RTree.leaf ⟨77, 160⟩)) (RTree.node (RTree.leaf ⟨309, 640⟩) (RTree.leaf ⟨31, 64⟩))))
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨311, 640⟩) (RTree.leaf ⟨39, 80⟩)) (RTree.node (RTree.leaf ⟨313, 640⟩) (RTree.leaf ⟨157, 320⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨63, 128⟩) (RTree.leaf ⟨79, 160⟩)) (RTree.node (RTree.leaf ⟨317, 640⟩) (RTree.leaf ⟨159, 320⟩))))))
        (RTree.node
          (RTree.node
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨319, 640⟩) (RTree.leaf ⟨1, 2⟩)) (RTree.node (RTree.leaf ⟨321, 640⟩) (RTree.leaf ⟨161, 320⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨323, 640⟩) (RTree.leaf ⟨81, 160⟩)) (RTree.node (RTree.leaf ⟨65, 128⟩) (RTree.leaf ⟨163, 320⟩))))
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨327, 640⟩) (RTree.leaf ⟨41, 80⟩)) (RTree.node (RTree.leaf ⟨329, 640⟩) (RTree.leaf ⟨33, 64⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨331, 640⟩) (RTree.leaf ⟨83, 160⟩)) (RTree.node (RTree.leaf ⟨333, 640⟩) (RTree.leaf ⟨167, 320⟩)))))
          (RTree.node
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨67, 128⟩) (RTree.leaf ⟨21, 40⟩)) (RTree.node (RTree.leaf ⟨337, 640⟩) (RTree.leaf ⟨169, 320⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨339, 640⟩) (RTree.leaf ⟨17, 32⟩)) (RTree.node (RTree.leaf ⟨341, 640⟩) (RTree.leaf ⟨171, 320⟩))))
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨343, 640⟩) (RTree.leaf ⟨43, 80⟩)) (RTree.node (RTree.leaf ⟨69, 128⟩) (RTree.leaf ⟨173, 320⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨347, 640⟩) (RTree.leaf ⟨87, 160⟩)) (RTree.node (RTree.leaf ⟨349, 640⟩) (RTree.leaf ⟨35, 64⟩)))))))
      (RTree.node
        (RTree.node
          (RTree.node
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨351, 640⟩) (RTree.leaf ⟨11, 20⟩)) (RTree.node (RTree.leaf ⟨353, 640⟩) (RTree.leaf ⟨177, 320⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨71, 128⟩) (RTree.leaf ⟨89, 160⟩)) (RTree.node (RTree.leaf ⟨357, 640⟩) (RTree.leaf ⟨179, 320⟩))))
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨359, 640⟩) (RTree.leaf ⟨9, 16⟩)) (RTree.node (RTree.leaf ⟨361, 640⟩) (RTree.leaf ⟨181, 320⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨363, 640⟩) (RTree.leaf ⟨13215, 23258⟩)) (RTree.node (RTree.leaf ⟨91, 160⟩) (RTree.leaf ⟨73, 128⟩)))))
          (RTree.node
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨183, 320⟩) (RTree.leaf ⟨367, 640⟩)) (RTree.node (RTree.leaf ⟨23, 40⟩) (RTree.leaf ⟨369, 640⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨37, 64⟩) (RTree.leaf ⟨371, 640⟩)) (RTree.node (RTree.leaf ⟨93, 160⟩) (RTree.leaf ⟨373, 640⟩))))
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨187, 320⟩) (RTree.leaf ⟨75, 128⟩)) (RTree.node (RTree.leaf ⟨47, 80⟩) (RTree.leaf ⟨377, 640⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨189, 320⟩) (RTree.leaf ⟨379, 640⟩)) (RTree.node (RTree.leaf ⟨19, 32⟩) (RTree.leaf ⟨381, 640⟩))))))
        (RTree.node
          (RTree.node
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨191, 320⟩) (RTree.leaf ⟨383, 640⟩)) (RTree.node (RTree.leaf ⟨3, 5⟩) (RTree.leaf ⟨77, 128⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨193, 320⟩) (RTree.leaf ⟨387, 640⟩)) (RTree.node (RTree.leaf ⟨97, 160⟩) (RTree.leaf ⟨389, 640⟩))))
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨39, 64⟩) (RTree.leaf ⟨391, 640⟩)) (RTree.node (RTree.leaf ⟨49, 80⟩) (RTree.leaf ⟨393, 640⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨197, 320⟩) (RTree.leaf ⟨79, 128⟩)) (RTree.node (RTree.leaf ⟨99, 160⟩) (RTree.leaf ⟨397, 640⟩)))))
          (RTree.node
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨199, 320⟩) (RTree.leaf ⟨399, 640⟩)) (RTree.node (RTree.leaf ⟨5, 8⟩) (RTree.leaf ⟨401, 640⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨201, 320⟩) (RTree.leaf ⟨403, 640⟩)) (RTree.node (RTree.leaf ⟨101, 160⟩) (RTree.leaf ⟨81, 128⟩))))
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨203, 320⟩) (RTree.leaf ⟨407, 640⟩)) (RTree.node (RTree.leaf ⟨51, 80⟩) (RTree.leaf ⟨409, 640⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨41, 64⟩) (RTree.leaf ⟨411, 640⟩)) (RTree.node (RTree.leaf ⟨103, 160⟩) (RTree.leaf ⟨413, 640⟩)))))))))
  (RTree.node
    (RTree.node
      (RTree.node
        (RTree.node
          (RTree.node
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨207, 320⟩) (RTree.leaf ⟨83, 128⟩)) (RTree.node (RTree.leaf ⟨13, 20⟩) (RTree.leaf ⟨417, 640⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨209, 320⟩) (RTree.leaf ⟨419, 640⟩)) (RTree.node (RTree.leaf ⟨21, 32⟩) (RTree.leaf ⟨421, 640⟩))))
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨211, 320⟩) (RTree.leaf ⟨423, 640⟩)) (RTree.node (RTree.leaf ⟨53, 80⟩) (RTree.leaf ⟨85, 128⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨213, 320⟩) (RTree.leaf ⟨427, 640⟩)) (RTree.node (RTree.leaf ⟨107, 160⟩) (RTree.leaf ⟨429, 640⟩)))))
          (RTree.node
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨43, 64⟩) (RTree.leaf ⟨431, 640⟩)) (RTree.node (RTree.leaf ⟨27, 40⟩) (RTree.leaf ⟨433, 640⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨217, 320⟩) (RTree.leaf ⟨87, 128⟩)) (RTree.node (RTree.leaf ⟨109, 160⟩) (RTree.leaf ⟨437, 640⟩))))
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨219, 320⟩) (RTree.leaf ⟨439, 640⟩)) (RTree.node (RTree.leaf ⟨11, 16⟩) (RTree.leaf ⟨441, 640⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨221, 320⟩) (RTree.leaf ⟨443, 640⟩)) (RTree.node (RTree.leaf ⟨111, 160⟩) (RTree.leaf ⟨89, 128⟩))))))
        (RTree.node
          (RTree.node
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨223, 320⟩) (RTree.leaf ⟨447, 640⟩)) (RTree.node (RTree.leaf ⟨7, 10⟩) (RTree.leaf ⟨449, 640⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨45, 64⟩) (RTree.leaf ⟨451, 640⟩)) (RTree.node (RTree.leaf ⟨113, 160⟩) (RTree.leaf ⟨453, 640⟩))))
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨227, 320⟩) (RTree.leaf ⟨91, 128⟩)) (RTree.node (RTree.leaf ⟨57, 80⟩) (RTree.leaf ⟨457, 640⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨229, 320⟩) (RTree.leaf ⟨459, 640⟩)) (RTree.node (RTree.leaf ⟨23, 32⟩) (RTree.leaf ⟨461, 640⟩)))))
          (RTree.node
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨231, 320⟩) (RTree.leaf ⟨463, 640⟩)) (RTree.node (RTree.leaf ⟨29, 40⟩) (RTree.leaf ⟨93, 128⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨233, 320⟩) (RTree.leaf ⟨467, 640⟩)) (RTree.node (RTree.leaf ⟨117, 160⟩) (RTree.leaf ⟨469, 640⟩))))
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨47, 64⟩) (RTree.leaf ⟨471, 640⟩)) (RTree.node (RTree.leaf ⟨59, 80⟩) (RTree.leaf ⟨473, 640⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨237, 320⟩) (RTree.leaf ⟨95, 128⟩)) (RTree.node (RTree.leaf ⟨119, 160⟩) (RTree.leaf ⟨477, 640⟩)))))))
      (RTree.node
        (RTree.node
          (RTree.node
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨239, 320⟩) (RTree.leaf ⟨479, 640⟩)) (RTree.node (RTree.leaf ⟨3, 4⟩) (RTree.leaf ⟨0, 1⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩))))
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)))))
          (RTree.node
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩))))
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩))))))
        (RTree.node
          (RTree.node
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩))))
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)))))
          (RTree.node
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩))))
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩))))))))
    (RTree.node
      (RTree.node
        (RTree.node
          (RTree.node
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩))))
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)))))
          (RTree.node
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩))))
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩))))))
        (RTree.node
          (RTree.node
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩))))
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)))))
          (RTree.node
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩))))
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)))))))
      (RTree.node
        (RTree.node
          (RTree.node
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩))))
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)))))
          (RTree.node
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩))))
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩))))))
        (RTree.node
          (RTree.node
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩))))
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)))))
          (RTree.node
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩))))
            (RTree.node
              (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)))
              (RTree.node (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)) (RTree.node (RTree.leaf ⟨0, 1⟩) (RTree.leaf ⟨0, 1⟩)))))))))
def getCutLow (j : Nat) : RRat := RTree.get 8 cutsLowTree j
def getCutHi (j : Nat) : RRat := RTree.get 9 cutsHiTree j

def AUX_SCALE : Nat := 1000000000000000

def floorScaled (r : RRat) : Int :=
  Int.fdiv (r.num * (AUX_SCALE : Int)) (r.den : Int)

def auxLowCell (wa wb : RRat) : RRat :=
  let ua := RRat.add u0 (RRat.mul u1 wa)
  let ub := RRat.add u0 (RRat.mul u1 wb)
  if RRat.ble wb q_eighth then
    let la := RRat.bmax RRat.zero (RRat.sub ua q_quarter)
    let lb := RRat.bmax RRat.zero (RRat.sub ub q_quarter)
    let main2 := RRat.mul (RRat.ofInt 2) (trapEwLower wa wb la lb ua ub)
    let wm := RRat.mul (RRat.add wa wb) ⟨1, 2⟩
    let nra := RRat.bmin (RRat.sub ua (notchTangentAt wm wa)) q_quarter
    let nrb := RRat.bmin (RRat.sub ub (notchTangentAt wm wb)) q_quarter
    let notchPart :=
      if RRat.ble la nra && RRat.ble lb nrb && (RRat.blt la nra || RRat.blt lb nrb) then
        trapEwLower wa wb la lb nra nrb
      else RRat.zero
    RRat.add main2 notchPart
  else
    let la := RRat.sub ua (skylineAt wa)
    let lb := RRat.sub ub (skylineAt wb)
    RRat.mul (RRat.ofInt 2) (trapEwLower wa wb la lb ua ub)

def checkPartitions : Bool :=
  (getCutLow 0 == RRat.zero) &&
  (getCutLow (nCutsLow - 1) == q_quarter) &&
  allRange (fun j => RRat.blt (getCutLow j) (getCutLow (j + 1))) 10 0 (nCutsLow - 1) &&
  (getCutHi 0 == q_quarter) &&
  (getCutHi (nCutsHi - 1) == q_3q) &&
  allRange (fun j => RRat.blt (getCutHi j) (getCutHi (j + 1))) 10 0 (nCutsHi - 1) &&
  -- Verify every structural breakpoint is present in the partitions
  let w_u25 := RRat.div (RRat.sub q_quarter u0) u1
  let wh0  := RRat.sub q_half (RRat.div u0 u1)
  let wh25 := RRat.add q_half (RRat.div (RRat.sub q_quarter u0) u1)
  let hasLow (target : RRat) : Bool := !allRange (fun j => getCutLow j != target) 10 0 nCutsLow
  let hasHi (target : RRat) : Bool := !allRange (fun j => getCutHi j != target) 10 0 nCutsHi
  hasLow q_eighth && hasLow w_u25 && hasLow ⟨11, 80⟩ && hasLow ⟨3, 20⟩ && hasLow ⟨4, 25⟩ &&
  hasHi wh0 && hasHi wh25

def auxLowerScaled : Int :=
  sumRange (fun j => floorScaled (auxLowCell (getCutLow j) (getCutLow (j + 1)))) 10 0 (nCutsLow - 1) +
  sumRange (fun j => floorScaled (trapEhLower (getCutHi j) (getCutHi (j + 1)))) 10 0 (nCutsHi - 1)

def checkFG : Bool :=
  RRat.ble (RRat.mul lam_cert F_q) G_q &&
  RRat.ble (RRat.mul lam_cert G_q) (RRat.ofFrac auxLowerScaled AUX_SCALE)

def checkSkylineAndState : Bool :=
  let s0 := RRat.div (RRat.sub (RRat.ofFrac 2275 10000) (RRat.ofFrac 2117 10000))
                     (RRat.sub ⟨11, 80⟩ ⟨1, 8⟩)
  let s1 := RRat.div (RRat.sub (RRat.ofFrac 2408 10000) (RRat.ofFrac 2275 10000))
                     (RRat.sub ⟨3, 20⟩ ⟨11, 80⟩)
  let s2 := RRat.div (RRat.sub q_quarter (RRat.ofFrac 2408 10000))
                     (RRat.sub ⟨4, 25⟩ ⟨3, 20⟩)
  let sLo := RRat.ofFrac 8 100
  let sHi := RRat.ofFrac 18 100
  let qMin := RRat.sub sLo sM_q4
  let qMax := RRat.add sHi sM_q4
  let v1 := RRat.sub c0 (RRat.mul c1 qMin)
  let v2 := RRat.sub c0 (RRat.mul c1 qMax)
  let v3 := RRat.sub a0 (RRat.mul a1 q_quarter)
  let v4 := RRat.add a0 (RRat.mul a1 q_quarter)
  RRat.ble s1 s0 && RRat.ble s2 s1 && RRat.ble RRat.zero s2 &&
  RRat.ble sLo v1 && RRat.ble v1 sHi &&
  RRat.ble sLo v2 && RRat.ble v2 sHi &&
  RRat.ble sLo v3 && RRat.ble v3 sHi &&
  RRat.ble sLo v4 && RRat.ble v4 sHi &&
  RRat.ble u0 q_quarter &&
  RRat.ble (RRat.sub (RRat.add u0 (RRat.mul u1 q_eighth)) q_quarter) (RRat.ofFrac 2117 10000)

/-- Pure-kernel certification of ALL 6 components (prefix sums, skyline/state, partitions, L, H, F/G/aux)
    with ZERO `native_decide` and ZERO Mathlib! -/
theorem m09_prefs_exact : checkPrefs = true := by decide
theorem m09_skyline_and_state_ok : checkSkylineAndState = true := by decide
theorem m09_partitions_exact : checkPartitions = true := by decide

set_option maxHeartbeats 8000000 in
theorem m09_all_L_cells_certified : checkAllL = true := by decide

set_option maxHeartbeats 16000000 in
theorem m09_all_H_cells_certified : checkAllH = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem m09_fg_aux_certified : checkFG = true := by decide

end Wave8Crowns.DropAffineCert
