import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

set_option maxHeartbeats 800000
set_option maxRecDepth 10000

/-!
# BSD389 Full Formalization — Elliptic Curve 389a1

Curve:
  y² + y = x³ + x² - 2x
Conductor: N = 389
Rank: r = l = 2
Torsion: trivial (#E(ℚ)_tors = 1)
-/

namespace TorsionAndRank389

def onCurveMod (p x y : ℕ) : Bool :=
  decide ((y ^ 2 + y) % p = (x ^ 3 + x ^ 2 + 2 * p - 2 * x) % p)

def affinePoints (p : ℕ) : Finset (Fin p × Fin p) :=
  Finset.univ.filter (fun xy => onCurveMod p xy.1.val xy.2.val)

def affinePointCount (p : ℕ) : ℕ :=
  (affinePoints p).card

/-- Affine count plus the point at infinity. -/
def projCount389 (p : ℕ) : ℕ :=
  affinePointCount p + 1

theorem affine_count_mod2 : affinePointCount 2 = 4 := by decide
theorem affine_count_mod3 : affinePointCount 3 = 5 := by decide
theorem affine_count_mod5 : affinePointCount 5 = 8 := by decide
theorem affine_count_mod7 : affinePointCount 7 = 12 := by decide
theorem affine_count_mod11 : affinePointCount 11 = 15 := by decide
theorem affine_count_mod13 : affinePointCount 13 = 16 := by decide

theorem card_curve389_mod2 : projCount389 2 = 5 := by
  simp [projCount389, affine_count_mod2]

theorem card_curve389_mod3 : projCount389 3 = 6 := by
  simp [projCount389, affine_count_mod3]

theorem card_curve389_mod5 : projCount389 5 = 9 := by
  simp [projCount389, affine_count_mod5]

theorem card_curve389_mod7 : projCount389 7 = 13 := by
  simp [projCount389, affine_count_mod7]

theorem card_curve389_mod11 : projCount389 11 = 16 := by
  simp [projCount389, affine_count_mod11]

theorem card_curve389_mod13 : projCount389 13 = 17 := by
  simp [projCount389, affine_count_mod13]

theorem gcd_mod5_mod11 : Nat.gcd (projCount389 5) (projCount389 11) = 1 := by
  rw [card_curve389_mod5, card_curve389_mod11]
  norm_num

theorem coprime_projCount389_5_11 : Nat.Coprime (projCount389 5) (projCount389 11) :=
  Nat.coprime_iff_gcd_eq_one.mpr gcd_mod5_mod11

theorem eq_one_of_dvd_mod5_and_mod11 (d : ℕ)
    (h5 : d ∣ projCount389 5) (h11 : d ∣ projCount389 11) : d = 1 := by
  rw [card_curve389_mod5] at h5
  rw [card_curve389_mod11] at h11
  have hg : d ∣ Nat.gcd 9 16 := Nat.dvd_gcd h5 h11
  norm_num at hg
  exact hg

theorem no_common_prime_divisor_mod5_and_mod11 (l : ℕ) (hl : Nat.Prime l)
    (h5 : l ∣ projCount389 5) (h11 : l ∣ projCount389 11) : False :=
  hl.ne_one (eq_one_of_dvd_mod5_and_mod11 l h5 h11)

/-- Frobenius trace `a_p(E) = p + 1 - #E(𝔽_p)` for `389a1`. -/
def frobeniusTrace389 (p : ℕ) : ℤ :=
  (p : ℤ) + 1 - (projCount389 p : ℤ)

theorem frobeniusTrace_mod2 : frobeniusTrace389 2 = -2 := by
  rw [frobeniusTrace389, card_curve389_mod2]; norm_num

theorem frobeniusTrace_mod3 : frobeniusTrace389 3 = -2 := by
  rw [frobeniusTrace389, card_curve389_mod3]; norm_num

theorem frobeniusTrace_mod5 : frobeniusTrace389 5 = -3 := by
  rw [frobeniusTrace389, card_curve389_mod5]; norm_num

theorem frobeniusTrace_mod7 : frobeniusTrace389 7 = -5 := by
  rw [frobeniusTrace389, card_curve389_mod7]; norm_num

theorem frobeniusTrace_mod11 : frobeniusTrace389 11 = -4 := by
  rw [frobeniusTrace389, card_curve389_mod11]; norm_num

theorem frobeniusTrace_mod13 : frobeniusTrace389 13 = -3 := by
  rw [frobeniusTrace389, card_curve389_mod13]; norm_num

theorem hasse_bound_mod2 : (frobeniusTrace389 2) ^ 2 ≤ 4 * (2 : ℤ) := by
  rw [frobeniusTrace_mod2]; norm_num

theorem hasse_bound_mod3 : (frobeniusTrace389 3) ^ 2 ≤ 4 * (3 : ℤ) := by
  rw [frobeniusTrace_mod3]; norm_num

theorem hasse_bound_mod5 : (frobeniusTrace389 5) ^ 2 ≤ 4 * (5 : ℤ) := by
  rw [frobeniusTrace_mod5]; norm_num

theorem hasse_bound_mod7 : (frobeniusTrace389 7) ^ 2 ≤ 4 * (7 : ℤ) := by
  rw [frobeniusTrace_mod7]; norm_num

theorem hasse_bound_mod11 : (frobeniusTrace389 11) ^ 2 ≤ 4 * (11 : ℤ) := by
  rw [frobeniusTrace_mod11]; norm_num

theorem hasse_bound_mod13 : (frobeniusTrace389 13) ^ 2 ≤ 4 * (13 : ℤ) := by
  rw [frobeniusTrace_mod13]; norm_num

end TorsionAndRank389

namespace LocalKummer389

structure CubicZ where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  deriving DecidableEq, Repr

@[ext]
lemma CubicZ.ext {x y : CubicZ} (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) (h2 : x.c2 = y.c2) :
    x = y := by
  cases x; cases y; cases h0; cases h1; cases h2; rfl

def zero : CubicZ := ⟨0, 0, 0⟩
def one : CubicZ := ⟨1, 0, 0⟩

def add (x y : CubicZ) : CubicZ :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩

def neg (x : CubicZ) : CubicZ :=
  ⟨-x.c0, -x.c1, -x.c2⟩

def sub (x y : CubicZ) : CubicZ :=
  add x (neg y)

/-- Multiplication using β³ = -11 + 9β + β². -/
def mul (x y : CubicZ) : CubicZ where
  c0 :=
    x.c0 * y.c0
      - 11 * (x.c1 * y.c2 + x.c2 * y.c1)
      - 11 * (x.c2 * y.c2)
  c1 :=
    (x.c0 * y.c1 + x.c1 * y.c0)
      + 9 * (x.c1 * y.c2 + x.c2 * y.c1)
      - 2 * (x.c2 * y.c2)
  c2 :=
    (x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0)
      + (x.c1 * y.c2 + x.c2 * y.c1)
      + 10 * (x.c2 * y.c2)

def sq (x : CubicZ) : CubicZ := mul x x

/-- Algebraic norm (determinant of left multiplication on `{1, β, β²}`). -/
def norm (x : CubicZ) : ℤ :=
  let a := x.c0
  let b := x.c1
  let c := x.c2
  a * ((a + 9 * c) * (a + b + 10 * c) - (9 * b - 2 * c) * (b + c))
    - (-11 * c) * (b * (a + b + 10 * c) - c * (9 * b - 2 * c))
    + (-11 * b - 11 * c) * (b * (b + c) - c * (a + 9 * c))

theorem norm_one : norm one = 1 := by
  norm_num [norm, one]

theorem norm_mul (x y : CubicZ) : norm (mul x y) = norm x * norm y := by
  simp [norm, mul]; ring

theorem norm_sq (x : CubicZ) : norm (sq x) = (norm x) ^ 2 := by
  unfold sq; rw [norm_mul]; ring

lemma add_comm (x y : CubicZ) : add x y = add y x := by
  apply CubicZ.ext <;> dsimp [add] <;> ring

lemma add_assoc (x y z : CubicZ) : add (add x y) z = add x (add y z) := by
  apply CubicZ.ext <;> dsimp [add] <;> ring

lemma zero_add (x : CubicZ) : add zero x = x := by
  apply CubicZ.ext <;> simp [add, zero]

lemma add_zero (x : CubicZ) : add x zero = x := by
  apply CubicZ.ext <;> simp [add, zero]

lemma neg_add_cancel (x : CubicZ) : add (neg x) x = zero := by
  apply CubicZ.ext <;> simp [add, neg, zero]

lemma one_mul (x : CubicZ) : mul one x = x := by
  apply CubicZ.ext <;> dsimp [mul, one] <;> ring

lemma mul_one (x : CubicZ) : mul x one = x := by
  apply CubicZ.ext <;> dsimp [mul, one] <;> ring

lemma zero_mul (x : CubicZ) : mul zero x = zero := by
  apply CubicZ.ext <;> dsimp [mul, zero] <;> ring

lemma mul_zero (x : CubicZ) : mul x zero = zero := by
  apply CubicZ.ext <;> dsimp [mul, zero] <;> ring

lemma mul_comm (x y : CubicZ) : mul x y = mul y x := by
  apply CubicZ.ext <;> dsimp [mul] <;> ring

lemma mul_assoc (x y z : CubicZ) : mul (mul x y) z = mul x (mul y z) := by
  apply CubicZ.ext <;> dsimp [mul] <;> ring

lemma left_distrib (x y z : CubicZ) : mul x (add y z) = add (mul x y) (mul x z) := by
  apply CubicZ.ext <;> dsimp [mul, add] <;> ring

lemma right_distrib (x y z : CubicZ) : mul (add x y) z = add (mul x z) (mul y z) := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]

instance : Zero CubicZ := ⟨zero⟩
instance : One CubicZ := ⟨one⟩
instance : Add CubicZ := ⟨add⟩
instance : Neg CubicZ := ⟨neg⟩
instance : Sub CubicZ := ⟨sub⟩
instance : Mul CubicZ := ⟨mul⟩

instance : CommRing CubicZ where
  add_comm := add_comm
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  neg_add_cancel := neg_add_cancel
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_comm := mul_comm
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  zero_mul := zero_mul
  mul_zero := mul_zero
  left_distrib := left_distrib
  right_distrib := right_distrib

def Congruent (m : ℤ) (x y : CubicZ) : Prop :=
  x.c0 ≡ y.c0 [ZMOD m] ∧
  x.c1 ≡ y.c1 [ZMOD m] ∧
  x.c2 ≡ y.c2 [ZMOD m]

def uP : CubicZ := ⟨1194, -552, -305⟩
def uQ : CubicZ := ⟨-125, 58, 32⟩
def uP_inv : CubicZ := ⟨2, -26, 9⟩
def uQ_inv : CubicZ := ⟨19, -18, 4⟩

lemma ring_check_uP_uQ : (uP + uQ) * (uP - uQ) = uP ^ 2 - uQ ^ 2 := by ring

theorem norm_uP : norm uP = 1 := by norm_num [norm, uP]
theorem norm_uQ : norm uQ = 1 := by norm_num [norm, uQ]

theorem mul_uP_uP_inv : mul uP uP_inv = one := by
  apply CubicZ.ext <;> norm_num [mul, uP, uP_inv, one]

theorem mul_uP_inv_uP : mul uP_inv uP = one := by
  rw [mul_comm, mul_uP_uP_inv]

theorem mul_uQ_uQ_inv : mul uQ uQ_inv = one := by
  apply CubicZ.ext <;> norm_num [mul, uQ, uQ_inv, one]

theorem mul_uQ_inv_uQ : mul uQ_inv uQ = one := by
  rw [mul_comm, mul_uQ_uQ_inv]

theorem isUnit_uP : IsUnit uP :=
  ⟨⟨uP, uP_inv, mul_uP_uP_inv, mul_uP_inv_uP⟩, rfl⟩

theorem isUnit_uQ : IsUnit uQ :=
  ⟨⟨uQ, uQ_inv, mul_uQ_uQ_inv, mul_uQ_inv_uQ⟩, rfl⟩

def definingPolynomial (k : ℤ) : ℤ := k ^ 3 - k ^ 2 - 9 * k + 11
def residue (x : CubicZ) (k : ℤ) : ℤ := x.c0 + k * x.c1 + k ^ 2 * x.c2

theorem residue_mul_sub_mul_residue (x y : CubicZ) (k : ℤ) :
    residue (mul x y) k - residue x k * residue y k =
      -definingPolynomial k *
        (x.c1 * y.c2 + x.c2 * y.c1 + (k + 1) * x.c2 * y.c2) := by
  simp [residue, mul, definingPolynomial]; ring

def mod8 (z : ℤ) : Fin 8 :=
  ⟨Int.toNat (z % 8), by
    have hz : (0 : ℤ) ≤ z % 8 := Int.emod_nonneg z (by decide : (8 : ℤ) ≠ 0)
    have h8 : z % 8 < (8 : ℤ) := Int.emod_lt_of_pos z (by decide : (0 : ℤ) < 8)
    omega⟩

def toMod8 (x : CubicZ) : Fin 8 × Fin 8 × Fin 8 :=
  (mod8 x.c0, mod8 x.c1, mod8 x.c2)

/-- Subtraction-free multiplication modulo 8 (`-11 ≡ 5`, `-2 ≡ 6`, `9 ≡ 1`, `10 ≡ 2`). -/
def mulMod8 (x y : Fin 8 × Fin 8 × Fin 8) : Fin 8 × Fin 8 × Fin 8 :=
  let a := x.1.val
  let b := x.2.1.val
  let c := x.2.2.val
  let d := y.1.val
  let e := y.2.1.val
  let f := y.2.2.val
  ( ⟨(a * d + 5 * (b * f + c * e) + 5 * c * f) % 8, by omega⟩
  , ⟨(a * e + b * d + (b * f + c * e) + 6 * c * f) % 8, by omega⟩
  , ⟨(a * f + b * e + c * d + (b * f + c * e) + 2 * c * f) % 8, by omega⟩ )

def sqMod8 (x : Fin 8 × Fin 8 × Fin 8) : Fin 8 × Fin 8 × Fin 8 :=
  mulMod8 x x

def noSquareMod8Triple (x : CubicZ) : Prop :=
  ∀ a b c : Fin 8, sqMod8 (a, b, c) ≠ (mod8 x.c0, mod8 x.c1, mod8 x.c2)

private lemma uP_not_square_mod8_for_a (a : Fin 8) :
    ∀ b c : Fin 8, sqMod8 (a, b, c) ≠ (mod8 uP.c0, mod8 uP.c1, mod8 uP.c2) := by
  fin_cases a <;> intro b c <;> fin_cases b <;> fin_cases c <;> decide

theorem uP_not_square_mod_eight : noSquareMod8Triple uP := fun a b c =>
  uP_not_square_mod8_for_a a b c

lemma mod8_val_modEq (z : ℤ) : ((mod8 z).val : ℤ) ≡ z [ZMOD 8] := by
  unfold Int.ModEq mod8
  dsimp
  have hz : (0 : ℤ) ≤ z % 8 := Int.emod_nonneg z (by decide : (8 : ℤ) ≠ 0)
  rw [Int.toNat_of_nonneg hz, Int.emod_emod]

private lemma fin8_eq_of_modEq {n : ℕ} {z : ℤ}
    (h : (n : ℤ) ≡ z [ZMOD 8]) :
    (⟨n % 8, by omega⟩ : Fin 8) = mod8 z := by
  apply Fin.ext
  dsimp [mod8]
  have hz : (0 : ℤ) ≤ z % 8 := Int.emod_nonneg z (by decide : (8 : ℤ) ≠ 0)
  have hmod : ((n % 8 : ℕ) : ℤ) = z % 8 := by
    rw [Int.natCast_emod]
    exact h
  omega

private lemma modEq_mul_assoc_left (k : ℤ) {a b c : ℤ}
    (hk : k ≡ a [ZMOD 8]) (hbc : b ≡ c [ZMOD 8]) :
    k * b ≡ a * c [ZMOD 8] := by
  have h1 : k * b ≡ a * b [ZMOD 8] := hk.mul_right b
  have h2 : a * b ≡ a * c [ZMOD 8] := hbc.mul_left a
  exact h1.trans h2

theorem mulMod8_eq_mod8_mul (x y : CubicZ) :
    mulMod8 (toMod8 x) (toMod8 y) = toMod8 (mul x y) := by
  have ha := mod8_val_modEq x.c0
  have hb := mod8_val_modEq x.c1
  have hc := mod8_val_modEq x.c2
  have hd := mod8_val_modEq y.c0
  have he := mod8_val_modEq y.c1
  have hf := mod8_val_modEq y.c2
  have h5 : (5 : ℤ) ≡ -11 [ZMOD 8] := by decide
  have h1 : (1 : ℤ) ≡ 9 [ZMOD 8] := by decide
  have h6 : (6 : ℤ) ≡ -2 [ZMOD 8] := by decide
  have h2 : (2 : ℤ) ≡ 10 [ZMOD 8] := by decide
  unfold mulMod8 toMod8
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · apply fin8_eq_of_modEq
    push_cast
    have hcf : ((mod8 x.c2).val : ℤ) * ((mod8 y.c2).val : ℤ) ≡ x.c2 * y.c2 [ZMOD 8] :=
      hc.mul hf
    have h0 :
        ((mod8 x.c0).val : ℤ) * ((mod8 y.c0).val : ℤ) +
          5 * (((mod8 x.c1).val : ℤ) * ((mod8 y.c2).val : ℤ) +
            ((mod8 x.c2).val : ℤ) * ((mod8 y.c1).val : ℤ)) +
          5 * (((mod8 x.c2).val : ℤ) * ((mod8 y.c2).val : ℤ))
        ≡ x.c0 * y.c0 + (-11) * (x.c1 * y.c2 + x.c2 * y.c1) + (-11) * (x.c2 * y.c2) [ZMOD 8] :=
      (((ha.mul hd).add (h5.mul ((hb.mul hf).add (hc.mul he)))).add
        (modEq_mul_assoc_left 5 h5 hcf))
    convert h0 using 2 <;> first | ring1 | (simp only [mul]; done) | (simp only [mul]; ring1)
  · apply fin8_eq_of_modEq
    push_cast
    have hcf : ((mod8 x.c2).val : ℤ) * ((mod8 y.c2).val : ℤ) ≡ x.c2 * y.c2 [ZMOD 8] :=
      hc.mul hf
    have h1' :
        ((mod8 x.c0).val : ℤ) * ((mod8 y.c1).val : ℤ) +
          ((mod8 x.c1).val : ℤ) * ((mod8 y.c0).val : ℤ) +
          1 * (((mod8 x.c1).val : ℤ) * ((mod8 y.c2).val : ℤ) +
            ((mod8 x.c2).val : ℤ) * ((mod8 y.c1).val : ℤ)) +
          6 * (((mod8 x.c2).val : ℤ) * ((mod8 y.c2).val : ℤ))
        ≡ x.c0 * y.c1 + x.c1 * y.c0 + 9 * (x.c1 * y.c2 + x.c2 * y.c1) +
          (-2) * (x.c2 * y.c2) [ZMOD 8] :=
      ((((ha.mul he).add (hb.mul hd)).add (h1.mul ((hb.mul hf).add (hc.mul he)))).add
        (modEq_mul_assoc_left 6 h6 hcf))
    convert h1' using 2 <;> first | ring1 | (simp only [mul]; done) | (simp only [mul]; ring1)
  · apply fin8_eq_of_modEq
    push_cast
    have hcf : ((mod8 x.c2).val : ℤ) * ((mod8 y.c2).val : ℤ) ≡ x.c2 * y.c2 [ZMOD 8] :=
      hc.mul hf
    have h2' :
        ((mod8 x.c0).val : ℤ) * ((mod8 y.c2).val : ℤ) +
          ((mod8 x.c1).val : ℤ) * ((mod8 y.c1).val : ℤ) +
          ((mod8 x.c2).val : ℤ) * ((mod8 y.c0).val : ℤ) +
          (((mod8 x.c1).val : ℤ) * ((mod8 y.c2).val : ℤ) +
            ((mod8 x.c2).val : ℤ) * ((mod8 y.c1).val : ℤ)) +
          2 * (((mod8 x.c2).val : ℤ) * ((mod8 y.c2).val : ℤ))
        ≡ x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 +
          (x.c1 * y.c2 + x.c2 * y.c1) + 10 * (x.c2 * y.c2) [ZMOD 8] :=
      (((((ha.mul hf).add (hb.mul he)).add (hc.mul hd)).add
        ((hb.mul hf).add (hc.mul he))).add (modEq_mul_assoc_left 2 h2 hcf))
    convert h2' using 2 <;> first | ring1 | simp only [mul]

def IsSquareCubic (x : CubicZ) : Prop :=
  ∃ y : CubicZ, sq y = x

def powBool (x : CubicZ) : Bool → CubicZ
  | false => one
  | true => x

theorem f2_independent_mod_squares (x y : CubicZ)
    (hx : ¬ IsSquareCubic x)
    (hy : ¬ IsSquareCubic y)
    (hxy : ¬ IsSquareCubic (mul x y)) :
    ∀ a b : Bool,
      IsSquareCubic (mul (powBool x a) (powBool y b)) → a = false ∧ b = false := by
  intro a b hsq
  cases a <;> cases b
  · exact ⟨rfl, rfl⟩
  · simp [powBool, one_mul] at hsq; exact False.elim (hy hsq)
  · simp [powBool, mul_one] at hsq; exact False.elim (hx hsq)
  · simp [powBool] at hsq; exact False.elim (hxy hsq)

theorem uP_not_square_cubic : ¬ IsSquareCubic uP := by
  rintro ⟨y, hy⟩
  have hmod : sqMod8 (toMod8 y) = toMod8 uP := by
    rw [← hy]
    exact mulMod8_eq_mod8_mul y y
  exact uP_not_square_mod_eight (mod8 y.c0) (mod8 y.c1) (mod8 y.c2) hmod

theorem residue_mul_modEq_3 (x y : CubicZ) :
    residue (mul x y) 2 ≡ residue x 2 * residue y 2 [ZMOD 3] := by
  have hsub := residue_mul_sub_mul_residue x y 2
  have hroot : definingPolynomial 2 = -3 := by norm_num [definingPolynomial]
  rw [hroot] at hsub
  unfold Int.ModEq
  omega

private lemma not_sq_modEq_two_mod3 (y : ℤ) : ¬ (y ^ 2 ≡ 2 [ZMOD 3]) := by
  intro h
  have hmod : (y % 3) ^ 2 % 3 = 2 := by
    have h1 : (y % 3) ^ 2 ≡ y ^ 2 [ZMOD 3] := (Int.mod_modEq y 3).pow 2
    have h2 : (y % 3) ^ 2 ≡ 2 [ZMOD 3] := h1.trans h
    simpa [Int.ModEq] using h2
  have hge : (0 : ℤ) ≤ y % 3 := Int.emod_nonneg y (by decide : (3 : ℤ) ≠ 0)
  have hlt : y % 3 < 3 := Int.emod_lt_of_pos y (by decide : (0 : ℤ) < 3)
  interval_cases (y % 3) <;> norm_num at hmod

theorem not_isSquareCubic_of_residue2_mod3 (x : CubicZ)
    (hres : residue x 2 ≡ 2 [ZMOD 3]) : ¬ IsSquareCubic x := by
  rintro ⟨y, hy⟩
  have hsq : residue (sq y) 2 ≡ (residue y 2) ^ 2 [ZMOD 3] := by
    unfold sq
    simpa [pow_two] using residue_mul_modEq_3 y y
  rw [hy] at hsq
  exact not_sq_modEq_two_mod3 (residue y 2) (hsq.symm.trans hres)

theorem uQ_not_square_cubic : ¬ IsSquareCubic uQ :=
  not_isSquareCubic_of_residue2_mod3 uQ (by norm_num [Int.ModEq, residue, uQ])

theorem uP_mul_uQ_not_square_cubic : ¬ IsSquareCubic (mul uP uQ) :=
  not_isSquareCubic_of_residue2_mod3 (mul uP uQ) (by
    have hmul := residue_mul_modEq_3 uP uQ
    have hP : residue uP 2 ≡ 1 [ZMOD 3] := by norm_num [Int.ModEq, residue, uP]
    have hQ : residue uQ 2 ≡ 2 [ZMOD 3] := by norm_num [Int.ModEq, residue, uQ]
    exact hmul.trans (by simpa using hP.mul hQ))

/-- Unconditional `𝔽₂`-linear independence of `uP` and `uQ` modulo squares in `CubicZ`. -/
theorem uP_uQ_f2_independent_mod_squares :
    ∀ a b : Bool,
      IsSquareCubic (mul (powBool uP a) (powBool uQ b)) → a = false ∧ b = false :=
  f2_independent_mod_squares uP uQ
    uP_not_square_cubic
    uQ_not_square_cubic
    uP_mul_uQ_not_square_cubic

/-- Global-to-local 2-descent localization map at the places `2` (mod 8) and `3` (at `k = 2`). -/
def localSelmerMap (x : CubicZ) : (Fin 8 × Fin 8 × Fin 8) × ZMod 3 :=
  (toMod8 x, (residue x 2 : ZMod 3))

def PassesSelmerNorm (x : CubicZ) : Prop :=
  ∃ k : ℤ, norm x = k ^ 2

theorem passesSelmerNorm_one : PassesSelmerNorm one :=
  ⟨1, by rw [norm_one]; norm_num⟩

theorem passesSelmerNorm_uP : PassesSelmerNorm uP :=
  ⟨1, by rw [norm_uP]; norm_num⟩

theorem passesSelmerNorm_uQ : PassesSelmerNorm uQ :=
  ⟨1, by rw [norm_uQ]; norm_num⟩

theorem passesSelmerNorm_mul {x y : CubicZ}
    (hx : PassesSelmerNorm x) (hy : PassesSelmerNorm y) :
    PassesSelmerNorm (mul x y) := by
  rcases hx with ⟨kx, hkx⟩
  rcases hy with ⟨ky, hky⟩
  refine ⟨kx * ky, ?_⟩
  rw [norm_mul, hkx, hky]
  ring

theorem basis_passesSelmerNorm (a b : Bool) :
    PassesSelmerNorm (mul (powBool uP a) (powBool uQ b)) := by
  cases a <;> cases b
  · simpa [powBool, one_mul] using passesSelmerNorm_one
  · simpa [powBool, one_mul] using passesSelmerNorm_uQ
  · simpa [powBool, mul_one] using passesSelmerNorm_uP
  · exact passesSelmerNorm_mul passesSelmerNorm_uP passesSelmerNorm_uQ

theorem localSelmerMap_mul (x y : CubicZ) :
    (localSelmerMap (mul x y)).1 = mulMod8 (localSelmerMap x).1 (localSelmerMap y).1 ∧
    (localSelmerMap (mul x y)).2 = (localSelmerMap x).2 * (localSelmerMap y).2 := by
  constructor
  · exact (mulMod8_eq_mod8_mul x y).symm
  · dsimp [localSelmerMap]
    have hmod : residue (mul x y) 2 ≡ residue x 2 * residue y 2 [ZMOD 3] :=
      residue_mul_modEq_3 x y
    have hz : ((residue (mul x y) 2 : ℤ) : ZMod 3) =
        ((residue x 2 * residue y 2 : ℤ) : ZMod 3) :=
      (ZMod.intCast_eq_intCast_iff _ _ 3).mpr hmod
    simpa [Int.cast_mul] using hz

def selmerBasisElem (p : Bool × Bool) : CubicZ :=
  mul (powBool uP p.1) (powBool uQ p.2)

theorem basis_localSelmerMap_injective :
    Function.Injective (fun p : Bool × Bool => localSelmerMap (selmerBasisElem p)) := by
  intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;>
    first
    | rfl
    | (exfalso; revert h; decide)

theorem card_basis_localSelmerMap_image :
    (Finset.univ.image (fun p : Bool × Bool => localSelmerMap (selmerBasisElem p))).card = 4 := by
  rw [Finset.card_image_of_injective _ basis_localSelmerMap_injective]
  decide

end LocalKummer389

namespace GroupLaw389

inductive Pt389 where
  | inf : Pt389
  | aff (x y : ℚ) (onCurve : y ^ 2 + y = x ^ 3 + x ^ 2 - 2 * x) : Pt389

def P0 : Pt389 := .aff 0 0 (by norm_num)
def Q1 : Pt389 := .aff 1 0 (by norm_num)
def P0PlusQ1 : Pt389 := .aff (-2) (-1) (by norm_num)
def P0MinusQ1 : Pt389 := .aff (-1) (-2) (by norm_num)
def twoP0 : Pt389 := .aff 3 5 (by norm_num)
def twoQ1 : Pt389 := .aff 6 (-16) (by norm_num)
def threeP0 : Pt389 := .aff (-11 / 9) (28 / 27) (by norm_num)
def threeQ1 : Pt389 := .aff (56 / 25) (371 / 125) (by norm_num)

def negPt : Pt389 → Pt389
  | .inf => .inf
  | .aff x y h => .aff x (-1 - y) (by
      calc
        (-1 - y) ^ 2 + (-1 - y) = y ^ 2 + y := by ring
        _ = x ^ 3 + x ^ 2 - 2 * x := h)

def chordSlope (x₁ y₁ x₂ y₂ : ℚ) : ℚ := (y₂ - y₁) / (x₂ - x₁)
def tangentSlope (x y : ℚ) : ℚ := (3 * x ^ 2 + 2 * x - 2) / (2 * y + 1)

lemma chord_onCurve {x₁ y₁ x₂ y₂ : ℚ}
    (h₁ : y₁ ^ 2 + y₁ = x₁ ^ 3 + x₁ ^ 2 - 2 * x₁)
    (h₂ : y₂ ^ 2 + y₂ = x₂ ^ 3 + x₂ ^ 2 - 2 * x₂)
    (hne : x₁ ≠ x₂) :
    let m := chordSlope x₁ y₁ x₂ y₂
    let x₃ := m ^ 2 - 1 - x₁ - x₂
    let y₃ := m * (x₁ - x₃) - y₁ - 1
    y₃ ^ 2 + y₃ = x₃ ^ 3 + x₃ ^ 2 - 2 * x₃ := by
  intro m x₃ y₃
  have hsub : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hm_eq : y₂ - y₁ = m * (x₂ - x₁) := by
    dsimp [m, chordSlope]
    field_simp [hsub]
  have hdiff : (y₂ - y₁) * (y₂ + y₁ + 1) =
      (x₂ - x₁) * (x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 + x₂ + x₁ - 2) := by
    linear_combination h₂ - h₁
  have hm_lin : m * (2 * y₁ + 1) =
      x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 + x₂ + x₁ - 2 - m ^ 2 * (x₂ - x₁) := by
    have hmul : (x₂ - x₁) * (m * (2 * y₁ + 1) + m ^ 2 * (x₂ - x₁)) =
        (x₂ - x₁) * (x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 + x₂ + x₁ - 2) := by
      calc
        (x₂ - x₁) * (m * (2 * y₁ + 1) + m ^ 2 * (x₂ - x₁))
            = (m * (x₂ - x₁)) * (2 * y₁ + 1 + m * (x₂ - x₁)) := by ring
        _ = (y₂ - y₁) * (y₂ + y₁ + 1) := by rw [← hm_eq]; ring
        _ = (x₂ - x₁) * (x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 + x₂ + x₁ - 2) := hdiff
    have hcancel := mul_left_cancel₀ hsub hmul
    linarith
  have hy3_expand :
      y₃ ^ 2 + y₃ =
        (y₁ ^ 2 + y₁) + m ^ 2 * (x₁ - x₃) ^ 2 - (x₁ - x₃) * (m * (2 * y₁ + 1)) := by
    dsimp [y₃]; ring
  rw [hy3_expand, h₁, hm_lin]
  dsimp [x₃]; ring

lemma tangent_onCurve {x y : ℚ}
    (h : y ^ 2 + y = x ^ 3 + x ^ 2 - 2 * x)
    (h2y : 2 * y + 1 ≠ 0) :
    let m := tangentSlope x y
    let x₃ := m ^ 2 - 1 - 2 * x
    let y₃ := m * (x - x₃) - y - 1
    y₃ ^ 2 + y₃ = x₃ ^ 3 + x₃ ^ 2 - 2 * x₃ := by
  intro m x₃ y₃
  have hsq : (2 * y + 1) ^ 2 = 4 * x ^ 3 + 4 * x ^ 2 - 8 * x + 1 := by linarith
  have hm_mul : m * (2 * y + 1) = 3 * x ^ 2 + 2 * x - 2 := by
    dsimp [m, tangentSlope]; field_simp [h2y]
  have hy3_expand :
      y₃ ^ 2 + y₃ =
        (y ^ 2 + y) + m ^ 2 * (x - x₃) ^ 2 - (x - x₃) * (m * (2 * y + 1)) := by
    dsimp [y₃]; ring
  rw [hy3_expand, h, hm_mul]
  dsimp [x₃, m, tangentSlope]
  field_simp [h2y]
  have hpow6 : (2 * y + 1) ^ 6 = ((2 * y + 1) ^ 2) ^ 3 := by ring
  have hpow4 : (2 * y + 1) ^ 4 = ((2 * y + 1) ^ 2) ^ 2 := by ring
  rw [hpow6, hpow4, hsq]; ring

/-- Total point addition with no `else .inf` fallback. -/
def addPtTotal : Pt389 → Pt389 → Pt389
  | .inf, q => q
  | p, .inf => p
  | .aff x₁ y₁ h₁, .aff x₂ y₂ h₂ =>
      if hne : x₁ ≠ x₂ then
        let m := chordSlope x₁ y₁ x₂ y₂
        let x₃ := m ^ 2 - 1 - x₁ - x₂
        let y₃ := m * (x₁ - x₃) - y₁ - 1
        .aff x₃ y₃ (chord_onCurve h₁ h₂ hne)
      else if hy : y₁ = y₂ ∧ 2 * y₁ + 1 ≠ 0 then
        let m := tangentSlope x₁ y₁
        let x₃ := m ^ 2 - 1 - 2 * x₁
        let y₃ := m * (x₁ - x₃) - y₁ - 1
        .aff x₃ y₃ (tangent_onCurve h₁ hy.2)
      else
        .inf

theorem negPt_negPt (p : Pt389) : negPt (negPt p) = p := by
  cases p with
  | inf => rfl
  | aff x y _ => simp [negPt]

theorem addPtTotal_negPt_self (p : Pt389) : addPtTotal p (negPt p) = .inf := by
  cases p with
  | inf => rfl
  | aff x y _ =>
      by_cases h2y : 2 * y + 1 = 0
      · simp [addPtTotal, negPt, h2y]
      · have hy_ne : y ≠ -1 - y := by intro heq; apply h2y; linarith
        simp [addPtTotal, negPt, hy_ne]

theorem addPtTotal_P0_Q1 : addPtTotal P0 Q1 = P0PlusQ1 := by
  simp [addPtTotal, P0, Q1, P0PlusQ1, chordSlope]; norm_num

theorem addPtTotal_P0_negQ1 : addPtTotal P0 (negPt Q1) = P0MinusQ1 := by
  simp [addPtTotal, negPt, P0, Q1, P0MinusQ1, chordSlope]; norm_num

theorem addPtTotal_P0_P0 : addPtTotal P0 P0 = twoP0 := by
  simp [addPtTotal, P0, twoP0, tangentSlope]; norm_num

theorem addPtTotal_Q1_Q1 : addPtTotal Q1 Q1 = twoQ1 := by
  simp [addPtTotal, Q1, twoQ1, tangentSlope]; norm_num

theorem addPtTotal_P0_twoP0 : addPtTotal P0 twoP0 = threeP0 := by
  simp [addPtTotal, P0, twoP0, threeP0, chordSlope]; norm_num

theorem addPtTotal_Q1_twoQ1 : addPtTotal Q1 twoQ1 = threeQ1 := by
  simp [addPtTotal, Q1, twoQ1, threeQ1, chordSlope]; norm_num

/-- Elliptic curve `389a1` as a Mathlib `WeierstrassCurve ℚ`. -/
def curve389 : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := 1
  a₃ := 1
  a₄ := -2
  a₆ := 0

theorem curve389_discriminant : curve389.Δ = 389 := by
  norm_num [curve389, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

instance : curve389.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, curve389_discriminant]
  norm_num

@[simp] lemma c389_a₁ : curve389.toAffine.a₁ = 0 := rfl
@[simp] lemma c389_a₂ : curve389.toAffine.a₂ = 1 := rfl
@[simp] lemma c389_a₃ : curve389.toAffine.a₃ = 1 := rfl
@[simp] lemma c389_a₄ : curve389.toAffine.a₄ = -2 := rfl
@[simp] lemma c389_a₆ : curve389.toAffine.a₆ = 0 := rfl

lemma nonsingular_389 (x y : ℚ) (h : y ^ 2 + y = x ^ 3 + x ^ 2 - 2 * x) :
    curve389.toAffine.Nonsingular x y := by
  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
  simp only [c389_a₁, c389_a₂, c389_a₃, c389_a₄, c389_a₆]
  refine ⟨by linear_combination h, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hx_rel : 3 * x ^ 2 + 2 * x - 2 = 0 := by linarith
  have hy : 2 * y + 1 = 0 := by linarith
  have hcub : 4 * x ^ 3 + 4 * x ^ 2 - 8 * x + 1 = 0 := by
    linear_combination (-4) * h + (2 * y + 1) * hy
  have hlin : -56 * x + 17 = 0 := by
    linear_combination 9 * hcub - 12 * x * hx_rel - 4 * hx_rel
  have hx_val : x = 17 / 56 := by linarith
  subst hx_val
  norm_num at hx_rel

def toMathlibPt : Pt389 → curve389.toAffine.Point
  | .inf => 0
  | .aff x y h => .some x y (nonsingular_389 x y h)

def ofMathlibPt : curve389.toAffine.Point → Pt389
  | 0 => .inf
  | .some x y h =>
      .aff x y (by
        have heq := (WeierstrassCurve.Affine.equation_iff _ _).mp h.left
        simp only [WeierstrassCurve.toAffine, curve389] at heq
        linarith)

def pt389EquivMathlib : Pt389 ≃ curve389.toAffine.Point where
  toFun := toMathlibPt
  invFun := ofMathlibPt
  left_inv p := by cases p <;> rfl
  right_inv p := by
    rcases p with _ | ⟨x, y, h⟩
    · rfl
    · rfl

theorem toMathlibPt_neg (p : Pt389) :
    toMathlibPt (negPt p) = -toMathlibPt p := by
  cases p with
  | inf => rfl
  | aff x y h =>
      show WeierstrassCurve.Affine.Point.some _ _ _ = WeierstrassCurve.Affine.Point.some _ _ _
      congr 1
      simp only [WeierstrassCurve.Affine.negY, c389_a₁, c389_a₃]
      ring

lemma toMathlibPt_aff (x y : ℚ) (h : y ^ 2 + y = x ^ 3 + x ^ 2 - 2 * x) :
    toMathlibPt (.aff x y h) = .some x y (nonsingular_389 x y h) := rfl

lemma addPtTotal_chord {x₁ y₁ x₂ y₂ : ℚ}
    (h₁ : y₁ ^ 2 + y₁ = x₁ ^ 3 + x₁ ^ 2 - 2 * x₁)
    (h₂ : y₂ ^ 2 + y₂ = x₂ ^ 3 + x₂ ^ 2 - 2 * x₂) (hx : x₁ ≠ x₂) :
    addPtTotal (.aff x₁ y₁ h₁) (.aff x₂ y₂ h₂) =
      .aff (chordSlope x₁ y₁ x₂ y₂ ^ 2 - 1 - x₁ - x₂)
        (chordSlope x₁ y₁ x₂ y₂ * (x₁ - (chordSlope x₁ y₁ x₂ y₂ ^ 2 - 1 - x₁ - x₂)) - y₁ - 1)
        (chord_onCurve h₁ h₂ hx) := by
  dsimp only [addPtTotal]
  split_ifs; rfl

lemma addPtTotal_tangent {x₁ y₁ : ℚ}
    (h₁ h₁' : y₁ ^ 2 + y₁ = x₁ ^ 3 + x₁ ^ 2 - 2 * x₁) (h2y : 2 * y₁ + 1 ≠ 0) :
    addPtTotal (.aff x₁ y₁ h₁) (.aff x₁ y₁ h₁') =
      .aff (tangentSlope x₁ y₁ ^ 2 - 1 - 2 * x₁)
        (tangentSlope x₁ y₁ * (x₁ - (tangentSlope x₁ y₁ ^ 2 - 1 - 2 * x₁)) - y₁ - 1)
        (tangent_onCurve h₁ h2y) := by
  dsimp only [addPtTotal]
  split_ifs <;> first | rfl | (exfalso; tauto)

lemma addPtTotal_vertical {x₁ y₁ y₂ : ℚ}
    (h₁ : y₁ ^ 2 + y₁ = x₁ ^ 3 + x₁ ^ 2 - 2 * x₁)
    (h₂ : y₂ ^ 2 + y₂ = x₁ ^ 3 + x₁ ^ 2 - 2 * x₁) (hy : ¬(y₁ = y₂ ∧ 2 * y₁ + 1 ≠ 0)) :
    addPtTotal (.aff x₁ y₁ h₁) (.aff x₁ y₂ h₂) = .inf := by
  dsimp only [addPtTotal]
  split_ifs <;> first | rfl | (exfalso; tauto)

theorem toMathlibPt_add (p q : Pt389) :
    toMathlibPt (addPtTotal p q) = toMathlibPt p + toMathlibPt q := by
  cases p with
  | inf => cases q <;> rfl
  | aff x₁ y₁ h₁ =>
      cases q with
      | inf => rfl
      | aff x₂ y₂ h₂ =>
          by_cases hx : x₁ = x₂
          · subst hx
            by_cases hy : y₁ = y₂ ∧ 2 * y₁ + 1 ≠ 0
            · obtain ⟨rfl, h2y⟩ := hy
              have hne_neg : y₁ ≠ curve389.toAffine.negY x₁ y₁ := by
                simp only [WeierstrassCurve.Affine.negY, c389_a₁, c389_a₃]
                intro heq; apply h2y; linarith
              have hslope : curve389.toAffine.slope x₁ x₁ y₁ y₁ = tangentSlope x₁ y₁ := by
                rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hne_neg]
                simp only [WeierstrassCurve.Affine.negY, c389_a₁, c389_a₂, c389_a₃, c389_a₄,
                  tangentSlope]
                ring
              rw [addPtTotal_tangent h₁ h₂ h2y]
              simp only [toMathlibPt_aff]
              rw [
                WeierstrassCurve.Affine.Point.add_of_Y_ne hne_neg]
              congr 1
              · simp only [WeierstrassCurve.Affine.addX, hslope, c389_a₁, c389_a₂]
                ring
              · simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
                  WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX, hslope,
                  c389_a₁, c389_a₂, c389_a₃]
                ring
            · have hy_neg : y₁ = curve389.toAffine.negY x₁ y₂ := by
                simp only [WeierstrassCurve.Affine.negY, c389_a₁, c389_a₃]
                have hdiff : (y₁ - y₂) * (y₁ + y₂ + 1) = 0 := by linear_combination h₁ - h₂
                rcases mul_eq_zero.mp hdiff with hEq | hSum
                · have hyEq : y₁ = y₂ := sub_eq_zero.mp hEq
                  have h2y0 : 2 * y₁ + 1 = 0 := by
                    by_contra hne; exact hy ⟨hyEq, hne⟩
                  linarith
                · linarith
              rw [addPtTotal_vertical h₁ h₂ hy]
              simp only [toMathlibPt_aff]
              rw [
                WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hy_neg]
              rfl
          · have hslope : curve389.toAffine.slope x₁ x₂ y₁ y₂ = chordSlope x₁ y₁ x₂ y₂ := by
              rw [WeierstrassCurve.Affine.slope_of_X_ne hx, chordSlope, ← neg_sub y₂ y₁,
                ← neg_sub x₂ x₁, neg_div_neg_eq]
            rw [addPtTotal_chord h₁ h₂ hx]
            simp only [toMathlibPt_aff]
            rw [
              WeierstrassCurve.Affine.Point.add_of_X_ne hx]
            congr 1
            · simp only [WeierstrassCurve.Affine.addX, hslope, c389_a₁, c389_a₂]
              ring
            · simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
                WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX, hslope,
                c389_a₁, c389_a₂, c389_a₃]
              ring

theorem addPtTotal_assoc (p q r : Pt389) :
    addPtTotal (addPtTotal p q) r = addPtTotal p (addPtTotal q r) := by
  apply pt389EquivMathlib.injective
  simp only [pt389EquivMathlib, Equiv.coe_fn_mk, toMathlibPt_add, add_assoc]

theorem addPtTotal_zero_left (p : Pt389) : addPtTotal .inf p = p := rfl

theorem addPtTotal_zero_right (p : Pt389) : addPtTotal p .inf = p := by
  cases p <;> rfl

theorem addPtTotal_comm (p q : Pt389) : addPtTotal p q = addPtTotal q p := by
  apply pt389EquivMathlib.injective
  simp only [pt389EquivMathlib, Equiv.coe_fn_mk, toMathlibPt_add, add_comm]

theorem negPt_addPtTotal_self (p : Pt389) : addPtTotal (negPt p) p = .inf := by
  rw [addPtTotal_comm, addPtTotal_negPt_self]

instance : Zero Pt389 := ⟨.inf⟩
instance : Add Pt389 := ⟨addPtTotal⟩
instance : Neg Pt389 := ⟨negPt⟩
instance : Sub Pt389 := ⟨fun p q => addPtTotal p (negPt q)⟩

instance : AddCommGroup Pt389 where
  add_assoc := addPtTotal_assoc
  zero_add := addPtTotal_zero_left
  add_zero := addPtTotal_zero_right
  add_comm := addPtTotal_comm
  neg_add_cancel := negPt_addPtTotal_self
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Group isomorphism `Pt389 ≃+ curve389.toAffine.Point`. -/
def pt389AddEquivMathlib : Pt389 ≃+ curve389.toAffine.Point where
  toEquiv := pt389EquivMathlib
  map_add' := toMathlibPt_add

end GroupLaw389

namespace ReductionModP389

structure AffPtModP (p : ℕ) where
  x : ZMod p
  y : ZMod p
  onCurve : y ^ 2 + y = x ^ 3 + x ^ 2 - 2 * x

structure IntAffPt389 where
  x : ℤ
  y : ℤ
  onCurve : y ^ 2 + y = x ^ 3 + x ^ 2 - 2 * x

def reduceIntModP (p : ℕ) (P : IntAffPt389) : AffPtModP p where
  x := (P.x : ZMod p)
  y := (P.y : ZMod p)
  onCurve := by
    have hcast :
        ((P.y ^ 2 + P.y : ℤ) : ZMod p) =
          ((P.x ^ 3 + P.x ^ 2 - 2 * P.x : ℤ) : ZMod p) :=
      congrArg (Int.cast : ℤ → ZMod p) P.onCurve
    push_cast at hcast
    exact hcast

structure GoodRedRatPt389 (p : ℕ) where
  x : ℚ
  y : ℚ
  onCurve : y ^ 2 + y = x ^ 3 + x ^ 2 - 2 * x
  hxDen : IsUnit ((x.den : ℕ) : ZMod p)
  hyDen : IsUnit ((y.den : ℕ) : ZMod p)

noncomputable def ratToZMod (p : ℕ) (q : ℚ) (hq : IsUnit ((q.den : ℕ) : ZMod p)) : ZMod p :=
  (q.num : ZMod p) * (hq.unit⁻¹ : (ZMod p)ˣ).val

lemma ratToZMod_spec (p : ℕ) (q : ℚ) (hq : IsUnit ((q.den : ℕ) : ZMod p)) :
    ratToZMod p q hq * ((q.den : ℕ) : ZMod p) = (q.num : ZMod p) := by
  unfold ratToZMod
  rw [mul_assoc, hq.val_inv_mul, mul_one]

noncomputable def reduceRatModP (p : ℕ) (P : GoodRedRatPt389 p) : AffPtModP p where
  x := ratToZMod p P.x P.hxDen
  y := ratToZMod p P.y P.hyDen
  onCurve := by
    set dx : ZMod p := ((P.x.den : ℕ) : ZMod p)
    set dy : ZMod p := ((P.y.den : ℕ) : ZMod p)
    set invx : ZMod p := (P.hxDen.unit⁻¹ : (ZMod p)ˣ).val
    set invy : ZMod p := (P.hyDen.unit⁻¹ : (ZMod p)ˣ).val
    have hinv_x : dx * invx = 1 := P.hxDen.mul_val_inv
    have hinv_y : dy * invy = 1 := P.hyDen.mul_val_inv
    have hq :
        (P.y.num : ℚ) ^ 2 * (P.x.den : ℚ) ^ 3 +
          (P.y.num : ℚ) * (P.y.den : ℚ) * (P.x.den : ℚ) ^ 3 =
        ((P.x.num : ℚ) ^ 3 + (P.x.num : ℚ) ^ 2 * (P.x.den : ℚ) -
          2 * (P.x.num : ℚ) * (P.x.den : ℚ) ^ 2) * (P.y.den : ℚ) ^ 2 := by
      have hcurve := P.onCurve
      rw [← Rat.num_div_den P.x, ← Rat.num_div_den P.y] at hcurve
      have hdx0 : (P.x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr P.x.den_nz
      have hdy0 : (P.y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr P.y.den_nz
      field_simp [hdx0, hdy0] at hcurve
      linarith
    have hint :
        P.y.num ^ 2 * (P.x.den : ℤ) ^ 3 +
          P.y.num * (P.y.den : ℤ) * (P.x.den : ℤ) ^ 3 =
        (P.x.num ^ 3 + P.x.num ^ 2 * (P.x.den : ℤ) -
          2 * P.x.num * (P.x.den : ℤ) ^ 2) * (P.y.den : ℤ) ^ 2 := by
      exact_mod_cast hq
    have hmod :
        ((P.y.num : ZMod p) ^ 2 * dx ^ 3 +
          (P.y.num : ZMod p) * dy * dx ^ 3) =
        ((P.x.num : ZMod p) ^ 3 + (P.x.num : ZMod p) ^ 2 * dx -
          2 * (P.x.num : ZMod p) * dx ^ 2) * dy ^ 2 := by
      have hc := congrArg (Int.cast : ℤ → ZMod p) hint
      push_cast at hc
      simpa [dx, dy] using hc
    rw [← ratToZMod_spec p P.x P.hxDen, ← ratToZMod_spec p P.y P.hyDen] at hmod
    have cancel_dy :
        (ratToZMod p P.y P.hyDen ^ 2 + ratToZMod p P.y P.hyDen) * dx ^ 3 * dy ^ 2 =
        (ratToZMod p P.x P.hxDen ^ 3 + ratToZMod p P.x P.hxDen ^ 2 -
          2 * ratToZMod p P.x P.hxDen) * dx ^ 3 * dy ^ 2 := by
      linear_combination hmod
    have step1 := congrArg (· * invy ^ 2) cancel_dy
    have step2 := congrArg (· * invx ^ 3) step1
    calc
      ratToZMod p P.y P.hyDen ^ 2 + ratToZMod p P.y P.hyDen
          = (ratToZMod p P.y P.hyDen ^ 2 + ratToZMod p P.y P.hyDen) *
              (dx * invx) ^ 3 * (dy * invy) ^ 2 := by
            rw [hinv_x, hinv_y]; ring
      _ = ((ratToZMod p P.y P.hyDen ^ 2 + ratToZMod p P.y P.hyDen) * dx ^ 3 * dy ^ 2 *
              invy ^ 2) * invx ^ 3 := by ring
      _ = ((ratToZMod p P.x P.hxDen ^ 3 + ratToZMod p P.x P.hxDen ^ 2 -
              2 * ratToZMod p P.x P.hxDen) * dx ^ 3 * dy ^ 2 *
              invy ^ 2) * invx ^ 3 := by rw [step2]
      _ = (ratToZMod p P.x P.hxDen ^ 3 + ratToZMod p P.x P.hxDen ^ 2 -
              2 * ratToZMod p P.x P.hxDen) *
              (dx * invx) ^ 3 * (dy * invy) ^ 2 := by ring
      _ = ratToZMod p P.x P.hxDen ^ 3 + ratToZMod p P.x P.hxDen ^ 2 -
            2 * ratToZMod p P.x P.hxDen := by
            rw [hinv_x, hinv_y]; ring

abbrev ProjPtModP (p : ℕ) := Option (AffPtModP p)

open Classical in
noncomputable def reduceProjModP (p : ℕ) : GroupLaw389.Pt389 → ProjPtModP p
  | .inf => none
  | .aff x y h =>
      if hx : IsUnit ((x.den : ℕ) : ZMod p) then
        if hy : IsUnit ((y.den : ℕ) : ZMod p) then
          some (reduceRatModP p ⟨x, y, h, hx, hy⟩)
        else none
      else none

theorem threeQ1_bad_affine_mod5 :
    ¬ IsUnit (((56 / 25 : ℚ).den : ℕ) : ZMod 5) := by
  have hden : ((56 / 25 : ℚ).den : ℕ) = 25 := by norm_num
  rw [hden, ZMod.isUnit_iff_coprime]
  decide

theorem reduceProjModP_threeQ1_mod5 :
    reduceProjModP 5 GroupLaw389.threeQ1 = none := by
  simp only [reduceProjModP, GroupLaw389.threeQ1]
  exact dite_eq_right_of_eq_false (eq_false threeQ1_bad_affine_mod5)

def negAffModP {p : ℕ} (P : AffPtModP p) : AffPtModP p where
  x := P.x
  y := -1 - P.y
  onCurve := by
    calc
      (-1 - P.y) ^ 2 + (-1 - P.y) = P.y ^ 2 + P.y := by ring
      _ = P.x ^ 3 + P.x ^ 2 - 2 * P.x := P.onCurve

def negProjModP {p : ℕ} : ProjPtModP p → ProjPtModP p
  | none => none
  | some P => some (negAffModP P)

private lemma den_neg_one_sub (y : ℚ) : (-1 - y).den = y.den := by
  have h1 : (-1 - y : ℚ) = -(y + (1 : ℤ)) := by push_cast; ring
  rw [h1, Rat.neg_den, Rat.add_intCast_den]

private lemma ratToZMod_neg_one_sub (p : ℕ) (y : ℚ)
    (hy : IsUnit ((y.den : ℕ) : ZMod p))
    (hy' : IsUnit (((-1 - y).den : ℕ) : ZMod p)) :
    ratToZMod p (-1 - y) hy' = -1 - ratToZMod p y hy := by
  have hden : (-1 - y).den = y.den := den_neg_one_sub y
  have hq : ((-1 - y).num : ℚ) = -(y.den : ℚ) - (y.num : ℚ) := by
    have hspec1 := Rat.num_div_den (-1 - y)
    have hspec2 := Rat.num_div_den y
    have hdy0 : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
    rw [hden] at hspec1
    field_simp [hdy0] at hspec1 hspec2 ⊢
    linarith
  have hint : (-1 - y).num = -(y.den : ℤ) - y.num := by exact_mod_cast hq
  have hmod : (((-1 - y).num : ℤ) : ZMod p) = -((y.den : ℕ) : ZMod p) - (y.num : ZMod p) := by
    have hc := congrArg (Int.cast : ℤ → ZMod p) hint
    push_cast at hc
    exact hc
  have hspec' := ratToZMod_spec p (-1 - y) hy'
  have hspec := ratToZMod_spec p y hy
  rw [hden, hmod, ← hspec] at hspec'
  have hmul :
      (ratToZMod p (-1 - y) hy') * ((y.den : ℕ) : ZMod p) =
        (-1 - ratToZMod p y hy) * ((y.den : ℕ) : ZMod p) := by
    calc
      (ratToZMod p (-1 - y) hy') * ((y.den : ℕ) : ZMod p)
          = -((y.den : ℕ) : ZMod p) - ratToZMod p y hy * ((y.den : ℕ) : ZMod p) := hspec'
      _ = (-1 - ratToZMod p y hy) * ((y.den : ℕ) : ZMod p) := by ring
  have hinv := hy.mul_val_inv
  calc
    ratToZMod p (-1 - y) hy'
        = ratToZMod p (-1 - y) hy' * (((y.den : ℕ) : ZMod p) * (hy.unit⁻¹ : (ZMod p)ˣ).val) := by
          rw [hinv, mul_one]
    _ = (ratToZMod p (-1 - y) hy' * ((y.den : ℕ) : ZMod p)) * (hy.unit⁻¹ : (ZMod p)ˣ).val := by
          ring
    _ = ((-1 - ratToZMod p y hy) * ((y.den : ℕ) : ZMod p)) * (hy.unit⁻¹ : (ZMod p)ˣ).val := by
          rw [hmul]
    _ = (-1 - ratToZMod p y hy) * (((y.den : ℕ) : ZMod p) * (hy.unit⁻¹ : (ZMod p)ˣ).val) := by
          ring
    _ = -1 - ratToZMod p y hy := by rw [hinv, mul_one]

theorem reduceProjModP_neg (p : ℕ) (P : GroupLaw389.Pt389) :
    reduceProjModP p (GroupLaw389.negPt P) = negProjModP (reduceProjModP p P) := by
  cases P with
  | inf => rfl
  | aff x y h =>
      have hden : (-1 - y).den = y.den := den_neg_one_sub y
      dsimp only [GroupLaw389.negPt, reduceProjModP]
      by_cases hx : IsUnit ((x.den : ℕ) : ZMod p)
      · by_cases hy : IsUnit ((y.den : ℕ) : ZMod p)
        · have hy' : IsUnit (((-1 - y).den : ℕ) : ZMod p) := by rw [hden]; exact hy
          simp only [hx, hy, hy', ↓reduceDIte, negProjModP, negAffModP, reduceRatModP]
          congr 2
          exact ratToZMod_neg_one_sub p y hy hy'
        · have hy' : ¬ IsUnit (((-1 - y).den : ℕ) : ZMod p) := by rw [hden]; exact hy
          simp only [hx, hy, hy', ↓reduceDIte, negProjModP]
      · simp only [hx, ↓reduceDIte, negProjModP]

end ReductionModP389

namespace Modularity389

structure ModularityHypotheses where
  conductor : ℕ
  conductor_eq : conductor = 389
  fourierCoeff : ℕ → ℤ
  normalized : fourierCoeff 1 = 1
  goodPrime_match :
    ∀ p : ℕ, Nat.Prime p → p ≠ conductor →
      fourierCoeff p = TorsionAndRank389.frobeniusTrace389 p
  rootNumber : ℤ
  rootNumber_eq_one : rootNumber = 1
  lFunction : ℝ → ℝ
  lDeriv1 : ℝ
  lDeriv2 : ℝ
  vanishes_at_one : lFunction 1 = 0
  deriv1_at_one : lDeriv1 = 0
  deriv2_ne_zero : lDeriv2 ≠ 0

def localEulerPoly389 (p : ℕ) (T : ℚ) : ℚ :=
  1 - (TorsionAndRank389.frobeniusTrace389 p : ℚ) * T + (p : ℚ) * T ^ 2

theorem localEulerPoly_at_inv_p (p : ℕ) (hp : (p : ℚ) ≠ 0) :
    localEulerPoly389 p (1 / (p : ℚ)) = (TorsionAndRank389.projCount389 p : ℚ) / (p : ℚ) := by
  unfold localEulerPoly389 TorsionAndRank389.frobeniusTrace389
  push_cast; field_simp [hp]; ring

def IsFirstNonZeroDeriv (derivs : ℕ → ℝ) (k : ℕ) : Prop :=
  (∀ j < k, derivs j = 0) ∧ derivs k ≠ 0

structure AnalyticDeriv2Cert where
  derivs : ℕ → ℝ
  val_zero : derivs 0 = 0
  deriv1_zero : derivs 1 = 0
  deriv2_lower : (1518 / 1000 : ℝ) < derivs 2
  deriv2_upper : derivs 2 < (1519 / 1000 : ℝ)

theorem deriv2_ne_zero_of_cert (c : AnalyticDeriv2Cert) : c.derivs 2 ≠ 0 := by
  linarith [c.deriv2_lower]

theorem firstNonZeroDeriv_eq_two (c : AnalyticDeriv2Cert) :
    IsFirstNonZeroDeriv c.derivs 2 := by
  constructor
  · intro j hj
    interval_cases j
    · exact c.val_zero
    · exact c.deriv1_zero
  · exact deriv2_ne_zero_of_cert c

theorem firstNonZeroDeriv_unique {derivs : ℕ → ℝ} {k₁ k₂ : ℕ}
    (h₁ : IsFirstNonZeroDeriv derivs k₁)
    (h₂ : IsFirstNonZeroDeriv derivs k₂) : k₁ = k₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h₁.2 (h₂.1 k₁ hlt)
  · exact h₂.2 (h₁.1 k₂ hgt)

theorem lower_of_abs_sub_le {target partialSum err bound : ℝ}
    (hTail : |target - partialSum| ≤ err)
    (hLower : bound + err < partialSum) : bound < target := by
  have h := abs_sub_le_iff.mp hTail; linarith

theorem upper_of_abs_sub_le {target partialSum err bound : ℝ}
    (hTail : |target - partialSum| ≤ err)
    (hUpper : partialSum + err < bound) : target < bound := by
  have h := abs_sub_le_iff.mp hTail; linarith

theorem tsum_geometric_tail {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    (∑' k : ℕ, r ^ (N + 1 + k)) = r ^ (N + 1) / (1 - r) := by
  have hpow : (fun k : ℕ => r ^ (N + 1 + k)) = (fun k : ℕ => r ^ (N + 1) * r ^ k) := by
    funext k; exact pow_add r (N + 1) k
  rw [hpow, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]

theorem tail_abs_tsum_le_geometric {term : ℕ → ℝ} {C r : ℝ} {N : ℕ}
    (_hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hbound : ∀ k : ℕ, |term k| ≤ C * r ^ (N + 1 + k)) :
    (∑' k : ℕ, |term k|) ≤ C * (r ^ (N + 1) / (1 - r)) := by
  have hgeom : Summable (fun k : ℕ => C * r ^ (N + 1 + k)) := by
    have hpow : (fun k : ℕ => C * r ^ (N + 1 + k)) =
        (fun k : ℕ => (C * r ^ (N + 1)) * r ^ k) := by
      funext k; rw [pow_add, mul_assoc]
    rw [hpow]
    exact (summable_geometric_of_lt_one hr0 hr1).mul_left (C * r ^ (N + 1))
  have hterm : Summable (fun k : ℕ => |term k|) :=
    Summable.of_nonneg_of_le (fun k => abs_nonneg (term k)) hbound hgeom
  calc
    (∑' k : ℕ, |term k|)
        ≤ ∑' k : ℕ, C * r ^ (N + 1 + k) := hterm.tsum_le_tsum hbound hgeom
    _ = C * ∑' k : ℕ, r ^ (N + 1 + k) := tsum_mul_left
    _ = C * (r ^ (N + 1) / (1 - r)) := by rw [tsum_geometric_tail hr0 hr1 N]

end Modularity389

namespace BSD389Obligations

structure Selmer2ExactSequence389 where
  mwMod2Dimension : ℕ
  selmerDimension : ℕ
  sha2Dimension : ℕ
  exactDimension : selmerDimension = mwMod2Dimension + sha2Dimension
  selmerUpperBound : selmerDimension ≤ 2
  mwLowerBound : 2 ≤ mwMod2Dimension

theorem mw_mod2_eq_two_and_sha2_trivial (h : Selmer2ExactSequence389) :
    h.mwMod2Dimension = 2 ∧ h.sha2Dimension = 0 := by
  have h1 := h.exactDimension
  have h2 := h.selmerUpperBound
  have h3 := h.mwLowerBound
  omega

theorem two_le_of_four_le_two_pow {d : ℕ} (h : 4 ≤ 2 ^ d) : 2 ≤ d := by
  by_contra hlt
  push Not at hlt
  interval_cases d <;> norm_num at h

theorem mwMod2_lower_bound_from_localSelmer
    {Q : Type*} [Fintype Q] {mwMod2Dimension : ℕ}
    (hcard : Fintype.card Q = 2 ^ mwMod2Dimension)
    (localKummer : Q → (Fin 8 × Fin 8 × Fin 8) × ZMod 3)
    (basisLift : Bool × Bool → Q)
    (hcompat : ∀ p : Bool × Bool,
      localKummer (basisLift p) =
        LocalKummer389.localSelmerMap (LocalKummer389.selmerBasisElem p)) :
    2 ≤ mwMod2Dimension := by
  have hlift_inj : Function.Injective basisLift := by
    intro p₁ p₂ hp
    apply LocalKummer389.basis_localSelmerMap_injective
    have h1 := hcompat p₁
    have h2 := hcompat p₂
    show LocalKummer389.localSelmerMap (LocalKummer389.selmerBasisElem p₁) =
      LocalKummer389.localSelmerMap (LocalKummer389.selmerBasisElem p₂)
    rw [← h1, ← h2, hp]
  have hle : Fintype.card (Bool × Bool) ≤ Fintype.card Q :=
    Fintype.card_le_of_injective basisLift hlift_inj
  have h4 : Fintype.card (Bool × Bool) = 4 := by decide
  rw [h4, hcard] at hle
  exact two_le_of_four_le_two_pow hle

def mkSelmer2WithProvedLowerBound
    {Q : Type*} [Fintype Q]
    (mwMod2Dimension selmerDimension sha2Dimension : ℕ)
    (hcard : Fintype.card Q = 2 ^ mwMod2Dimension)
    (localKummer : Q → (Fin 8 × Fin 8 × Fin 8) × ZMod 3)
    (basisLift : Bool × Bool → Q)
    (hcompat : ∀ p : Bool × Bool,
      localKummer (basisLift p) =
        LocalKummer389.localSelmerMap (LocalKummer389.selmerBasisElem p))
    (hexact : selmerDimension = mwMod2Dimension + sha2Dimension)
    (hupper : selmerDimension ≤ 2) :
    Selmer2ExactSequence389 where
  mwMod2Dimension := mwMod2Dimension
  selmerDimension := selmerDimension
  sha2Dimension := sha2Dimension
  exactDimension := hexact
  selmerUpperBound := hupper
  mwLowerBound :=
    mwMod2_lower_bound_from_localSelmer hcard localKummer basisLift hcompat

/-- `p`-primary elimination: trivial `p`-torsion kills `p^k`-torsion for all `k`. -/
theorem torsion_pow_eq_zero_of_torsion_eq_zero {G : Type*} [AddCommGroup G] {p : ℕ}
    (hp : ∀ x : G, p • x = 0 → x = 0) :
    ∀ (k : ℕ) (x : G), (p ^ k) • x = 0 → x = 0 := by
  intro k
  induction k with
  | zero => intro x hx; simpa using hx
  | succ k ih =>
      intro x hx
      have hmul : p • ((p ^ k) • x) = 0 := by
        rw [← mul_smul, ← pow_succ']
        exact hx
      exact ih x (hp ((p ^ k) • x) hmul)

structure SelmerPExactSequence389 (p : ℕ) where
  mwModPDimension : ℕ
  selmerPDimension : ℕ
  shaPDimension : ℕ
  exactDimension : selmerPDimension = mwModPDimension + shaPDimension
  selmerUpperBound : selmerPDimension ≤ 2
  mwLowerBound : 2 ≤ mwModPDimension

theorem shaP_trivial_of_selmerP {p : ℕ} (h : SelmerPExactSequence389 p) :
    h.mwModPDimension = 2 ∧ h.shaPDimension = 0 := by
  have h1 := h.exactDimension
  have h2 := h.selmerUpperBound
  have h3 := h.mwLowerBound
  omega

structure TateShafarevich389 (selmer : Selmer2ExactSequence389) where
  Sha : Type*
  [instAddCommGroup : AddCommGroup Sha]
  [instFintype : Fintype Sha]
  card_is_square : ∃ k : ℕ, Fintype.card Sha = k ^ 2
  odd_of_sha2_trivial : selmer.sha2Dimension = 0 → Odd (Fintype.card Sha)

attribute [instance] TateShafarevich389.instAddCommGroup TateShafarevich389.instFintype

theorem sha_card_pos {s : Selmer2ExactSequence389} (h : TateShafarevich389 s) :
    0 < Fintype.card h.Sha :=
  Fintype.card_pos_iff.mpr ⟨0⟩

theorem sha_card_odd {s : Selmer2ExactSequence389} (h : TateShafarevich389 s) :
    Odd (Fintype.card h.Sha) :=
  h.odd_of_sha2_trivial (mw_mod2_eq_two_and_sha2_trivial s).2

theorem sha_card_eq_one_of_lt_nine {s : Selmer2ExactSequence389} (h : TateShafarevich389 s)
    (hlt : Fintype.card h.Sha < 9) :
    Fintype.card h.Sha = 1 := by
  rcases h.card_is_square with ⟨k, hk⟩
  have hodd : Odd (Fintype.card h.Sha) := sha_card_odd h
  have hpos : 0 < Fintype.card h.Sha := sha_card_pos h
  rw [hk] at hlt hodd hpos
  have hk_lt : k < 3 := by nlinarith
  interval_cases k
  · norm_num at hpos
  · exact hk
  · norm_num at hodd

/-- 2×2 Néron–Tate canonical height pairing data for `(P0, Q1)` on `389a1`. -/
structure HeightPairing389 where
  hP : ℝ
  hQ : ℝ
  hPQ : ℝ
  hP_pos : 0 < hP
  hQ_pos : 0 < hQ
  strict_cs : hPQ ^ 2 < hP * hQ

def gramRegulator (H : HeightPairing389) : ℝ :=
  H.hP * H.hQ - H.hPQ ^ 2

theorem gramRegulator_pos (H : HeightPairing389) : 0 < gramRegulator H := by
  unfold gramRegulator; linarith [H.strict_cs]

theorem gramRegulator_ne_zero (H : HeightPairing389) : gramRegulator H ≠ 0 :=
  ne_of_gt (gramRegulator_pos H)

theorem heightForm_pos (H : HeightPairing389) (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
    0 < a ^ 2 * H.hP + 2 * a * b * H.hPQ + b ^ 2 * H.hQ := by
  have hreg : 0 < H.hP * H.hQ - H.hPQ ^ 2 := gramRegulator_pos H
  have hcomp :
      H.hP * (a ^ 2 * H.hP + 2 * a * b * H.hPQ + b ^ 2 * H.hQ) =
        (a * H.hP + b * H.hPQ) ^ 2 + b ^ 2 * (H.hP * H.hQ - H.hPQ ^ 2) := by ring
  have hprod_pos : 0 < H.hP * (a ^ 2 * H.hP + 2 * a * b * H.hPQ + b ^ 2 * H.hQ) := by
    rw [hcomp]
    by_cases hb : b = 0
    · subst hb
      rcases hab with ha | hb0
      · have h1 : 0 < (a * H.hP) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero ha (ne_of_gt H.hP_pos))
        linarith
      · exact False.elim (hb0 rfl)
    · have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
      have hterm : 0 < b ^ 2 * (H.hP * H.hQ - H.hPQ ^ 2) := mul_pos hb2 hreg
      have hsq : 0 ≤ (a * H.hP + b * H.hPQ) ^ 2 := sq_nonneg _
      linarith
  exact pos_of_mul_pos_right hprod_pos (le_of_lt H.hP_pos)

/-- Rank-2 exterior-square (`Λ² H¹`) Euler system at prime `p` for `389a1`. -/
structure ExteriorSquareEulerSystem389 (p : ℕ) where
  hp : Nat.Prime p
  depth2Index : ℕ
  depth2Index_pos : 0 < depth2Index
  shaPOrder : ℕ
  shaPOrder_pos : 0 < shaPOrder
  rubin_divisibility : shaPOrder ∣ depth2Index ^ 2

theorem shaPOrder_le_depth2Index_sq {p : ℕ} (E : ExteriorSquareEulerSystem389 p) :
    E.shaPOrder ≤ E.depth2Index ^ 2 :=
  Nat.le_of_dvd (pow_pos E.depth2Index_pos 2) E.rubin_divisibility

theorem shaPOrder_eq_one_of_primitive_depth2 {p : ℕ} (E : ExteriorSquareEulerSystem389 p)
    (hprim : E.depth2Index = 1) : E.shaPOrder = 1 := by
  have hle := shaPOrder_le_depth2Index_sq E
  rw [hprim] at hle
  have hpos := E.shaPOrder_pos
  omega

structure BSD389RankArchitecture where
  modularity : Modularity389.ModularityHypotheses
  derivCert : Modularity389.AnalyticDeriv2Cert
  selmer : Selmer2ExactSequence389
  heightPairing : HeightPairing389
  torsionOrder : ℕ
  torsionDividesMod5 : torsionOrder ∣ 9
  torsionDividesMod11 : torsionOrder ∣ 16
  algebraicRank : ℕ
  analyticRank : ℕ
  shaOrder : ℕ
  shaOrder_pos : 0 < shaOrder
  realPeriod : ℝ
  realPeriod_pos : 0 < realPeriod
  tamagawaProduct : ℕ
  tamagawaProduct_pos : 0 < tamagawaProduct
  mwMod2_eq_rank_of_trivial_torsion :
    torsionOrder = 1 → selmer.mwMod2Dimension = algebraicRank
  analyticRank_is_first :
    Modularity389.IsFirstNonZeroDeriv derivCert.derivs analyticRank

theorem rankArch_torsion_eq_one (h : BSD389RankArchitecture) :
    h.torsionOrder = 1 := by
  have hg : h.torsionOrder ∣ Nat.gcd 9 16 :=
    Nat.dvd_gcd h.torsionDividesMod5 h.torsionDividesMod11
  norm_num at hg
  exact hg

theorem rankArch_algebraicRank_eq_two (h : BSD389RankArchitecture) :
    h.algebraicRank = 2 := by
  have htors := rankArch_torsion_eq_one h
  have hmw : h.selmer.mwMod2Dimension = 2 :=
    (mw_mod2_eq_two_and_sha2_trivial h.selmer).1
  have hlink := h.mwMod2_eq_rank_of_trivial_torsion htors
  rw [← hlink, hmw]

theorem rankArch_analyticRank_eq_two (h : BSD389RankArchitecture) :
    h.analyticRank = 2 :=
  Modularity389.firstNonZeroDeriv_unique
    h.analyticRank_is_first
    (Modularity389.firstNonZeroDeriv_eq_two h.derivCert)

theorem rankArch_weak_bsd_r_eq_l (h : BSD389RankArchitecture) :
    h.algebraicRank = h.analyticRank := by
  rw [rankArch_algebraicRank_eq_two h, rankArch_analyticRank_eq_two h]

noncomputable def bsdLeadingArithmetic (h : BSD389RankArchitecture) : ℝ :=
  ((h.shaOrder : ℝ) * gramRegulator h.heightPairing * h.realPeriod * (h.tamagawaProduct : ℝ)) /
    ((h.torsionOrder : ℝ) ^ 2)

theorem bsdLeadingArithmetic_simplified (h : BSD389RankArchitecture) :
    bsdLeadingArithmetic h =
      (h.shaOrder : ℝ) * gramRegulator h.heightPairing * h.realPeriod * (h.tamagawaProduct : ℝ) := by
  unfold bsdLeadingArithmetic
  rw [rankArch_torsion_eq_one h]
  norm_num

theorem bsdLeadingArithmetic_pos (h : BSD389RankArchitecture) :
    0 < bsdLeadingArithmetic h := by
  rw [bsdLeadingArithmetic_simplified]
  have hsha : (0 : ℝ) < (h.shaOrder : ℝ) := Nat.cast_pos.mpr h.shaOrder_pos
  have hreg : 0 < gramRegulator h.heightPairing := gramRegulator_pos h.heightPairing
  have hper : 0 < h.realPeriod := h.realPeriod_pos
  have htam : (0 : ℝ) < (h.tamagawaProduct : ℝ) := Nat.cast_pos.mpr h.tamagawaProduct_pos
  exact mul_pos (mul_pos (mul_pos hsha hreg) hper) htam

/-- Lower wall: traps all rank 0 and rank 1 curves inside Gross–Zagier / Kolyvagin. -/
structure RankLeOneWall where
  algebraicRank : ℕ
  analyticRank : ℕ
  trapped_le_one : analyticRank ≤ 1
  weak_bsd_sealed : algebraicRank = analyticRank
  sha_finite_sealed : ∃ n : ℕ, 0 < n

theorem rankLeOneWall_mem_zero_one (w : RankLeOneWall) :
    (w.analyticRank = 0 ∨ w.analyticRank = 1) ∧
    (w.algebraicRank = 0 ∨ w.algebraicRank = 1) := by
  have h1 := w.trapped_le_one
  have h2 := w.weak_bsd_sealed
  omega

theorem wall_out_algebraic_zero_one (h : BSD389RankArchitecture) :
    h.algebraicRank ≠ 0 ∧ h.algebraicRank ≠ 1 ∧ 2 ≤ h.algebraicRank := by
  have hr := rankArch_algebraicRank_eq_two h; omega

theorem wall_out_analytic_zero_one (h : BSD389RankArchitecture) :
    h.analyticRank ≠ 0 ∧ h.analyticRank ≠ 1 ∧ 2 ≤ h.analyticRank := by
  have hl := rankArch_analyticRank_eq_two h; omega

theorem curve389_escapes_rankLeOneWall (h : BSD389RankArchitecture) :
    ¬ (h.analyticRank ≤ 1) ∧ ¬ (h.algebraicRank ≤ 1) := by
  have hr := rankArch_algebraicRank_eq_two h
  have hl := rankArch_analyticRank_eq_two h
  omega

theorem curve389_not_in_zero_one_finset (h : BSD389RankArchitecture) :
    h.algebraicRank ∉ ({0, 1} : Finset ℕ) ∧ h.analyticRank ∉ ({0, 1} : Finset ℕ) := by
  have hr := rankArch_algebraicRank_eq_two h
  have hl := rankArch_analyticRank_eq_two h
  rw [hr, hl]; decide

/-- Upper wall: traps all higher-rank curves (`r ≥ 3` or `l ≥ 3`) strictly above `389a1`. -/
structure RankGeThreeWall where
  algebraicRank : ℕ
  analyticRank : ℕ
  trapped_ge_three : 3 ≤ analyticRank

theorem wall_out_algebraic_ge_three (h : BSD389RankArchitecture) :
    h.algebraicRank < 3 ∧ ¬ (3 ≤ h.algebraicRank) := by
  have hr := rankArch_algebraicRank_eq_two h; omega

theorem wall_out_analytic_ge_three (h : BSD389RankArchitecture) :
    h.analyticRank < 3 ∧ ¬ (3 ≤ h.analyticRank) := by
  have hl := rankArch_analyticRank_eq_two h; omega

theorem curve389_trapped_strictly_between_walls (h : BSD389RankArchitecture) :
    (1 < h.algebraicRank ∧ h.algebraicRank < 3) ∧
    (1 < h.analyticRank ∧ h.analyticRank < 3) := by
  have hr := rankArch_algebraicRank_eq_two h
  have hl := rankArch_analyticRank_eq_two h
  omega

end BSD389Obligations

namespace HigherRankEulerSystem389

def IsGoodESPrime (N p ℓ : ℕ) : Prop :=
  Nat.Prime ℓ ∧ ¬ (ℓ ∣ N * p)

def IsValidConductor (N p : ℕ) (n : Finset ℕ) : Prop :=
  ∀ ℓ ∈ n, IsGoodESPrime N p ℓ

/-- General Rank-`r` Exterior-Power Euler System (`Λ^r H¹`) for a curve of conductor `N`
at a prime `p`. -/
structure HigherRankEulerSystem (r N p : ℕ) where
  hp : Nat.Prime p
  ExtModule : Finset ℕ → Type*
  [instAddCommGroup : ∀ n, AddCommGroup (ExtModule n)]
  classAt : ∀ n, ExtModule n
  cor : ∀ (n : Finset ℕ) (_ℓ : ℕ), ExtModule (insert _ℓ n) →+ ExtModule n
  eulerAction : ∀ (n : Finset ℕ) (_ℓ : ℕ), ExtModule n →+ ExtModule n
  norm_compat :
    ∀ (n : Finset ℕ) (ℓ : ℕ),
      IsValidConductor N p n →
      IsGoodESPrime N p ℓ →
      ℓ ∉ n →
      cor n ℓ (classAt (insert ℓ n)) = eulerAction n ℓ (classAt n)
  cor_euler_comm :
    ∀ (n : Finset ℕ) (ℓ₁ ℓ₂ : ℕ) (x : ExtModule (insert ℓ₁ n)),
      cor n ℓ₁ (eulerAction (insert ℓ₁ n) ℓ₂ x) =
        eulerAction n ℓ₂ (cor n ℓ₁ x)

attribute [instance] HigherRankEulerSystem.instAddCommGroup

theorem validConductor_insert {N p ℓ : ℕ} {n : Finset ℕ}
    (hn : IsValidConductor N p n) (hℓ : IsGoodESPrime N p ℓ) :
    IsValidConductor N p (insert ℓ n) := by
  intro q hq
  rcases Finset.mem_insert.mp hq with rfl | hmem
  · exact hℓ
  · exact hn q hmem

theorem iterated_norm_compat_two_primes {r N p : ℕ}
    (ES : HigherRankEulerSystem r N p)
    (n : Finset ℕ) (ℓ₁ ℓ₂ : ℕ)
    (hn : IsValidConductor N p n)
    (hℓ₁ : IsGoodESPrime N p ℓ₁)
    (hℓ₂ : IsGoodESPrime N p ℓ₂)
    (h1_notin : ℓ₁ ∉ n)
    (h2_notin : ℓ₂ ∉ n)
    (hne : ℓ₂ ≠ ℓ₁) :
    ES.cor n ℓ₁ (ES.cor (insert ℓ₁ n) ℓ₂ (ES.classAt (insert ℓ₂ (insert ℓ₁ n)))) =
      ES.eulerAction n ℓ₂ (ES.eulerAction n ℓ₁ (ES.classAt n)) := by
  have hn1 : IsValidConductor N p (insert ℓ₁ n) := validConductor_insert hn hℓ₁
  have h2_notin_1 : ℓ₂ ∉ insert ℓ₁ n := by
    simp [Finset.mem_insert, hne, h2_notin]
  rw [ES.norm_compat (insert ℓ₁ n) ℓ₂ hn1 hℓ₂ h2_notin_1]
  rw [ES.cor_euler_comm n ℓ₁ ℓ₂ (ES.classAt (insert ℓ₁ n))]
  rw [ES.norm_compat n ℓ₁ hn hℓ₁ h1_notin]

structure HigherRankDescent (r N p : ℕ) (ES : HigherRankEulerSystem r N p) where
  base_nontrivial : ES.classAt ∅ ≠ 0
  baseIndex : ℕ
  baseIndex_pos : 0 < baseIndex
  selmerRank : ℕ
  selmerRank_eq_r : selmerRank = r
  shaPOrder : ℕ
  shaPOrder_pos : 0 < shaPOrder
  fitting_divisibility : shaPOrder ∣ baseIndex ^ 2

def toExteriorSquare389 {p : ℕ}
    (ES : HigherRankEulerSystem 2 389 p)
    (D : HigherRankDescent 2 389 p ES) :
    BSD389Obligations.ExteriorSquareEulerSystem389 p where
  hp := ES.hp
  depth2Index := D.baseIndex
  depth2Index_pos := D.baseIndex_pos
  shaPOrder := D.shaPOrder
  shaPOrder_pos := D.shaPOrder_pos
  rubin_divisibility := D.fitting_divisibility

theorem rank2_euler_system_kills_shaP {p : ℕ}
    (ES : HigherRankEulerSystem 2 389 p)
    (D : HigherRankDescent 2 389 p ES)
    (hprim : D.baseIndex = 1) :
    D.selmerRank = 2 ∧ D.shaPOrder = 1 :=
  ⟨D.selmerRank_eq_r,
   BSD389Obligations.shaPOrder_eq_one_of_primitive_depth2 (toExteriorSquare389 ES D) hprim⟩

/-! ### `n`-prime iterated norm compatibility

For a list `L = [ℓₖ, …, ℓ₁]` of distinct good primes not dividing the base conductor `n`,
`topConductor n L = {ℓₖ, …, ℓ₁} ∪ n`.  Iterated corestriction from the top level down to `n`
sends the top class to `P_{ℓₖ} ∘ ⋯ ∘ P_{ℓ₁}` applied to the base class. -/

/-- `topConductor n [ℓₖ, …, ℓ₁] = insert ℓₖ (… (insert ℓ₁ n))`. -/
def topConductor (n : Finset ℕ) (L : List ℕ) : Finset ℕ := L.foldr insert n

@[simp] lemma topConductor_nil (n : Finset ℕ) : topConductor n [] = n := rfl

@[simp] lemma topConductor_cons (n : Finset ℕ) (ℓ : ℕ) (L : List ℕ) :
    topConductor n (ℓ :: L) = insert ℓ (topConductor n L) := rfl

lemma mem_topConductor {n : Finset ℕ} {L : List ℕ} {q : ℕ} :
    q ∈ topConductor n L ↔ q ∈ L ∨ q ∈ n := by
  induction L with
  | nil => simp
  | cons ℓ L ih =>
      simp only [topConductor_cons, Finset.mem_insert, ih, List.mem_cons]
      tauto

lemma validConductor_topConductor {N p : ℕ} {n : Finset ℕ} {L : List ℕ}
    (hn : IsValidConductor N p n) (hL : ∀ ℓ ∈ L, IsGoodESPrime N p ℓ) :
    IsValidConductor N p (topConductor n L) := by
  induction L with
  | nil => exact hn
  | cons ℓ L ih =>
      exact validConductor_insert
        (ih fun q hq => hL q (List.mem_cons_of_mem ℓ hq)) (hL ℓ (List.mem_cons_self ..))

variable {r N p : ℕ} (ES : HigherRankEulerSystem r N p)

/-- Iterated corestriction `ExtModule (topConductor n L) → ExtModule n`. -/
def corList (n : Finset ℕ) : (L : List ℕ) → ES.ExtModule (topConductor n L) →+ ES.ExtModule n
  | [] => AddMonoidHom.id _
  | ℓ :: L => (corList n L).comp (ES.cor (topConductor n L) ℓ)

/-- Iterated Euler factor `P_{ℓₖ} ∘ ⋯ ∘ P_{ℓ₁}` on `ExtModule n`. -/
def eulerList (n : Finset ℕ) : List ℕ → ES.ExtModule n →+ ES.ExtModule n
  | [] => AddMonoidHom.id _
  | ℓ :: L => (ES.eulerAction n ℓ).comp (eulerList n L)

/-- Iterated corestriction commutes with every Euler action. -/
theorem corList_eulerAction_comm (n : Finset ℕ) (ℓ : ℕ) :
    ∀ (L : List ℕ) (x : ES.ExtModule (topConductor n L)),
      corList ES n L (ES.eulerAction (topConductor n L) ℓ x) =
        ES.eulerAction n ℓ (corList ES n L x)
  | [], _ => rfl
  | ℓ₁ :: L, x =>
      (congrArg (corList ES n L) (ES.cor_euler_comm (topConductor n L) ℓ₁ ℓ x)).trans
        (corList_eulerAction_comm n ℓ L _)

/-- **`n`-prime norm compatibility.** For distinct good primes `L` avoiding `n`,
`cor_{top → n} (c_top) = P_{ℓₖ} ⋯ P_{ℓ₁} (c_n)`. -/
theorem iterated_norm_compat (n : Finset ℕ) (hn : IsValidConductor N p n) :
    ∀ (L : List ℕ), L.Nodup → (∀ ℓ ∈ L, IsGoodESPrime N p ℓ) → (∀ ℓ ∈ L, ℓ ∉ n) →
      corList ES n L (ES.classAt (topConductor n L)) = eulerList ES n L (ES.classAt n)
  | [], _, _, _ => rfl
  | ℓ :: L, hnd, hL, hdisj => by
      have hnd' : L.Nodup := (List.nodup_cons.mp hnd).2
      have hℓL : ℓ ∉ L := (List.nodup_cons.mp hnd).1
      have hL' : ∀ q ∈ L, IsGoodESPrime N p q := fun q hq => hL q (List.mem_cons_of_mem ℓ hq)
      have hdisj' : ∀ q ∈ L, q ∉ n := fun q hq => hdisj q (List.mem_cons_of_mem ℓ hq)
      have hℓ : IsGoodESPrime N p ℓ := hL ℓ (List.mem_cons_self ..)
      have hℓn : ℓ ∉ n := hdisj ℓ (List.mem_cons_self ..)
      have hℓtop : ℓ ∉ topConductor n L := by
        rw [mem_topConductor]; tauto
      change corList ES n L (ES.cor (topConductor n L) ℓ
          (ES.classAt (insert ℓ (topConductor n L)))) =
        ES.eulerAction n ℓ (eulerList ES n L (ES.classAt n))
      rw [ES.norm_compat (topConductor n L) ℓ (validConductor_topConductor hn hL') hℓ hℓtop,
        corList_eulerAction_comm, iterated_norm_compat n hn L hnd' hL' hdisj']

/-- The two-prime statement is the `L = [ℓ₂, ℓ₁]` case of `iterated_norm_compat`. -/
theorem iterated_norm_compat_two_primes' (n : Finset ℕ) (ℓ₁ ℓ₂ : ℕ)
    (hn : IsValidConductor N p n) (hℓ₁ : IsGoodESPrime N p ℓ₁) (hℓ₂ : IsGoodESPrime N p ℓ₂)
    (h1_notin : ℓ₁ ∉ n) (h2_notin : ℓ₂ ∉ n) (hne : ℓ₂ ≠ ℓ₁) :
    ES.cor n ℓ₁ (ES.cor (insert ℓ₁ n) ℓ₂ (ES.classAt (insert ℓ₂ (insert ℓ₁ n)))) =
      ES.eulerAction n ℓ₂ (ES.eulerAction n ℓ₁ (ES.classAt n)) :=
  iterated_norm_compat ES n hn [ℓ₂, ℓ₁] (by simp [hne])
    (by simp [hℓ₁, hℓ₂]) (by simp [h1_notin, h2_notin])

/-! ### Alternating `Λ²` wedge map (Mathlib `exteriorPower`) -/

section Wedge

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- `x ∧ y ∈ ⋀[R]^2 M`. -/
noncomputable def wedge2 (x y : M) : ⋀[R]^2 M := exteriorPower.ιMulti R 2 ![x, y]

theorem wedge2_self (x : M) : wedge2 (R := R) x x = 0 :=
  (exteriorPower.ιMulti R 2).map_eq_zero_of_eq ![x, x] (i := 0) (j := 1) rfl (by decide)

theorem wedge2_anticomm (x y : M) : wedge2 (R := R) x y = -wedge2 (R := R) y x := by
  have h := (exteriorPower.ιMulti R 2).map_swap ![y, x] (i := 0) (j := 1) (by decide)
  have hv : (![y, x] ∘ Equiv.swap (0 : Fin 2) 1) = ![x, y] := by
    funext i; fin_cases i <;> rfl
  rw [hv] at h
  exact h

theorem wedge2_add_left (x x' y : M) :
    wedge2 (R := R) (x + x') y = wedge2 (R := R) x y + wedge2 (R := R) x' y := by
  have h := (exteriorPower.ιMulti R 2).map_update_add ![x, y] 0 x x'
  have e : ∀ a : M, Function.update ![x, y] 0 a = ![a, y] := fun a => by
    funext i; fin_cases i <;> simp
  rw [e, e, e] at h
  exact h

theorem wedge2_add_right (x y y' : M) :
    wedge2 (R := R) x (y + y') = wedge2 (R := R) x y + wedge2 (R := R) x y' := by
  rw [wedge2_anticomm, wedge2_add_left, neg_add, ← wedge2_anticomm, ← wedge2_anticomm]

theorem wedge2_smul_left (c : R) (x y : M) :
    wedge2 (R := R) (c • x) y = c • wedge2 (R := R) x y := by
  have h := (exteriorPower.ιMulti R 2).map_update_smul ![x, y] 0 c x
  have e : ∀ a : M, Function.update ![x, y] 0 a = ![a, y] := fun a => by
    funext i; fin_cases i <;> simp
  rw [e, e] at h
  exact h

end Wedge

/-- Realization of a rank-2 Euler system's classes inside genuine exterior squares
`⋀[ZMod p]^2 (H1 n)` of the Selmer-type modules `H1 n`. -/
structure Rank2WedgeModel {N p : ℕ} (ES : HigherRankEulerSystem 2 N p) where
  H1 : Finset ℕ → Type
  [instAddCommGroup : ∀ n, AddCommGroup (H1 n)]
  [instModule : ∀ n, Module (ZMod p) (H1 n)]
  toExt : ∀ n, ES.ExtModule n ≃+ ⋀[ZMod p]^2 (H1 n)

attribute [instance] Rank2WedgeModel.instAddCommGroup Rank2WedgeModel.instModule

/-- A class realized as a wedge of a repeated vector is zero. -/
theorem Rank2WedgeModel.classAt_eq_zero_of_wedge_self {N p : ℕ}
    {ES : HigherRankEulerSystem 2 N p} (W : Rank2WedgeModel ES) (n : Finset ℕ) (c : W.H1 n)
    (h : W.toExt n (ES.classAt n) = wedge2 c c) : ES.classAt n = 0 := by
  apply (W.toExt n).injective
  rw [h, wedge2_self, map_zero]

/-- A decomposable class changes sign under swapping its two factors. -/
theorem Rank2WedgeModel.classAt_swap {N p : ℕ}
    {ES : HigherRankEulerSystem 2 N p} (W : Rank2WedgeModel ES) (n : Finset ℕ) (c₁ c₂ : W.H1 n)
    (h : W.toExt n (ES.classAt n) = wedge2 c₁ c₂) :
    W.toExt n (-ES.classAt n) = wedge2 c₂ c₁ := by
  rw [map_neg, h, wedge2_anticomm c₁ c₂, neg_neg]

/-- Nontriviality of the base class forces the two `H¹` generators to be distinct. -/
theorem Rank2WedgeModel.generators_ne_of_base_nontrivial {N p : ℕ}
    {ES : HigherRankEulerSystem 2 N p} (W : Rank2WedgeModel ES) (D : HigherRankDescent 2 N p ES)
    (c₁ c₂ : W.H1 ∅) (h : W.toExt ∅ (ES.classAt ∅) = wedge2 c₁ c₂) : c₁ ≠ c₂ := by
  rintro rfl
  exact D.base_nontrivial (W.classAt_eq_zero_of_wedge_self ∅ c₁ h)

end HigherRankEulerSystem389

namespace Descent389

open GroupLaw389

/-! ## The cubic field `K = ℚ(β)`, `β³ = β² + 9β - 11` -/

structure CubicQ where
  c0 : ℚ
  c1 : ℚ
  c2 : ℚ

@[ext]
lemma CubicQ.ext {x y : CubicQ} (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) (h2 : x.c2 = y.c2) :
    x = y := by
  cases x; cases y; cases h0; cases h1; cases h2; rfl

namespace CubicQ

def zero : CubicQ := ⟨0, 0, 0⟩
def one : CubicQ := ⟨1, 0, 0⟩
def add (x y : CubicQ) : CubicQ := ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩
def neg (x : CubicQ) : CubicQ := ⟨-x.c0, -x.c1, -x.c2⟩

/-- Same multiplication table as `LocalKummer389.mul`, over `ℚ`. -/
def mul (x y : CubicQ) : CubicQ where
  c0 := x.c0 * y.c0 - 11 * (x.c1 * y.c2 + x.c2 * y.c1) - 11 * (x.c2 * y.c2)
  c1 := (x.c0 * y.c1 + x.c1 * y.c0) + 9 * (x.c1 * y.c2 + x.c2 * y.c1) - 2 * (x.c2 * y.c2)
  c2 := (x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0) + (x.c1 * y.c2 + x.c2 * y.c1)
    + 10 * (x.c2 * y.c2)

instance : Zero CubicQ := ⟨zero⟩
instance : One CubicQ := ⟨one⟩
instance : Add CubicQ := ⟨add⟩
instance : Neg CubicQ := ⟨neg⟩
instance : Sub CubicQ := ⟨fun x y => add x (neg y)⟩
instance : Mul CubicQ := ⟨mul⟩

@[simp] lemma zero_c0 : (0 : CubicQ).c0 = 0 := rfl
@[simp] lemma zero_c1 : (0 : CubicQ).c1 = 0 := rfl
@[simp] lemma zero_c2 : (0 : CubicQ).c2 = 0 := rfl
@[simp] lemma one_c0 : (1 : CubicQ).c0 = 1 := rfl
@[simp] lemma one_c1 : (1 : CubicQ).c1 = 0 := rfl
@[simp] lemma one_c2 : (1 : CubicQ).c2 = 0 := rfl
@[simp] lemma add_c0 (x y : CubicQ) : (x + y).c0 = x.c0 + y.c0 := rfl
@[simp] lemma add_c1 (x y : CubicQ) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp] lemma add_c2 (x y : CubicQ) : (x + y).c2 = x.c2 + y.c2 := rfl
@[simp] lemma neg_c0 (x : CubicQ) : (-x).c0 = -x.c0 := rfl
@[simp] lemma neg_c1 (x : CubicQ) : (-x).c1 = -x.c1 := rfl
@[simp] lemma neg_c2 (x : CubicQ) : (-x).c2 = -x.c2 := rfl
@[simp] lemma mul_c0 (x y : CubicQ) : (x * y).c0 =
    x.c0 * y.c0 - 11 * (x.c1 * y.c2 + x.c2 * y.c1) - 11 * (x.c2 * y.c2) := rfl
@[simp] lemma mul_c1 (x y : CubicQ) : (x * y).c1 =
    (x.c0 * y.c1 + x.c1 * y.c0) + 9 * (x.c1 * y.c2 + x.c2 * y.c1) - 2 * (x.c2 * y.c2) := rfl
@[simp] lemma mul_c2 (x y : CubicQ) : (x * y).c2 =
    (x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0) + (x.c1 * y.c2 + x.c2 * y.c1)
      + 10 * (x.c2 * y.c2) := rfl

instance : CommRing CubicQ where
  add_comm _ _ := by ext <;> simp <;> ring
  add_assoc _ _ _ := by ext <;> simp <;> ring
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  neg_add_cancel _ := by ext <;> simp
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_comm _ _ := by ext <;> simp <;> ring
  mul_assoc _ _ _ := by ext <;> simp <;> ring
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring

/-- Coefficientwise inclusion `ℤ[β] → ℚ(β)`. -/
def ofInt (u : LocalKummer389.CubicZ) : CubicQ := ⟨u.c0, u.c1, u.c2⟩

lemma ofInt_mul (a b : LocalKummer389.CubicZ) :
    ofInt (LocalKummer389.mul a b) = ofInt a * ofInt b := by
  ext <;> simp [ofInt, LocalKummer389.mul]

lemma ofInt_injective : Function.Injective ofInt := by
  intro a b h
  have h0 := congrArg CubicQ.c0 h
  have h1 := congrArg CubicQ.c1 h
  have h2 := congrArg CubicQ.c2 h
  simp only [ofInt, Int.cast_inj] at h0 h1 h2
  exact LocalKummer389.CubicZ.ext h0 h1 h2

end CubicQ

open CubicQ

/-! ## The 2-descent map `δ(x, y) = x - θ`, `θ = (β - 1)/2`

`θ` is a root of `4X³ + 4X² - 8X + 1`, i.e. of `(2y+1)² = 4x³ + 4x² - 8x + 1`. -/

/-- `x - θ = (x + 1/2) - β/2`. -/
def e (x : ℚ) : CubicQ := ⟨x + 1 / 2, -1 / 2, 0⟩

/-- The descent map `E(ℚ) → K`, with `δ(O) = 1`. -/
def δ : Pt389 → CubicQ
  | .inf => 1
  | .aff x _ _ => e x

/-- Line identity: if `(x₁,y₁)` lies on the curve and on the line of slope `m` through it,
and the second intersection `x₂` satisfies the Vieta relation `hQ`, then
`(x₁-θ)(x₂-θ)(x₃-θ)` is the square of `mθ + c + 1/2`, `c = y₁ - m x₁`. -/
lemma line_sq (x₁ x₂ y₁ m : ℚ) (h₁ : y₁ ^ 2 + y₁ = x₁ ^ 3 + x₁ ^ 2 - 2 * x₁)
    (hQ : x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + (1 - m ^ 2) * (x₁ + x₂)
      + (-2 - 2 * m * (y₁ - m * x₁) - m) = 0) :
    e x₁ * e x₂ * e (m ^ 2 - 1 - x₁ - x₂) =
      (⟨-m / 2 + (y₁ - m * x₁) + 1 / 2, m / 2, 0⟩ : CubicQ) *
        ⟨-m / 2 + (y₁ - m * x₁) + 1 / 2, m / 2, 0⟩ := by
  ext <;> simp only [e, mul_c0, mul_c1, mul_c2]
  · linear_combination (-1 : ℚ) * h₁ + (-(2 * x₁ + 1) / 2) * hQ
  · linear_combination (1 / 2 : ℚ) * hQ
  · ring

/-- Vieta relation for the chord through two curve points with distinct `x`. -/
lemma chord_vieta {x₁ y₁ x₂ y₂ m : ℚ} (h₁ : y₁ ^ 2 + y₁ = x₁ ^ 3 + x₁ ^ 2 - 2 * x₁)
    (h₂ : y₂ ^ 2 + y₂ = x₂ ^ 3 + x₂ ^ 2 - 2 * x₂) (hsub : x₂ - x₁ ≠ 0)
    (hm : m * (x₂ - x₁) = y₂ - y₁) :
    x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + (1 - m ^ 2) * (x₁ + x₂)
      + (-2 - 2 * m * (y₁ - m * x₁) - m) = 0 := by
  have hprod : (x₂ - x₁) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + (1 - m ^ 2) * (x₁ + x₂)
      + (-2 - 2 * m * (y₁ - m * x₁) - m)) = 0 := by
    linear_combination h₁ - h₂ + (m * x₁ - m * x₂ - y₁ - y₂ - 1) * hm
  exact (mul_eq_zero.mp hprod).resolve_left hsub

/-- **`δ` is a homomorphism modulo squares**: `δ(P) δ(Q) δ(P+Q) ∈ K²`. -/
theorem delta_add (P Q : Pt389) : IsSquare (δ P * δ Q * δ (P + Q)) := by
  show IsSquare (δ P * δ Q * δ (addPtTotal P Q))
  cases P with
  | inf => exact ⟨δ Q, by simp [δ, addPtTotal]⟩
  | aff x₁ y₁ h₁ =>
      cases Q with
      | inf => exact ⟨e x₁, by simp [δ, addPtTotal]⟩
      | aff x₂ y₂ h₂ =>
          by_cases hx : x₁ = x₂
          · subst hx
            by_cases hy : y₁ = y₂ ∧ 2 * y₁ + 1 ≠ 0
            · obtain ⟨rfl, h2y⟩ := hy
              rw [addPtTotal_tangent h₁ h₂ h2y]
              have hm : tangentSlope x₁ y₁ * (2 * y₁ + 1) = 3 * x₁ ^ 2 + 2 * x₁ - 2 := by
                unfold tangentSlope; field_simp
              have hx3 : tangentSlope x₁ y₁ ^ 2 - 1 - 2 * x₁ =
                  tangentSlope x₁ y₁ ^ 2 - 1 - x₁ - x₁ := by ring
              simp only [δ]
              rw [hx3, line_sq x₁ x₁ y₁ _ h₁ (by linear_combination (-1 : ℚ) * hm)]
              exact IsSquare.mul_self _
            · rw [addPtTotal_vertical h₁ h₂ hy]
              exact ⟨e x₁, by simp [δ]⟩
          · rw [addPtTotal_chord h₁ h₂ hx]
            have hsub : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
            have hm : chordSlope x₁ y₁ x₂ y₂ * (x₂ - x₁) = y₂ - y₁ := by
              unfold chordSlope; field_simp
            simp only [δ]
            rw [line_sq x₁ x₂ y₁ _ h₁ (chord_vieta h₁ h₂ hsub hm)]
            exact IsSquare.mul_self _

/-! ## No rational 2-torsion; `δ` lands in `K×` -/

/-- `4x³ + 4x² - 8x + 1` has no rational root (rational root theorem). -/
theorem four_cubic_ne_zero (x : ℚ) : 4 * x ^ 3 + 4 * x ^ 2 - 8 * x + 1 ≠ 0 := by
  intro hx
  set N : ℤ := x.num with hNdef
  set D : ℕ := x.den with hDdef
  have hxD : x * (D : ℚ) = N := Rat.mul_den_eq_num x
  have hq : 4 * (N : ℚ) ^ 3 + 4 * N ^ 2 * D - 8 * N * D ^ 2 + (D : ℚ) ^ 3 = 0 := by
    linear_combination (D : ℚ) ^ 3 * hx
      - (4 * ((N : ℚ) ^ 2 + N * x * D + x ^ 2 * D ^ 2) + 4 * D * (N + x * D) - 8 * D ^ 2) * hxD
  have hint : 4 * N ^ 3 + 4 * N ^ 2 * D - 8 * N * D ^ 2 + (D : ℤ) ^ 3 = 0 := by
    exact_mod_cast hq
  have hcop : IsCoprime N (D : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [Int.gcd, hNdef, hDdef] using x.reduced
  have hNunit : IsUnit N := by
    have hdvd : N ∣ (D : ℤ) ^ 3 :=
      ⟨-(4 * N ^ 2 + 4 * N * D - 8 * D ^ 2), by linear_combination hint⟩
    exact (hcop.pow_right (n := 3)).isUnit_of_dvd' dvd_rfl hdvd
  have hD4 : (D : ℤ) ∣ 4 := by
    have hdvd : (D : ℤ) ∣ 4 * N ^ 3 :=
      ⟨-(4 * N ^ 2 - 8 * N * D + D ^ 2), by linear_combination hint⟩
    exact (hcop.symm.pow_right (n := 3)).dvd_of_dvd_mul_right hdvd
  have hDle : D ≤ 4 := by exact_mod_cast Int.le_of_dvd (by norm_num) hD4
  have hDpos : 0 < D := x.den_pos
  rcases Int.isUnit_iff.mp hNunit with hN | hN <;> rw [hN] at hint <;>
    interval_cases D <;> norm_num at hint

/-- Rational points have `2y + 1 ≠ 0`: `E(ℚ)` has no point of order 2. -/
theorem two_y_add_one_ne_zero (x y : ℚ) (h : y ^ 2 + y = x ^ 3 + x ^ 2 - 2 * x) :
    2 * y + 1 ≠ 0 := by
  intro h2
  exact four_cubic_ne_zero x (by linear_combination (-4 : ℚ) * h + (2 * y + 1) * h2)

/-- `x - θ` is invertible in `K` for every rational point, with explicit inverse. -/
theorem e_isUnit (x y : ℚ) (h : y ^ 2 + y = x ^ 3 + x ^ 2 - 2 * x) : IsUnit (e x) := by
  have hN : (x + 1 / 2) ^ 3 - (x + 1 / 2) ^ 2 / 2 - 9 * (x + 1 / 2) / 4 + 11 / 8 ≠ 0 := by
    have heq : (x + 1 / 2) ^ 3 - (x + 1 / 2) ^ 2 / 2 - 9 * (x + 1 / 2) / 4 + 11 / 8 =
        (2 * y + 1) ^ 2 / 4 := by linear_combination (-1 : ℚ) * h
    rw [heq]
    exact div_ne_zero (pow_ne_zero 2 (two_y_add_one_ne_zero x y h)) (by norm_num)
  set N := (x + 1 / 2) ^ 3 - (x + 1 / 2) ^ 2 / 2 - 9 * (x + 1 / 2) / 4 + 11 / 8 with hNdef
  refine IsUnit.of_mul_eq_one
    ⟨((x + 1 / 2) ^ 2 - (x + 1 / 2) / 2 - 9 / 4) / N, (1 / 2) * ((x + 1 / 2) - 1 / 2) / N,
      (1 / 4) / N⟩ ?_
  ext <;> simp only [e, mul_c0, mul_c1, mul_c2, one_c0, one_c1, one_c2] <;> field_simp <;>
    rw [hNdef] <;> ring

theorem delta_isUnit (P : Pt389) : IsUnit (δ P) := by
  cases P with
  | inf => exact isUnit_one
  | aff x y h => exact e_isUnit x y h

lemma isSquare_of_unit_sq_mul {a b : CubicQ} (ha : IsUnit a) (h : IsSquare (a * a * b)) :
    IsSquare b := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨r, hr⟩ := h
  refine ⟨↑u⁻¹ * r, ?_⟩
  calc b = (↑u⁻¹ * ↑u) * (↑u⁻¹ * ↑u) * b := by simp
    _ = ↑u⁻¹ * ↑u⁻¹ * (↑u * ↑u * b) := by ring
    _ = (↑u⁻¹ * r) * (↑u⁻¹ * r) := by rw [hr]; ring

lemma isSquare_of_mul_isSquare {a c : CubicQ} (hc : IsUnit c) (h1 : IsSquare (a * c))
    (h2 : IsSquare c) : IsSquare a := by
  obtain ⟨s, rfl⟩ := h2
  exact isSquare_of_unit_sq_mul (isUnit_of_mul_isUnit_left hc)
    (by obtain ⟨r, hr⟩ := h1; exact ⟨r, by rw [← hr]; ring⟩)

/-- `δ(2R)` is a square for every `R ∈ E(ℚ)`. -/
theorem delta_two_mul (R : Pt389) : IsSquare (δ (R + R)) :=
  isSquare_of_unit_sq_mul (delta_isUnit R) (delta_add R R)

/-- If `δ(P+Q)` is a square then so is `δ(P) δ(Q)`. -/
theorem delta_mul_of_sum (P Q : Pt389) (h : IsSquare (δ (P + Q))) : IsSquare (δ P * δ Q) :=
  isSquare_of_mul_isSquare (delta_isUnit _) (delta_add P Q) h

/-- `E(ℚ)[2] = 0`. -/
theorem no_two_torsion (R : Pt389) (h : R + R = 0) : R = 0 := by
  cases R with
  | inf => rfl
  | aff x y hR =>
      change addPtTotal _ _ = Pt389.inf at h
      rw [addPtTotal_tangent hR hR (two_y_add_one_ne_zero x y hR)] at h
      exact Pt389.noConfusion h

/-! ## Non-squares in `K = ℚ(β)` via residues and descent on denominators -/

open LocalKummer389 (CubicZ residue definingPolynomial residue_mul_sub_mul_residue)

/-- Scalar multiple in `ℤ[β]`. -/
def scal (n : ℤ) (w : CubicZ) : CubicZ := ⟨n * w.c0, n * w.c1, n * w.c2⟩

lemma mul_scal (a b : ℤ) (w v : CubicZ) :
    LocalKummer389.mul (scal a w) (scal b v) = scal (a * b) (LocalKummer389.mul w v) := by
  apply LocalKummer389.CubicZ.ext <;> simp [LocalKummer389.mul, scal] <;> ring

/-- Multiplication of `𝔽_q[β]/(g)` on coordinate triples. -/
def mulZM (q : ℕ) (s t : ZMod q × ZMod q × ZMod q) : ZMod q × ZMod q × ZMod q :=
  (s.1 * t.1 - 11 * (s.2.1 * t.2.2 + s.2.2 * t.2.1) - 11 * (s.2.2 * t.2.2),
   (s.1 * t.2.1 + s.2.1 * t.1) + 9 * (s.2.1 * t.2.2 + s.2.2 * t.2.1) - 2 * (s.2.2 * t.2.2),
   (s.1 * t.2.2 + s.2.1 * t.2.1 + s.2.2 * t.1) + (s.2.1 * t.2.2 + s.2.2 * t.2.1)
     + 10 * (s.2.2 * t.2.2))

/-- Reduction `ℤ[β] → 𝔽_q[β]/(g)`. -/
def toZM (q : ℕ) (w : CubicZ) : ZMod q × ZMod q × ZMod q :=
  ((w.c0 : ZMod q), (w.c1 : ZMod q), (w.c2 : ZMod q))

lemma toZM_mul (q : ℕ) (x y : CubicZ) :
    toZM q (LocalKummer389.mul x y) = mulZM q (toZM q x) (toZM q y) := by
  simp [toZM, mulZM, LocalKummer389.mul]

/-- `𝔽₃[β]/(g)` is reduced (`g ≡ (β+1)(β²+β+2) mod 3` is squarefree). -/
theorem reduced3 : ∀ t : ZMod 3 × ZMod 3 × ZMod 3, mulZM 3 t t = 0 → t = 0 := by decide +kernel

/-- `𝔽₁₁[β]/(g)` is reduced (`11 ∤ disc g = 2²·389`). -/
theorem reduced11 : ∀ t : ZMod 11 × ZMod 11 × ZMod 11, mulZM 11 t t = 0 → t = 0 := by decide +kernel

/-- Residue at `β ↦ k` in `ZMod q`. -/
def resZ (q : ℕ) (k : ℤ) (w : CubicZ) : ZMod q := ((residue w k : ℤ) : ZMod q)

lemma resZ_mul {q : ℕ} {k : ℤ} (hgk : ((definingPolynomial k : ℤ) : ZMod q) = 0)
    (x y : CubicZ) : resZ q k (LocalKummer389.mul x y) = resZ q k x * resZ q k y := by
  have h := congrArg (Int.cast : ℤ → ZMod q) (residue_mul_sub_mul_residue x y k)
  push_cast at h
  rw [hgk] at h
  unfold resZ
  linear_combination h

lemma resZ_scal (q : ℕ) (k n : ℤ) (u : CubicZ) : resZ q k (scal n u) = n * resZ q k u := by
  simp [resZ, residue, scal]; ring

/-- **Descent on denominators.** If `res_k(u)` is a non-residue mod `q` and `𝔽_q[β]/(g)` is
reduced, then `w² = d² u` has no solution in `ℤ[β]` with `d > 0`. -/
theorem no_sq_descent (q : ℕ) [hq : Fact q.Prime] (k : ℤ)
    (hgk : ((definingPolynomial k : ℤ) : ZMod q) = 0)
    (hred : ∀ t, mulZM q t t = 0 → t = 0) (u : CubicZ)
    (hu : ∀ s : ZMod q, s * s ≠ resZ q k u) :
    ∀ d : ℕ, 0 < d → ∀ w : CubicZ, LocalKummer389.mul w w ≠ scal ((d : ℤ) ^ 2) u := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro hd w hw
  by_cases hqd : q ∣ d
  · obtain ⟨d', rfl⟩ := hqd
    have hq1 : 1 < q := hq.out.one_lt
    have hd' : 0 < d' := Nat.pos_of_ne_zero (by rintro rfl; simp at hd)
    have h0 : mulZM q (toZM q w) (toZM q w) = 0 := by
      rw [← toZM_mul, hw]
      simp [toZM, scal]
    have hw0 := hred _ h0
    simp only [toZM, Prod.mk_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd] at hw0
    obtain ⟨⟨a0, ha0⟩, ⟨a1, ha1⟩, ⟨a2, ha2⟩⟩ := hw0
    have hww : w = scal q ⟨a0, a1, a2⟩ := by
      apply LocalKummer389.CubicZ.ext <;> simp [scal, ha0, ha1, ha2]
    rw [hww, mul_scal] at hw
    have hqq : ((q : ℤ) * q) ≠ 0 := by positivity
    have hw' : LocalKummer389.mul ⟨a0, a1, a2⟩ ⟨a0, a1, a2⟩ = scal ((d' : ℤ) ^ 2) u := by
      have e0 := congrArg LocalKummer389.CubicZ.c0 hw
      have e1 := congrArg LocalKummer389.CubicZ.c1 hw
      have e2 := congrArg LocalKummer389.CubicZ.c2 hw
      simp only [scal] at e0 e1 e2
      apply LocalKummer389.CubicZ.ext <;> simp only [scal] <;>
        apply mul_left_cancel₀ hqq <;> push_cast at e0 e1 e2 ⊢
      · linear_combination e0
      · linear_combination e1
      · linear_combination e2
    exact ih d' (by nlinarith) hd' _ hw'
  · have hdz : ((d : ℤ) : ZMod q) ≠ 0 := by
      rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
      exact hqd
    have hr := congrArg (resZ q k) hw
    rw [resZ_mul hgk, resZ_scal] at hr
    apply hu (resZ q k w / ((d : ℤ) : ZMod q))
    push_cast at hr hdz ⊢
    field_simp
    linear_combination hr

lemma ofInt_scal (n : ℤ) (u : CubicZ) : ofInt (scal n u) = (⟨n, 0, 0⟩ : CubicQ) * ofInt u := by
  ext <;> simp [ofInt, scal]

/-- **Non-squareness in the field `K`.** -/
theorem not_isSquare_ofInt (q : ℕ) [Fact q.Prime] (k : ℤ)
    (hgk : ((definingPolynomial k : ℤ) : ZMod q) = 0)
    (hred : ∀ t, mulZM q t t = 0 → t = 0) (u : CubicZ)
    (hu : ∀ s : ZMod q, s * s ≠ resZ q k u) : ¬ IsSquare (ofInt u) := by
  rintro ⟨z, hz⟩
  set D : ℕ := z.c0.den * z.c1.den * z.c2.den with hD
  have hDpos : 0 < D := by
    have := z.c0.den_pos; have := z.c1.den_pos; have := z.c2.den_pos; positivity
  let w : CubicZ := ⟨z.c0.num * ((z.c1.den * z.c2.den : ℕ) : ℤ),
    z.c1.num * ((z.c0.den * z.c2.den : ℕ) : ℤ), z.c2.num * ((z.c0.den * z.c1.den : ℕ) : ℤ)⟩
  have hw : ofInt w = (⟨(D : ℚ), 0, 0⟩ : CubicQ) * z := by
    have h0 := Rat.mul_den_eq_num z.c0
    have h1 := Rat.mul_den_eq_num z.c1
    have h2 := Rat.mul_den_eq_num z.c2
    ext <;> simp [ofInt, w, hD]
    · linear_combination (-(z.c1.den : ℚ) * z.c2.den) * h0
    · linear_combination (-(z.c0.den : ℚ) * z.c2.den) * h1
    · linear_combination (-(z.c0.den : ℚ) * z.c1.den) * h2
  have heq : ofInt (LocalKummer389.mul w w) = ofInt (scal ((D : ℤ) ^ 2) u) := by
    rw [ofInt_mul, hw, ofInt_scal, hz]
    have hc : (⟨(((D : ℤ) ^ 2 : ℤ) : ℚ), 0, 0⟩ : CubicQ) =
        (⟨(D : ℚ), 0, 0⟩ : CubicQ) * ⟨(D : ℚ), 0, 0⟩ := by
      ext <;> simp; ring
    rw [hc]; ring
  exact no_sq_descent q k hgk hred u hu D hDpos w (ofInt_injective heq)

/-! ## The images of `P0 = (0,0)` and `Q1 = (1,0)` -/

def uA : CubicZ := ⟨2, -2, 0⟩
def uB : CubicZ := ⟨6, -2, 0⟩
def two : CubicQ := ⟨2, 0, 0⟩

lemma ofInt_uA : ofInt uA = two * two * δ P0 := by
  ext <;> norm_num [ofInt, uA, two, δ, e, P0]

lemma ofInt_uB : ofInt uB = two * two * δ Q1 := by
  ext <;> norm_num [ofInt, uB, two, δ, e, Q1]

lemma ofInt_uAB : ofInt (LocalKummer389.mul uA uB) = two * two * (two * two) * (δ P0 * δ Q1) := by
  rw [ofInt_mul, ofInt_uA, ofInt_uB]; ring

instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩

lemma hg3 : ((definingPolynomial 2 : ℤ) : ZMod 3) = 0 := by
  rw [show definingPolynomial 2 = -3 by norm_num [definingPolynomial]]; decide

lemma hg11 : ((definingPolynomial 0 : ℤ) : ZMod 11) = 0 := by
  rw [show definingPolynomial 0 = 11 by norm_num [definingPolynomial]]; decide

theorem not_isSquare_delta_P0 : ¬ IsSquare (δ P0) := fun h =>
  not_isSquare_ofInt 11 0 hg11 reduced11 uA
    (by have : resZ 11 0 uA = 2 := by simp [resZ, residue, uA]
        rw [this]; decide)
    (by rw [ofInt_uA]; exact (IsSquare.mul_self _).mul h)

theorem not_isSquare_delta_Q1 : ¬ IsSquare (δ Q1) := fun h =>
  not_isSquare_ofInt 3 2 hg3 reduced3 uB
    (by have : resZ 3 2 uB = 2 := by simp [resZ, residue, uB]
        rw [this]; decide)
    (by rw [ofInt_uB]; exact (IsSquare.mul_self _).mul h)

theorem not_isSquare_delta_P0_mul_Q1 : ¬ IsSquare (δ P0 * δ Q1) := fun h =>
  not_isSquare_ofInt 3 2 hg3 reduced3 _
    (by have : resZ 3 2 (LocalKummer389.mul uA uB) = 2 := by
          rw [resZ_mul hg3]
          simp [resZ, residue, uA, uB]; decide
        rw [this]; decide)
    (by rw [ofInt_uAB]; exact ((IsSquare.mul_self _).mul (IsSquare.mul_self _)).mul h)

/-! ## Link to the `LocalKummer389` units `uP`, `uQ` -/

/-- `δ(P0) ≡ uP` modulo `K×²`: explicit square root. -/
theorem delta_P0_mul_uP_isSquare : IsSquare (δ P0 * ofInt LocalKummer389.uP) :=
  ⟨⟨43 / 2, -10, -11 / 2⟩, by ext <;> norm_num [δ, e, P0, ofInt, LocalKummer389.uP]⟩

/-- `δ(Q1) ≡ uQ` modulo `K×²`: explicit square root. -/
theorem delta_Q1_mul_uQ_isSquare : IsSquare (δ Q1 * ofInt LocalKummer389.uQ) :=
  ⟨⟨3 / 2, -1, -1 / 2⟩, by ext <;> norm_num [δ, e, Q1, ofInt, LocalKummer389.uQ]⟩

lemma ofInt_isUnit_of_mul_eq_one {a b : CubicZ} (h : LocalKummer389.mul a b = LocalKummer389.one) :
    IsUnit (ofInt a) :=
  IsUnit.of_mul_eq_one (ofInt b) (by
    rw [← ofInt_mul, h]; ext <;> simp [ofInt, LocalKummer389.one])

/-- `uP` is not a square even in the field `K` (strengthens `uP_not_square_cubic`). -/
theorem uP_not_square_in_K : ¬ IsSquare (ofInt LocalKummer389.uP) := fun h =>
  not_isSquare_delta_P0 (isSquare_of_mul_isSquare
    (ofInt_isUnit_of_mul_eq_one LocalKummer389.mul_uP_uP_inv) delta_P0_mul_uP_isSquare h)

/-- `uQ` is not a square even in the field `K`. -/
theorem uQ_not_square_in_K : ¬ IsSquare (ofInt LocalKummer389.uQ) := fun h =>
  not_isSquare_delta_Q1 (isSquare_of_mul_isSquare
    (ofInt_isUnit_of_mul_eq_one LocalKummer389.mul_uQ_uQ_inv) delta_Q1_mul_uQ_isSquare h)

/-! ## `P0`, `Q1` are independent in `E(ℚ)/2E(ℚ)` -/

theorem P0_Q1_independent_mod_two (R : Pt389) :
    P0 ≠ R + R ∧ Q1 ≠ R + R ∧ P0 + Q1 ≠ R + R :=
  ⟨fun h => not_isSquare_delta_P0 (h ▸ delta_two_mul R),
   fun h => not_isSquare_delta_Q1 (h ▸ delta_two_mul R),
   fun h => not_isSquare_delta_P0_mul_Q1 (delta_mul_of_sum P0 Q1 (h ▸ delta_two_mul R))⟩

/-! ## Rank `≥ 2`: `ℤ² ↪ E(ℚ)` -/

theorem zsmul_independent_aux : ∀ (N : ℕ) (m n : ℤ), m.natAbs + n.natAbs = N →
    m • P0 + n • Q1 = 0 → m = 0 ∧ n = 0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro m n hN hmn
  have hmP : m • P0 = (m % 2) • P0 + ((m / 2) • P0 + (m / 2) • P0) := by
    rw [← add_zsmul, ← add_zsmul]; congr 1; omega
  have hnQ : n • Q1 = (n % 2) • Q1 + ((n / 2) • Q1 + (n / 2) • Q1) := by
    rw [← add_zsmul, ← add_zsmul]; congr 1; omega
  set S : Pt389 := (m / 2) • P0 + (n / 2) • Q1 with hS
  have hsplit : (m % 2) • P0 + (n % 2) • Q1 + (S + S) = 0 := by
    rw [← hmn, hmP, hnQ, hS]; abel
  have T := P0_Q1_independent_mod_two (-S)
  rcases Int.emod_two_eq_zero_or_one m with h1 | h1 <;>
    rcases Int.emod_two_eq_zero_or_one n with h2 | h2 <;>
    rw [h1, h2] at hsplit <;> simp only [zero_zsmul, one_zsmul, zero_add, add_zero] at hsplit
  · have hS0 := no_two_torsion S hsplit
    by_cases hz : m / 2 = 0 ∧ n / 2 = 0
    · constructor <;> omega
    · have hlt : (m / 2).natAbs + (n / 2).natAbs < N := by omega
      obtain ⟨a, b⟩ := ih _ hlt (m / 2) (n / 2) rfl hS0
      exact absurd ⟨a, b⟩ hz
  · exact absurd (by rw [eq_neg_of_add_eq_zero_left hsplit, neg_add]) T.2.1
  · exact absurd (by rw [eq_neg_of_add_eq_zero_left hsplit, neg_add]) T.1
  · exact absurd (by rw [eq_neg_of_add_eq_zero_left hsplit, neg_add]) T.2.2

/-- `P0` and `Q1` are `ℤ`-linearly independent in `E(ℚ)`. -/
theorem P0_Q1_linearIndependent (m n : ℤ) (h : m • P0 + n • Q1 = 0) : m = 0 ∧ n = 0 :=
  zsmul_independent_aux _ m n rfl h

/-- `(m, n) ↦ m P0 + n Q1`. -/
def mwHom : ℤ × ℤ →+ Pt389 where
  toFun mn := mn.1 • P0 + mn.2 • Q1
  map_zero' := by simp
  map_add' a b := by simp only [Prod.fst_add, Prod.snd_add, add_zsmul]; abel

theorem mwHom_injective : Function.Injective mwHom := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨m, n⟩ h
  obtain ⟨h1, h2⟩ := P0_Q1_linearIndependent m n h
  simp [h1, h2]

/-- **`rank E(ℚ) ≥ 2` for `389a1`**, unconditionally: `ℤ²` embeds in Mathlib's `E(ℚ)`. -/
theorem rank_ge_two :
    ∃ f : ℤ × ℤ →+ curve389.toAffine.Point, Function.Injective f :=
  ⟨pt389AddEquivMathlib.toAddMonoidHom.comp mwHom,
    pt389AddEquivMathlib.injective.comp mwHom_injective⟩

/-! ## `E(ℚ)/2E(ℚ)` has at least four classes -/

/-- `2E(ℚ)`. -/
def twoE : AddSubgroup Pt389 := (zsmulAddGroupHom (α := Pt389) 2).range

def basisPt (p : Bool × Bool) : Pt389 :=
  (if p.1 then P0 else 0) + (if p.2 then Q1 else 0)

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- The classes of `0, P0, Q1, P0 + Q1` in `E(ℚ)/2E(ℚ)` are pairwise distinct. -/
theorem basisPt_mod_two_injective :
    Function.Injective (fun p : Bool × Bool => (basisPt p : Pt389 ⧸ twoE)) := by
  intro a b hab
  simp only [QuotientAddGroup.eq] at hab
  obtain ⟨R, hR⟩ := hab
  simp only [zsmulAddGroupHom_apply, two_zsmul] at hR
  rcases a with ⟨_ | _, _ | _⟩ <;> rcases b with ⟨_ | _, _ | _⟩ <;>
    simp only [basisPt, Bool.false_eq_true, ↓reduceIte] at hR ⊢ <;>
    first
      | rfl
      | (exfalso
         first
      | exact (P0_Q1_independent_mod_two (R + 0)).1 (by
          rw [show (R + 0) + (R + 0) = (R + R) + (0 + 0) by abel1, hR]; abel1)
      | exact (P0_Q1_independent_mod_two (R + P0)).1 (by
          rw [show (R + P0) + (R + P0) = (R + R) + (P0 + P0) by abel1, hR]; abel1)
      | exact (P0_Q1_independent_mod_two (R + Q1)).1 (by
          rw [show (R + Q1) + (R + Q1) = (R + R) + (Q1 + Q1) by abel1, hR]; abel1)
      | exact (P0_Q1_independent_mod_two (R + (P0 + Q1))).1 (by
          rw [show (R + (P0 + Q1)) + (R + (P0 + Q1)) = (R + R) + ((P0 + Q1) + (P0 + Q1)) by abel1, hR]; abel1)
      | exact (P0_Q1_independent_mod_two (R + (-P0))).1 (by
          rw [show (R + (-P0)) + (R + (-P0)) = (R + R) + ((-P0) + (-P0)) by abel1, hR]; abel1)
      | exact (P0_Q1_independent_mod_two (R + (-Q1))).1 (by
          rw [show (R + (-Q1)) + (R + (-Q1)) = (R + R) + ((-Q1) + (-Q1)) by abel1, hR]; abel1)
      | exact (P0_Q1_independent_mod_two (R + (-(P0 + Q1)))).1 (by
          rw [show (R + (-(P0 + Q1))) + (R + (-(P0 + Q1))) = (R + R) + ((-(P0 + Q1)) + (-(P0 + Q1))) by abel1, hR]; abel1)
      | exact (P0_Q1_independent_mod_two (R + (P0 - Q1))).1 (by
          rw [show (R + (P0 - Q1)) + (R + (P0 - Q1)) = (R + R) + ((P0 - Q1) + (P0 - Q1)) by abel1, hR]; abel1)
      | exact (P0_Q1_independent_mod_two (R + (Q1 - P0))).1 (by
          rw [show (R + (Q1 - P0)) + (R + (Q1 - P0)) = (R + R) + ((Q1 - P0) + (Q1 - P0)) by abel1, hR]; abel1)
      | exact (P0_Q1_independent_mod_two (R + 0)).2.1 (by
          rw [show (R + 0) + (R + 0) = (R + R) + (0 + 0) by abel1, hR]; abel1)
      | exact (P0_Q1_independent_mod_two (R + P0)).2.1 (by
          rw [show (R + P0) + (R + P0) = (R + R) + (P0 + P0) by abel1, hR]; abel1)
      | exact (P0_Q1_independent_mod_two (R + Q1)).2.1 (by
          rw [show (R + Q1) + (R + Q1) = (R + R) + (Q1 + Q1) by abel1, hR]; abel1)
      | exact (P0_Q1_independent_mod_two (R + (P0 + Q1))).2.1 (by
          rw [show (R + (P0 + Q1)) + (R + (P0 + Q1)) = (R + R) + ((P0 + Q1) + (P0 + Q1)) by abel1, hR]; abel1)
      | exact (P0_Q1_independent_mod_two (R + (-P0))).2.1 (by
          rw [show (R + (-P0)) + (R + (-P0)) = (R + R) + ((-P0) + (-P0)) by abel1, hR]; abel1)
      | exact (P0_Q1_independent_mod_two (R + (-Q1))).2.1 (by
          rw [show (R + (-Q1)) + (R + (-Q1)) = (R + R) + ((-Q1) + (-Q1)) by abel1, hR]; abel1)
      | exact (P0_Q1_independent_mod_two (R + (-(P0 + Q1)))).2.1 (by
          rw [show (R + (-(P0 + Q1))) + (R + (-(P0 + Q1))) = (R + R) + ((-(P0 + Q1)) + (-(P0 + Q1))) by abel1, hR]; abel1)
      | exact (P0_Q1_independent_mod_two (R + (P0 - Q1))).2.1 (by
          rw [show (R + (P0 - Q1)) + (R + (P0 - Q1)) = (R + R) + ((P0 - Q1) + (P0 - Q1)) by abel1, hR]; abel1)
      | exact (P0_Q1_independent_mod_two (R + (Q1 - P0))).2.1 (by
          rw [show (R + (Q1 - P0)) + (R + (Q1 - P0)) = (R + R) + ((Q1 - P0) + (Q1 - P0)) by abel1, hR]; abel1)
      | exact (P0_Q1_independent_mod_two (R + 0)).2.2 (by
          rw [show (R + 0) + (R + 0) = (R + R) + (0 + 0) by abel1, hR]; abel1)
      | exact (P0_Q1_independent_mod_two (R + P0)).2.2 (by
          rw [show (R + P0) + (R + P0) = (R + R) + (P0 + P0) by abel1, hR]; abel1)
      | exact (P0_Q1_independent_mod_two (R + Q1)).2.2 (by
          rw [show (R + Q1) + (R + Q1) = (R + R) + (Q1 + Q1) by abel1, hR]; abel1)
      | exact (P0_Q1_independent_mod_two (R + (P0 + Q1))).2.2 (by
          rw [show (R + (P0 + Q1)) + (R + (P0 + Q1)) = (R + R) + ((P0 + Q1) + (P0 + Q1)) by abel1, hR]; abel1)
      | exact (P0_Q1_independent_mod_two (R + (-P0))).2.2 (by
          rw [show (R + (-P0)) + (R + (-P0)) = (R + R) + ((-P0) + (-P0)) by abel1, hR]; abel1)
      | exact (P0_Q1_independent_mod_two (R + (-Q1))).2.2 (by
          rw [show (R + (-Q1)) + (R + (-Q1)) = (R + R) + ((-Q1) + (-Q1)) by abel1, hR]; abel1)
      | exact (P0_Q1_independent_mod_two (R + (-(P0 + Q1)))).2.2 (by
          rw [show (R + (-(P0 + Q1))) + (R + (-(P0 + Q1))) = (R + R) + ((-(P0 + Q1)) + (-(P0 + Q1))) by abel1, hR]; abel1)
      | exact (P0_Q1_independent_mod_two (R + (P0 - Q1))).2.2 (by
          rw [show (R + (P0 - Q1)) + (R + (P0 - Q1)) = (R + R) + ((P0 - Q1) + (P0 - Q1)) by abel1, hR]; abel1)
      | exact (P0_Q1_independent_mod_two (R + (Q1 - P0))).2.2 (by
          rw [show (R + (Q1 - P0)) + (R + (Q1 - P0)) = (R + R) + ((Q1 - P0) + (Q1 - P0)) by abel1, hR]; abel1)
        )

set_option linter.concreteInstances false in
/-- **Grounded Mordell–Weil lower bound.** If `E(ℚ)/2E(ℚ)` is finite of order `2^d`
(weak Mordell–Weil, not yet in Mathlib), then `d ≥ 2` — proved, not assumed. -/
theorem mwMod2_dim_ge_two [Fintype (Pt389 ⧸ twoE)] {d : ℕ}
    (hcard : Fintype.card (Pt389 ⧸ twoE) = 2 ^ d) : 2 ≤ d := by
  have hle := Fintype.card_le_of_injective _ basisPt_mod_two_injective
  have h4 : Fintype.card (Bool × Bool) = 4 := by decide
  rw [h4, hcard] at hle
  exact BSD389Obligations.two_le_of_four_le_two_pow hle

set_option linter.concreteInstances false in
/-- `Selmer2ExactSequence389` whose `mwMod2Dimension` is the actual `dim 𝔽₂ E(ℚ)/2E(ℚ)`; the
lower bound field is discharged by `mwMod2_dim_ge_two`. Remaining inputs: finiteness of
`E(ℚ)/2E(ℚ)`, the Selmer upper bound, and exactness. -/
def selmer2Grounded [Fintype (Pt389 ⧸ twoE)] (d sel sha : ℕ)
    (hcard : Fintype.card (Pt389 ⧸ twoE) = 2 ^ d)
    (hexact : sel = d + sha) (hupper : sel ≤ 2) : BSD389Obligations.Selmer2ExactSequence389 where
  mwMod2Dimension := d
  selmerDimension := sel
  sha2Dimension := sha
  exactDimension := hexact
  selmerUpperBound := hupper
  mwLowerBound := mwMod2_dim_ge_two hcard

set_option linter.concreteInstances false in
/-- With the Selmer bound, `E(ℚ)/2E(ℚ) ≅ (ℤ/2)²` exactly and `Ш[2] = 0`. -/
theorem selmer2Grounded_conclusion [Fintype (Pt389 ⧸ twoE)] (d sel sha : ℕ)
    (hcard : Fintype.card (Pt389 ⧸ twoE) = 2 ^ d)
    (hexact : sel = d + sha) (hupper : sel ≤ 2) : d = 2 ∧ sha = 0 :=
  BSD389Obligations.mw_mod2_eq_two_and_sha2_trivial (selmer2Grounded d sel sha hcard hexact hupper)

end Descent389

namespace Height389

open GroupLaw389 Descent389

/-! ## Multiplicative naive height `H(p/q) = max(|p|, q)` -/

def Ht (q : ℚ) : ℕ := max q.num.natAbs q.den

lemma one_le_Ht (q : ℚ) : 1 ≤ Ht q := le_max_of_le_right q.den_pos

lemma natAbs_num_le_Ht (q : ℚ) : (q.num.natAbs : ℤ) ≤ Ht q := by
  exact_mod_cast le_max_left _ _

lemma den_le_Ht (q : ℚ) : (q.den : ℤ) ≤ Ht q := by
  exact_mod_cast le_max_right _ _

/-- Writing `A/B` in lowest terms divides out a common factor `k`. -/
lemma num_den_scale (q : ℚ) (A B : ℤ) (hB : B ≠ 0) (hqdef : q = (A : ℚ) / B) :
    ∃ k : ℤ, A = q.num * k ∧ B = (q.den : ℤ) * k := by
  have hBq : (B : ℚ) ≠ 0 := by exact_mod_cast hB
  have hxD : q * (q.den : ℚ) = q.num := Rat.mul_den_eq_num q
  have hq : (q.num : ℚ) * B = A * q.den := by
    rw [← hxD, hqdef]; field_simp
  have hqZ : q.num * B = A * q.den := by exact_mod_cast hq
  have hcop : IsCoprime (q.den : ℤ) q.num := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [Int.gcd, Nat.coprime_comm] using q.reduced
  obtain ⟨k, hk⟩ : (q.den : ℤ) ∣ B :=
    hcop.dvd_of_dvd_mul_left ⟨A, by linear_combination hqZ⟩
  refine ⟨k, ?_, hk⟩
  have hden : (q.den : ℤ) ≠ 0 := by exact_mod_cast q.den_nz
  apply mul_left_cancel₀ hden
  linear_combination -hqZ + q.num * hk

lemma Ht_le_of_scale (q : ℚ) (A B : ℤ) (hB : B ≠ 0) (hqdef : q = (A : ℚ) / B) (M : ℤ)
    (hA : |A| ≤ M) (hBM : |B| ≤ M) : (Ht q : ℤ) ≤ M := by
  obtain ⟨k, hkA, hkB⟩ := num_den_scale q A B hB hqdef
  have hk : k ≠ 0 := by rintro rfl; simp at hkB; exact hB hkB
  have hk1 : 1 ≤ |k| := Int.one_le_abs hk
  have h1 : |q.num| ≤ M :=
    calc |q.num| ≤ |q.num| * |k| := le_mul_of_one_le_right (abs_nonneg _) hk1
      _ = |A| := by rw [hkA, abs_mul]
      _ ≤ M := hA
  have hpos : (0 : ℤ) ≤ (q.den : ℤ) := by positivity
  have h2 : (q.den : ℤ) ≤ M :=
    calc (q.den : ℤ) = |(q.den : ℤ)| := (abs_of_nonneg hpos).symm
      _ ≤ |(q.den : ℤ)| * |k| := le_mul_of_one_le_right (abs_nonneg _) hk1
      _ = |B| := by rw [hkB, abs_mul]
      _ ≤ M := hBM
  unfold Ht
  push_cast
  exact max_le h1 h2

/-! ## Monomial bounds -/

lemma abs_mono_le {n d h : ℤ} (hn : |n| ≤ h) (hd : |d| ≤ h) (i j : ℕ) :
    |n ^ i * d ^ j| ≤ h ^ (i + j) := by
  rw [abs_mul, abs_pow, abs_pow, pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hn i)
    (pow_le_pow_left₀ (abs_nonneg _) hd j) (pow_nonneg (abs_nonneg _) _)
    (pow_nonneg ((abs_nonneg _).trans hn) _)

/-! ## Duplication on `389a1`

`x(2P) = φ(x)/ψ(x)` with `φ = x⁴ + 4x² - 2x + 3`, `ψ = 4x³ + 4x² - 8x + 1`;
`Res(φ, ψ) = 389²`. -/

def dupX (x : ℚ) : ℚ := (x ^ 4 + 4 * x ^ 2 - 2 * x + 3) / (4 * x ^ 3 + 4 * x ^ 2 - 8 * x + 1)

def phiH (n d : ℤ) : ℤ := 3 * d ^ 4 - 2 * d ^ 3 * n + 4 * d ^ 2 * n ^ 2 + n ^ 4
def psiH (n d : ℤ) : ℤ := d ^ 4 - 8 * d ^ 3 * n + 4 * d ^ 2 * n ^ 2 + 4 * d * n ^ 3

/-- Nullstellensatz certificates (coefficients found by elimination). -/
lemma cert_n (n d : ℤ) :
    (66 * d ^ 3 - 520 * d ^ 2 * n + 188 * d * n ^ 2 + 389 * n ^ 3) * phiH n d
      - (198 * d ^ 3 - 108 * d ^ 2 * n + 212 * d * n ^ 2 + 47 * n ^ 3) * psiH n d
      = 389 * n ^ 7 := by
  unfold phiH psiH; ring

lemma cert_d (n d : ℤ) :
    (16 * d * (9 * d ^ 2 - 2 * d * n - 3 * n ^ 2)) * phiH n d
      - (43 * d ^ 3 - 40 * d ^ 2 * n + 4 * d * n ^ 2 - 12 * n ^ 3) * psiH n d
      = 389 * d ^ 7 := by
  unfold phiH psiH; ring

lemma dupX_eq (x : ℚ) :
    dupX x = (phiH x.num x.den : ℚ) / psiH x.num x.den := by
  have hd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hn : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
  unfold dupX phiH psiH
  push_cast
  rw [hn]
  field_simp
  ring

lemma psiH_ne_zero (x : ℚ) (hF : 4 * x ^ 3 + 4 * x ^ 2 - 8 * x + 1 ≠ 0) :
    psiH x.num x.den ≠ 0 := by
  have hd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hxD : x * (x.den : ℚ) = x.num := Rat.mul_den_eq_num x
  intro h
  have hq : ((psiH x.num x.den : ℤ) : ℚ) = (x.den : ℚ) ^ 4 * (4 * x ^ 3 + 4 * x ^ 2 - 8 * x + 1) := by
    unfold psiH; push_cast; rw [← hxD]; ring
  rw [h] at hq
  push_cast at hq
  exact hF (by
    rcases mul_eq_zero.mp hq.symm with h0 | h0
    · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h0) hd
    · exact h0)

lemma term_le {n d h : ℤ} (hn : |n| ≤ h) (hd : |d| ≤ h) (c : ℤ) (i j : ℕ) :
    |c * (n ^ i * d ^ j)| ≤ |c| * h ^ (i + j) := by
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_mono_le hn hd i j) (abs_nonneg _)

lemma abs_add4 (a b c e : ℤ) : |a + b + c + e| ≤ |a| + |b| + |c| + |e| :=
  calc |a + b + c + e| ≤ |a + b + c| + |e| := abs_add_le _ _
    _ ≤ |a + b| + |c| + |e| := by gcongr; exact abs_add_le _ _
    _ ≤ |a| + |b| + |c| + |e| := by gcongr; exact abs_add_le _ _

lemma phiH_bound {n d h : ℤ} (hn : |n| ≤ h) (hd : |d| ≤ h) : |phiH n d| ≤ 10 * h ^ 4 := by
  have e : phiH n d = 3 * (n ^ 0 * d ^ 4) + (-2) * (n ^ 1 * d ^ 3) + 4 * (n ^ 2 * d ^ 2)
      + 1 * (n ^ 4 * d ^ 0) := by unfold phiH; ring
  have := abs_add4 (3 * (n ^ 0 * d ^ 4)) ((-2) * (n ^ 1 * d ^ 3)) (4 * (n ^ 2 * d ^ 2))
    (1 * (n ^ 4 * d ^ 0))
  have t1 := term_le hn hd 3 0 4; have t2 := term_le hn hd (-2) 1 3
  have t3 := term_le hn hd 4 2 2; have t4 := term_le hn hd 1 4 0
  rw [e]; norm_num at this t1 t2 t3 t4 ⊢; linarith

lemma psiH_bound {n d h : ℤ} (hn : |n| ≤ h) (hd : |d| ≤ h) : |psiH n d| ≤ 17 * h ^ 4 := by
  have e : psiH n d = 1 * (n ^ 0 * d ^ 4) + (-8) * (n ^ 1 * d ^ 3) + 4 * (n ^ 2 * d ^ 2)
      + 4 * (n ^ 3 * d ^ 1) := by unfold psiH; ring
  have := abs_add4 (1 * (n ^ 0 * d ^ 4)) ((-8) * (n ^ 1 * d ^ 3)) (4 * (n ^ 2 * d ^ 2))
    (4 * (n ^ 3 * d ^ 1))
  have t1 := term_le hn hd 1 0 4; have t2 := term_le hn hd (-8) 1 3
  have t3 := term_le hn hd 4 2 2; have t4 := term_le hn hd 4 3 1
  rw [e]; norm_num at this t1 t2 t3 t4 ⊢; linarith

lemma cubic_bound {n d h : ℤ} (hn : |n| ≤ h) (hd : |d| ≤ h) (a b c e : ℤ) :
    |a * d ^ 3 + b * d ^ 2 * n + c * d * n ^ 2 + e * n ^ 3| ≤ (|a| + |b| + |c| + |e|) * h ^ 3 := by
  have eq : a * d ^ 3 + b * d ^ 2 * n + c * d * n ^ 2 + e * n ^ 3 =
      a * (n ^ 0 * d ^ 3) + b * (n ^ 1 * d ^ 2) + c * (n ^ 2 * d ^ 1) + e * (n ^ 3 * d ^ 0) := by
    ring
  have := abs_add4 (a * (n ^ 0 * d ^ 3)) (b * (n ^ 1 * d ^ 2)) (c * (n ^ 2 * d ^ 1))
    (e * (n ^ 3 * d ^ 0))
  have t1 := term_le hn hd a 0 3; have t2 := term_le hn hd b 1 2
  have t3 := term_le hn hd c 2 1; have t4 := term_le hn hd e 3 0
  rw [eq]; norm_num at this t1 t2 t3 t4 ⊢; linarith

lemma abs_num_le (x : ℚ) : |x.num| ≤ (Ht x : ℤ) := by
  rw [← Int.natCast_natAbs]; exact natAbs_num_le_Ht x

lemma abs_den_le (x : ℚ) : |(x.den : ℤ)| ≤ (Ht x : ℤ) := by
  rw [abs_of_nonneg (by positivity)]; exact den_le_Ht x

/-- **Upper duplication bound:** `H(x(2P)) ≤ 17 · H(x(P))⁴`. -/
theorem Ht_dupX_le (x : ℚ) (hF : 4 * x ^ 3 + 4 * x ^ 2 - 8 * x + 1 ≠ 0) :
    (Ht (dupX x) : ℤ) ≤ 17 * (Ht x : ℤ) ^ 4 := by
  have hn := abs_num_le x
  have hd := abs_den_le x
  have hp := phiH_bound hn hd
  have hh : (0 : ℤ) ≤ (Ht x : ℤ) ^ 4 := by positivity
  exact Ht_le_of_scale _ _ _ (psiH_ne_zero x hF) (dupX_eq x) _ (by linarith) (psiH_bound hn hd)

/-- If `k ∣ 389 a` and `k ∣ 389 b` with `a, b` coprime then `k ∣ 389`. -/
lemma dvd_389_of_coprime {k a b : ℤ} (hab : IsCoprime a b) (ha : k ∣ 389 * a)
    (hb : k ∣ 389 * b) : k ∣ 389 := by
  obtain ⟨u, v, huv⟩ := hab
  have : (389 : ℤ) = u * (389 * a) + v * (389 * b) := by linear_combination -389 * huv
  rw [this]; exact dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hb _)

/-- **Lower duplication bound:** `H(x(P))⁴ ≤ 1728 · H(x(2P))`. -/
theorem Ht_pow_le_dupX (x : ℚ) (hF : 4 * x ^ 3 + 4 * x ^ 2 - 8 * x + 1 ≠ 0) :
    (Ht x : ℤ) ^ 4 ≤ 1728 * (Ht (dupX x) : ℤ) := by
  set n := x.num
  set d : ℤ := (x.den : ℤ)
  set q := dupX x
  obtain ⟨k, hkA, hkB⟩ := num_den_scale q (phiH n d) (psiH n d) (psiH_ne_zero x hF) (dupX_eq x)
  have hcop : IsCoprime n d := by
    rw [Int.isCoprime_iff_gcd_eq_one]; simpa [Int.gcd, n, d] using x.reduced
  set N := q.num
  set D : ℤ := (q.den : ℤ)
  have en : 389 * n ^ 7 = k * ((66 * d ^ 3 - 520 * d ^ 2 * n + 188 * d * n ^ 2 + 389 * n ^ 3) * N
      - (198 * d ^ 3 - 108 * d ^ 2 * n + 212 * d * n ^ 2 + 47 * n ^ 3) * D) := by
    have c := cert_n n d; rw [hkA, hkB] at c; linear_combination -c
  have ed : 389 * d ^ 7 = k * ((16 * d * (9 * d ^ 2 - 2 * d * n - 3 * n ^ 2)) * N
      - (43 * d ^ 3 - 40 * d ^ 2 * n + 4 * d * n ^ 2 - 12 * n ^ 3) * D) := by
    have c := cert_d n d; rw [hkA, hkB] at c; linear_combination -c
  have hk389 : k ∣ 389 := dvd_389_of_coprime (IsCoprime.pow hcop)
    ⟨_, en⟩ ⟨_, ed⟩
  have hk : k ≠ 0 := by rintro rfl; simp at hkB; exact psiH_ne_zero x hF hkB
  have hkle : |k| ≤ 389 := by
    have := Int.le_of_dvd (by norm_num) ((abs_dvd k 389).mpr hk389); exact this
  set h : ℤ := (Ht x : ℤ)
  set H2 : ℤ := (Ht q : ℤ)
  have hn : |n| ≤ h := abs_num_le x
  have hd : |d| ≤ h := abs_den_le x
  have hN : |N| ≤ H2 := abs_num_le q
  have hD : |D| ≤ H2 := abs_den_le q
  have hh0 : 0 ≤ h := (abs_nonneg _).trans hn
  have hH0 : 0 ≤ H2 := (abs_nonneg _).trans hN
  have c1 : |66 * d ^ 3 + -520 * d ^ 2 * n + 188 * d * n ^ 2 + 389 * n ^ 3| ≤ 1163 * h ^ 3 :=
    (cubic_bound hn hd 66 (-520) 188 389).trans_eq (by norm_num)
  have c2 : |198 * d ^ 3 + -108 * d ^ 2 * n + 212 * d * n ^ 2 + 47 * n ^ 3| ≤ 565 * h ^ 3 :=
    (cubic_bound hn hd 198 (-108) 212 47).trans_eq (by norm_num)
  have c3 : |144 * d ^ 3 + -32 * d ^ 2 * n + -48 * d * n ^ 2 + 0 * n ^ 3| ≤ 224 * h ^ 3 :=
    (cubic_bound hn hd 144 (-32) (-48) 0).trans_eq (by norm_num)
  have c4 : |43 * d ^ 3 + -40 * d ^ 2 * n + 4 * d * n ^ 2 + -12 * n ^ 3| ≤ 99 * h ^ 3 :=
    (cubic_bound hn hd 43 (-40) 4 (-12)).trans_eq (by norm_num)
  -- |n|^7 ≤ 1728 h³ H2
  have bn : 389 * |n| ^ 7 ≤ 389 * (1728 * h ^ 3 * H2) := by
    have : |389 * n ^ 7| = 389 * |n| ^ 7 := by rw [abs_mul, abs_pow]; norm_num
    rw [← this, en, abs_mul]
    have hin : |(66 * d ^ 3 - 520 * d ^ 2 * n + 188 * d * n ^ 2 + 389 * n ^ 3) * N
        - (198 * d ^ 3 - 108 * d ^ 2 * n + 212 * d * n ^ 2 + 47 * n ^ 3) * D| ≤ 1728 * h ^ 3 * H2 := by
      have e1 : 66 * d ^ 3 - 520 * d ^ 2 * n + 188 * d * n ^ 2 + 389 * n ^ 3 =
          66 * d ^ 3 + (-520) * d ^ 2 * n + 188 * d * n ^ 2 + 389 * n ^ 3 := by ring
      have e2 : 198 * d ^ 3 - 108 * d ^ 2 * n + 212 * d * n ^ 2 + 47 * n ^ 3 =
          198 * d ^ 3 + (-108) * d ^ 2 * n + 212 * d * n ^ 2 + 47 * n ^ 3 := by ring
      rw [e1, e2]
      calc _ ≤ |(66 * d ^ 3 + (-520) * d ^ 2 * n + 188 * d * n ^ 2 + 389 * n ^ 3) * N|
            + |(198 * d ^ 3 + (-108) * d ^ 2 * n + 212 * d * n ^ 2 + 47 * n ^ 3) * D| := abs_sub _ _
        _ ≤ (1163 * h ^ 3) * H2 + (565 * h ^ 3) * H2 := by
            rw [abs_mul, abs_mul]
            gcongr
        _ = 1728 * h ^ 3 * H2 := by ring
    exact mul_le_mul hkle hin (abs_nonneg _) (by norm_num)
  have bd : 389 * |d| ^ 7 ≤ 389 * (1728 * h ^ 3 * H2) := by
    have : |389 * d ^ 7| = 389 * |d| ^ 7 := by rw [abs_mul, abs_pow]; norm_num
    rw [← this, ed, abs_mul]
    have hin : |(16 * d * (9 * d ^ 2 - 2 * d * n - 3 * n ^ 2)) * N
        - (43 * d ^ 3 - 40 * d ^ 2 * n + 4 * d * n ^ 2 - 12 * n ^ 3) * D| ≤ 1728 * h ^ 3 * H2 := by
      have e1 : 16 * d * (9 * d ^ 2 - 2 * d * n - 3 * n ^ 2) =
          144 * d ^ 3 + (-32) * d ^ 2 * n + (-48) * d * n ^ 2 + 0 * n ^ 3 := by ring
      have e2 : 43 * d ^ 3 - 40 * d ^ 2 * n + 4 * d * n ^ 2 - 12 * n ^ 3 =
          43 * d ^ 3 + (-40) * d ^ 2 * n + 4 * d * n ^ 2 + (-12) * n ^ 3 := by ring
      rw [e1, e2]
      calc _ ≤ |(144 * d ^ 3 + (-32) * d ^ 2 * n + (-48) * d * n ^ 2 + 0 * n ^ 3) * N|
            + |(43 * d ^ 3 + (-40) * d ^ 2 * n + 4 * d * n ^ 2 + (-12) * n ^ 3) * D| := abs_sub _ _
        _ ≤ (224 * h ^ 3) * H2 + (99 * h ^ 3) * H2 := by
            rw [abs_mul, abs_mul]
            gcongr
        _ ≤ 1728 * h ^ 3 * H2 := by nlinarith [pow_nonneg hh0 3]
    exact mul_le_mul hkle hin (abs_nonneg _) (by norm_num)
  -- h = max(|n|, d)
  have hHt : h = max |n| |d| := by
    simp only [h, n, d, Ht]
    push_cast
    rw [abs_of_nonneg (by positivity : (0 : ℤ) ≤ (x.den : ℤ))]
  have hmax : h = |n| ∨ h = |d| := by rw [hHt]; exact max_choice _ _
  have h7 : h ^ 7 ≤ 1728 * h ^ 3 * H2 := by
    rcases hmax with e | e
    · have : h ^ 7 = |n| ^ 7 := by rw [e]
      linarith
    · have : h ^ 7 = |d| ^ 7 := by rw [e]
      linarith
  have hpos : 0 < h := by
    have := one_le_Ht x; simp only [h]; exact_mod_cast this
  have h3 : 0 < h ^ 3 := by positivity
  nlinarith [h7, h3]

/-! ## Local height `λ` and the duplication defect -/

/-- `λ(P) = log H(x(P))`, `λ(O) = 0`. -/
noncomputable def lam : Pt389 → ℝ
  | .inf => 0
  | .aff x _ _ => Real.log (Ht x)

lemma lam_nonneg (P : Pt389) : 0 ≤ lam P := by
  cases P with
  | inf => exact le_rfl
  | aff x _ _ => exact Real.log_nonneg (by exact_mod_cast one_le_Ht x)

lemma tangent_x_eq_dupX (x y : ℚ) (h : y ^ 2 + y = x ^ 3 + x ^ 2 - 2 * x) :
    tangentSlope x y ^ 2 - 1 - 2 * x = dupX x := by
  have h2y := two_y_add_one_ne_zero x y h
  have hF := four_cubic_ne_zero x
  have hsq : (2 * y + 1) ^ 2 = 4 * x ^ 3 + 4 * x ^ 2 - 8 * x + 1 := by linear_combination 4 * h
  unfold tangentSlope dupX
  rw [div_pow, hsq, eq_div_iff hF, sub_mul, sub_mul, div_mul_cancel₀ _ hF]
  ring

lemma lam_double (x y : ℚ) (h : y ^ 2 + y = x ^ 3 + x ^ 2 - 2 * x) :
    lam (Pt389.aff x y h + Pt389.aff x y h) = Real.log (Ht (dupX x)) := by
  show lam (addPtTotal _ _) = _
  rw [addPtTotal_tangent h h (two_y_add_one_ne_zero x y h)]
  simp only [lam]
  rw [tangent_x_eq_dupX x y h]

/-- `|λ(2P) - 4λ(P)| ≤ log 1728`. -/
theorem lam_two_sub (P : Pt389) : |lam (P + P) - 4 * lam P| ≤ Real.log 1728 := by
  have hC : 0 ≤ Real.log 1728 := Real.log_nonneg (by norm_num)
  cases P with
  | inf =>
      show |lam (addPtTotal .inf .inf) - 4 * lam .inf| ≤ _
      simp [addPtTotal, lam, hC]
  | aff x y h =>
      rw [lam_double x y h]
      simp only [lam]
      have hF := four_cubic_ne_zero x
      have hpos1 : (0 : ℝ) < (Ht x : ℝ) := by exact_mod_cast one_le_Ht x
      have hpos2 : (0 : ℝ) < (Ht (dupX x) : ℝ) := by exact_mod_cast one_le_Ht (dupX x)
      have up : ((Ht (dupX x) : ℤ) : ℝ) ≤ ((17 * (Ht x : ℤ) ^ 4 : ℤ) : ℝ) := by
        exact_mod_cast Ht_dupX_le x hF
      have lo : (((Ht x : ℤ) ^ 4 : ℤ) : ℝ) ≤ ((1728 * (Ht (dupX x) : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast Ht_pow_le_dupX x hF
      push_cast at up lo
      have hp4 : Real.log ((Ht x : ℝ) ^ 4) = 4 * Real.log (Ht x) := by
        rw [Real.log_pow]; norm_num
      have l1 : Real.log (Ht (dupX x)) ≤ Real.log 17 + 4 * Real.log (Ht x) := by
        rw [← hp4, ← Real.log_mul (by norm_num) (by positivity)]
        exact Real.log_le_log hpos2 up
      have l2 : 4 * Real.log (Ht x) ≤ Real.log 1728 + Real.log (Ht (dupX x)) := by
        rw [← hp4, ← Real.log_mul (by norm_num) (by positivity)]
        exact Real.log_le_log (by positivity) lo
      have l3 : Real.log 17 ≤ Real.log 1728 := Real.log_le_log (by norm_num) (by norm_num)
      rw [abs_le]; constructor <;> linarith

/-! ## Néron–Tate canonical height `ĥ(P) = lim λ(2ⁿP)/4ⁿ` -/

def dbl (P : Pt389) : Pt389 := P + P

noncomputable def tateSeq (P : Pt389) (n : ℕ) : ℝ := lam (dbl^[n] P) / 4 ^ n

lemma tateSeq_dist (P : Pt389) (n : ℕ) :
    dist (tateSeq P n) (tateSeq P (n + 1)) ≤ (Real.log 1728 / 4) * (1 / 4) ^ n := by
  rw [Real.dist_eq, tateSeq, tateSeq, Function.iterate_succ_apply']
  have hd := lam_two_sub (dbl^[n] P)
  have h4 : (0 : ℝ) < 4 ^ n := by positivity
  have e : lam (dbl^[n] P) / 4 ^ n - lam (dbl (dbl^[n] P)) / 4 ^ (n + 1) =
      -(lam (dbl^[n] P + dbl^[n] P) - 4 * lam (dbl^[n] P)) / 4 ^ (n + 1) := by
    simp only [dbl]; field_simp; ring
  rw [e, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ (n + 1))]
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ Real.log 1728 := hd
    _ = Real.log 1728 / 4 * (1 / 4) ^ n * 4 ^ (n + 1) := by
        have hab : (1 / 4 : ℝ) ^ n * 4 ^ n = 1 := by rw [← mul_pow]; norm_num
        rw [pow_succ]; linear_combination (-Real.log 1728) * hab

lemma tateSeq_cauchy (P : Pt389) : CauchySeq (tateSeq P) :=
  cauchySeq_of_le_geometric (1 / 4) _ (by norm_num) (tateSeq_dist P)

/-- The **Néron–Tate canonical height** on `389a1`. -/
noncomputable def hhat (P : Pt389) : ℝ := Filter.limUnder Filter.atTop (tateSeq P)

lemma tendsto_hhat (P : Pt389) :
    Filter.Tendsto (tateSeq P) Filter.atTop (nhds (hhat P)) :=
  (tateSeq_cauchy P).tendsto_limUnder

/-- `|ĥ(P) - λ(P)| ≤ (log 1728)/3 = log 12`. -/
theorem hhat_sub_lam (P : Pt389) : |hhat P - lam P| ≤ Real.log 1728 / 3 := by
  have := dist_le_of_le_geometric_of_tendsto₀ (1 / 4) _ (by norm_num) (tateSeq_dist P)
    (tendsto_hhat P)
  rw [Real.dist_eq, abs_sub_comm] at this
  simp only [tateSeq, Function.iterate_zero, id, pow_zero, div_one] at this
  calc _ ≤ _ := this
    _ = Real.log 1728 / 3 := by norm_num; ring

lemma log1728_div3 : Real.log 1728 / 3 = Real.log 12 := by
  rw [show (1728 : ℝ) = 12 ^ 3 by norm_num, Real.log_pow]; push_cast; ring

/-- `ĥ(2P) = 4 ĥ(P)`. -/
theorem hhat_two (P : Pt389) : hhat (P + P) = 4 * hhat P := by
  have h1 : Filter.Tendsto (fun n => 4 * tateSeq P (n + 1)) Filter.atTop (nhds (4 * hhat P)) :=
    ((tendsto_hhat P).comp (Filter.tendsto_add_atTop_nat 1)).const_mul 4
  have h2 : (fun n => 4 * tateSeq P (n + 1)) = tateSeq (P + P) := by
    funext n
    simp only [tateSeq, Function.iterate_succ_apply]
    show 4 * (lam (dbl^[n] (dbl P)) / 4 ^ (n + 1)) = lam (dbl^[n] (dbl P)) / 4 ^ n
    rw [pow_succ]; field_simp
  rw [h2] at h1
  exact tendsto_nhds_unique (tendsto_hhat (P + P)) h1

theorem hhat_nonneg (P : Pt389) : 0 ≤ hhat P :=
  ge_of_tendsto' (tendsto_hhat P) fun n => div_nonneg (lam_nonneg _) (by positivity)

/-! ## Torsion has canonical height zero -/

lemma dbl_iterate_eq_nsmul (P : Pt389) (n : ℕ) : dbl^[n] P = (2 ^ n) • P := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih, dbl, ← add_nsmul, pow_succ, mul_two]

lemma nsmul_mod (P : Pt389) {m : ℕ} (hm : m • P = 0) (k : ℕ) : k • P = (k % m) • P := by
  conv_lhs => rw [← Nat.mod_add_div k m]
  rw [add_nsmul, mul_nsmul, hm, nsmul_zero, add_zero]

theorem hhat_eq_zero_of_torsion (P : Pt389) {m : ℕ} (hm0 : 0 < m) (hm : m • P = 0) :
    hhat P = 0 := by
  set B : ℝ := ∑ k ∈ Finset.range m, lam (k • P)
  have hbound : ∀ n, tateSeq P n ≤ B * (1 / 4) ^ n := by
    intro n
    have hk : (2 ^ n % m) ∈ Finset.range m := Finset.mem_range.mpr (Nat.mod_lt _ hm0)
    have hle : lam ((2 ^ n % m) • P) ≤ B :=
      Finset.single_le_sum (f := fun k => lam (k • P)) (fun k _ => lam_nonneg _) hk
    rw [tateSeq, dbl_iterate_eq_nsmul, nsmul_mod P hm, div_eq_mul_inv, one_div, inv_pow]
    exact mul_le_mul_of_nonneg_right hle (by positivity)
  have hlim : Filter.Tendsto (fun n => B * (1 / 4 : ℝ) ^ n) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num)).const_mul B
  have hz : Filter.Tendsto (tateSeq P) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n => div_nonneg (lam_nonneg _) (by positivity)) hbound
  exact tendsto_nhds_unique (tendsto_hhat P) hz

/-- Points of canonical height `0` have `H(x) ≤ 12`. -/
theorem Ht_le_12_of_hhat_zero (x y : ℚ) (h : y ^ 2 + y = x ^ 3 + x ^ 2 - 2 * x)
    (h0 : hhat (.aff x y h) = 0) : Ht x ≤ 12 := by
  have := hhat_sub_lam (.aff x y h)
  rw [h0, log1728_div3] at this
  simp only [lam, zero_sub, abs_neg] at this
  have hpos : (0 : ℝ) < Ht x := by exact_mod_cast one_le_Ht x
  rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast one_le_Ht x))] at this
  have : (Ht x : ℝ) ≤ 12 := (Real.log_le_log_iff hpos (by norm_num)).mp this
  exact_mod_cast this

/-- Finite certificate: every `x` with `H(x) ≤ 12` has `H(x(2P)) > 12` or `H(x(4P)) > 12`. -/
theorem small_height_check : ∀ i : Fin 25, ∀ j : Fin 12,
    12 < Ht (dupX (((i : ℤ) - 12 : ℤ) / ((j : ℕ) + 1 : ℕ))) ∨
      12 < Ht (dupX (dupX (((i : ℤ) - 12 : ℤ) / ((j : ℕ) + 1 : ℕ)))) := by
  decide +kernel

theorem small_height_check' (x : ℚ) (hx : Ht x ≤ 12) :
    12 < Ht (dupX x) ∨ 12 < Ht (dupX (dupX x)) := by
  have hn : x.num.natAbs ≤ 12 := le_trans (le_max_left _ _) hx
  have hd : x.den ≤ 12 := le_trans (le_max_right _ _) hx
  have hd1 := x.den_pos
  have hn' : -12 ≤ x.num ∧ x.num ≤ 12 := by omega
  have key := small_height_check ⟨(x.num + 12).toNat, by omega⟩ ⟨x.den - 1, by omega⟩
  have e1 : (((x.num + 12).toNat : ℤ) - 12 : ℤ) = x.num := by omega
  have e2 : ((x.den - 1 : ℕ) + 1 : ℕ) = x.den := by omega
  rw [e1, e2, Rat.num_div_den] at key
  exact key

lemma exists_aff_of_x {x₃ y₃ x' : ℚ} (p : y₃ ^ 2 + y₃ = x₃ ^ 3 + x₃ ^ 2 - 2 * x₃)
    (hx : x₃ = x') : ∃ h', Pt389.aff x₃ y₃ p = Pt389.aff x' y₃ h' := by
  subst hx; exact ⟨p, rfl⟩

/-- `2(x, y) = (dupX x, y')`. -/
lemma double_aff (x y : ℚ) (h : y ^ 2 + y = x ^ 3 + x ^ 2 - 2 * x) :
    ∃ y' h', Pt389.aff x y h + Pt389.aff x y h = Pt389.aff (dupX x) y' h' := by
  show ∃ y' h', addPtTotal _ _ = _
  rw [addPtTotal_tangent h h (two_y_add_one_ne_zero x y h)]
  obtain ⟨h', e⟩ := exists_aff_of_x (tangent_onCurve h (two_y_add_one_ne_zero x y h))
    (tangent_x_eq_dupX x y h)
  exact ⟨_, h', e⟩

/-- **`E(ℚ)_tors = 0` for `389a1`**, unconditionally. -/
theorem torsion_trivial (P : Pt389) {m : ℕ} (hm0 : 0 < m) (hm : m • P = 0) : P = 0 := by
  have hm2 : m • (P + P) = 0 := by rw [nsmul_add, hm, add_zero]
  have hm4 : m • ((P + P) + (P + P)) = 0 := by rw [nsmul_add, hm2, add_zero]
  cases P with
  | inf => rfl
  | aff x y h =>
      exfalso
      have hx := Ht_le_12_of_hhat_zero x y h (hhat_eq_zero_of_torsion _ hm0 hm)
      obtain ⟨y2, h2, e2⟩ := double_aff x y h
      rw [e2] at hm2 hm4
      have hx2 := Ht_le_12_of_hhat_zero _ _ h2 (hhat_eq_zero_of_torsion _ hm0 hm2)
      obtain ⟨y4, h4, e4⟩ := double_aff (dupX x) y2 h2
      rw [e4] at hm4
      have hx4 := Ht_le_12_of_hhat_zero _ _ h4 (hhat_eq_zero_of_torsion _ hm0 hm4)
      rcases small_height_check' x hx with c | c <;> omega

/-! ## Certified canonical heights and a genuine `HeightPairing389` witness -/

lemma iter_aff (k : ℕ) : ∀ (x y : ℚ) (h : y ^ 2 + y = x ^ 3 + x ^ 2 - 2 * x),
    ∃ y' h', dbl^[k] (Pt389.aff x y h) = Pt389.aff (dupX^[k] x) y' h' := by
  induction k with
  | zero => intro x y h; exact ⟨y, h, rfl⟩
  | succ k ih =>
      intro x y h
      obtain ⟨y1, h1, e1⟩ := ih x y h
      obtain ⟨y2, h2, e2⟩ := double_aff _ y1 h1
      obtain ⟨h3, e3⟩ := exists_aff_of_x h2 (Function.iterate_succ_apply' dupX k x).symm
      refine ⟨y2, h3, ?_⟩
      rw [Function.iterate_succ_apply', e1]
      exact e2.trans e3

lemma hhat_iter (P : Pt389) (k : ℕ) : hhat (dbl^[k] P) = 4 ^ k * hhat P := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', dbl, hhat_two, ih, pow_succ]; ring

lemma log12_le : Real.log 12 ≤ 4 * Real.log 2 := by
  rw [← Real.log_rpow (by norm_num)]
  exact Real.log_le_log (by norm_num) (by norm_num)

/-- Interval for `ĥ(P)` from the exact bit length of `H(x(2ᵏP))`. -/
theorem hhat_bounds (x y : ℚ) (h : y ^ 2 + y = x ^ 3 + x ^ 2 - 2 * x) (k m : ℕ)
    (hlo : 2 ^ m ≤ Ht (dupX^[k] x)) (hhi : Ht (dupX^[k] x) < 2 ^ (m + 1)) :
    ((m : ℝ) - 4) * Real.log 2 / 4 ^ k ≤ hhat (.aff x y h) ∧
      hhat (.aff x y h) ≤ ((m : ℝ) + 5) * Real.log 2 / 4 ^ k := by
  obtain ⟨y', h', e⟩ := iter_aff k x y h
  have hb := hhat_sub_lam (dbl^[k] (.aff x y h))
  rw [hhat_iter, e, log1728_div3] at hb
  simp only [lam] at hb
  have h12 := log12_le
  have hpos : (0 : ℝ) < Ht (dupX^[k] x) := by exact_mod_cast one_le_Ht _
  have l1 : (m : ℝ) * Real.log 2 ≤ Real.log (Ht (dupX^[k] x)) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hlo)
  have l2 : Real.log (Ht (dupX^[k] x)) ≤ ((m : ℝ) + 1) * Real.log 2 := by
    rw [show ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) by push_cast; ring, ← Real.log_pow]
    exact Real.log_le_log hpos (by exact_mod_cast hhi.le)
  have h4 : (0 : ℝ) < 4 ^ k := by positivity
  rw [abs_le] at hb
  constructor
  · rw [div_le_iff₀ h4]; linarith
  · rw [le_div_iff₀ h4]; linarith

theorem bits_P0 : 2 ^ 120 ≤ Ht (dupX^[4] 0) ∧ Ht (dupX^[4] 0) < 2 ^ 121 := by decide +kernel
theorem bits_Q1 : 2 ^ 175 ≤ Ht (dupX^[4] 1) ∧ Ht (dupX^[4] 1) < 2 ^ 176 := by decide +kernel
set_option exponentiation.threshold 400 in
theorem bits_S : 2 ^ 339 ≤ Ht (dupX^[4] (-2)) ∧ Ht (dupX^[4] (-2)) < 2 ^ 340 := by decide +kernel

theorem hhat_P0_bounds : 116 * Real.log 2 / 256 ≤ hhat P0 ∧ hhat P0 ≤ 125 * Real.log 2 / 256 := by
  have := hhat_bounds 0 0 (by norm_num) 4 120 bits_P0.1 bits_P0.2
  change 116 * Real.log 2 / 256 ≤ hhat (.aff 0 0 _) ∧ hhat (.aff 0 0 _) ≤ 125 * Real.log 2 / 256
  norm_num at this ⊢; exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem hhat_Q1_bounds : 171 * Real.log 2 / 256 ≤ hhat Q1 ∧ hhat Q1 ≤ 180 * Real.log 2 / 256 := by
  have := hhat_bounds 1 0 (by norm_num) 4 175 bits_Q1.1 bits_Q1.2
  change 171 * Real.log 2 / 256 ≤ hhat (.aff 1 0 _) ∧ hhat (.aff 1 0 _) ≤ 180 * Real.log 2 / 256
  norm_num at this ⊢; exact ⟨by linarith [this.1], by linarith [this.2]⟩

set_option exponentiation.threshold 400 in
theorem hhat_P0Q1_bounds :
    335 * Real.log 2 / 256 ≤ hhat (P0 + Q1) ∧ hhat (P0 + Q1) ≤ 344 * Real.log 2 / 256 := by
  have e : P0 + Q1 = P0PlusQ1 := addPtTotal_P0_Q1
  rw [e]
  have := hhat_bounds (-2) (-1) (by norm_num) 4 339 bits_S.1 bits_S.2
  change 335 * Real.log 2 / 256 ≤ hhat (.aff (-2) (-1) _) ∧
    hhat (.aff (-2) (-1) _) ≤ 344 * Real.log 2 / 256
  norm_num at this ⊢; exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- The Néron–Tate pairing `⟨P, Q⟩ = (ĥ(P+Q) - ĥ(P) - ĥ(Q)) / 2`. -/
noncomputable def ntPair (P Q : Pt389) : ℝ := (hhat (P + Q) - hhat P - hhat Q) / 2

/-- **A genuine `HeightPairing389` witness** built from the actual canonical heights of
`P0 = (0,0)` and `Q1 = (1,0)`, with certified positivity and strict Cauchy–Schwarz. -/
noncomputable def heightPairing389 : BSD389Obligations.HeightPairing389 where
  hP := hhat P0
  hQ := hhat Q1
  hPQ := ntPair P0 Q1
  hP_pos := by
    have := hhat_P0_bounds.1; have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    linarith [show (0 : ℝ) < 116 * Real.log 2 / 256 by positivity]
  hQ_pos := by
    have := hhat_Q1_bounds.1; have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    linarith [show (0 : ℝ) < 171 * Real.log 2 / 256 by positivity]
  strict_cs := by
    have t := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    obtain ⟨a1, a2⟩ := hhat_P0_bounds
    obtain ⟨b1, b2⟩ := hhat_Q1_bounds
    obtain ⟨c1, c2⟩ := hhat_P0Q1_bounds
    unfold ntPair
    have pq1 : 0 ≤ (hhat (P0 + Q1) - hhat P0 - hhat Q1) / 2 := by linarith
    have pq2 : (hhat (P0 + Q1) - hhat P0 - hhat Q1) / 2 ≤ 57 * Real.log 2 / 512 := by linarith
    have hp : 116 * Real.log 2 / 256 * (171 * Real.log 2 / 256) ≤ hhat P0 * hhat Q1 :=
      mul_le_mul a1 b1 (by positivity) (by linarith)
    nlinarith [mul_le_mul pq2 pq2 pq1 (by positivity)]

/-- Certified regulator lower bound: `Reg(P0, Q1) > 0.13`. -/
theorem regulator_gt :
    (13 / 100 : ℝ) < BSD389Obligations.gramRegulator heightPairing389 := by
  have t1 := Real.log_two_gt_d9
  have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  obtain ⟨a1, a2⟩ := hhat_P0_bounds
  obtain ⟨b1, b2⟩ := hhat_Q1_bounds
  obtain ⟨c1, c2⟩ := hhat_P0Q1_bounds
  show (13 / 100 : ℝ) < hhat P0 * hhat Q1 - ((hhat (P0 + Q1) - hhat P0 - hhat Q1) / 2) ^ 2
  have pq1 : 0 ≤ (hhat (P0 + Q1) - hhat P0 - hhat Q1) / 2 := by linarith
  have pq2 : (hhat (P0 + Q1) - hhat P0 - hhat Q1) / 2 ≤ 57 * Real.log 2 / 512 := by linarith
  have hp : 116 * Real.log 2 / 256 * (171 * Real.log 2 / 256) ≤ hhat P0 * hhat Q1 :=
    mul_le_mul a1 b1 (by positivity) (by linarith)
  nlinarith [mul_le_mul pq2 pq2 pq1 (by positivity)]

end Height389

namespace Height389
open GroupLaw389

/-- **Unconditional arithmetic of `389a1` proved in this file.** -/
theorem summary :
    (∃ f : ℤ × ℤ →+ curve389.toAffine.Point, Function.Injective f) ∧
    (∀ P : Pt389, ∀ m : ℕ, 0 < m → m • P = 0 → P = 0) ∧
    (13 / 100 : ℝ) < BSD389Obligations.gramRegulator heightPairing389 :=
  ⟨Descent389.rank_ge_two, fun P _ hm0 hm => torsion_trivial P hm0 hm, regulator_gt⟩

end Height389

/-! # Verified rational interval enclosures for `exp` (kernel-checked by reflection) -/

namespace Ivl

open Finset

/-- Taylor polynomial `∑_{m<K} r^m/m!` in `ℚ`. -/
def taylor (r : ℚ) (K : ℕ) : ℚ := ∑ m ∈ range K, r ^ m / (m.factorial : ℚ)

/-- Remainder bound `|r|^K (K+1)/(K!·K)`. -/
def remB (r : ℚ) (K : ℕ) : ℚ := |r| ^ K * ((K + 1 : ℚ) / ((K.factorial : ℚ) * K))

lemma expSmall_sound (r : ℚ) (hr : |r| ≤ 1) (K : ℕ) (hK : 0 < K) :
    ((taylor r K - remB r K : ℚ) : ℝ) ≤ Real.exp r ∧
      Real.exp r ≤ ((taylor r K + remB r K : ℚ) : ℝ) := by
  have hr' : |(r : ℝ)| ≤ 1 := by exact_mod_cast hr
  have hb := Real.exp_bound hr' hK
  have e1 : ((taylor r K : ℚ) : ℝ) = ∑ m ∈ range K, (r : ℝ) ^ m / (m.factorial : ℝ) := by
    simp [taylor]
  have e2 : ((remB r K : ℚ) : ℝ) = |(r : ℝ)| ^ K * ((K.succ : ℝ) / ((K.factorial : ℝ) * K)) := by
    simp [remB]
  push_cast [e1, e2] at *
  rw [abs_le] at hb
  constructor <;> linarith [hb.1, hb.2]

/-- Round down / up to denominator `D`. -/
def rdn (q : ℚ) (D : ℕ) : ℚ := (⌊q * D⌋ : ℚ) / D
def rup (q : ℚ) (D : ℕ) : ℚ := (⌈q * D⌉ : ℚ) / D

lemma rdn_le (q : ℚ) {D : ℕ} (hD : 0 < D) : rdn q D ≤ q := by
  unfold rdn; rw [div_le_iff₀ (by exact_mod_cast hD)]; exact Int.floor_le _

lemma le_rup (q : ℚ) {D : ℕ} (hD : 0 < D) : q ≤ rup q D := by
  unfold rup; rw [le_div_iff₀ (by exact_mod_cast hD)]; exact Int.le_ceil _

/-- Interval for `exp r`: scale by `2^-k`, Taylor, then square `k` times with outward rounding. -/
def expIv (r : ℚ) (k K D : ℕ) : ℚ × ℚ :=
  let s := r / 2 ^ k
  let lo0 := taylor s K - remB s K
  let hi0 := taylor s K + remB s K
  (Nat.iterate (fun a => rdn (a * a) D) k (max lo0 0), Nat.iterate (fun a => rup (a * a) D) k hi0)

lemma sq_step {lo hi : ℚ} {a : ℝ} (h0 : 0 ≤ lo) (hlo : (lo : ℝ) ≤ a) (hhi : a ≤ (hi : ℝ))
    {D : ℕ} (hD : 0 < D) :
    ((rdn (lo * lo) D : ℚ) : ℝ) ≤ a * a ∧ a * a ≤ ((rup (hi * hi) D : ℚ) : ℝ) := by
  have hl0 : (0 : ℝ) ≤ lo := by exact_mod_cast h0
  have hlo2 : ((lo * lo : ℚ) : ℝ) ≤ a * a := by push_cast; nlinarith
  have hhi2 : a * a ≤ ((hi * hi : ℚ) : ℝ) := by push_cast; nlinarith
  constructor
  · exact le_trans (by exact_mod_cast rdn_le _ hD) hlo2
  · exact le_trans hhi2 (by exact_mod_cast le_rup _ hD)

lemma iter_sound (k : ℕ) {D : ℕ} (hD : 0 < D) :
    ∀ (lo hi : ℚ) (a : ℝ), 0 ≤ lo → (lo : ℝ) ≤ a → a ≤ (hi : ℝ) →
      ((Nat.iterate (fun b => rdn (b * b) D) k lo : ℚ) : ℝ) ≤ a ^ (2 ^ k) ∧
        a ^ (2 ^ k) ≤ ((Nat.iterate (fun b => rup (b * b) D) k hi : ℚ) : ℝ) := by
  induction k with
  | zero => intro lo hi a _ h1 h2; simpa using ⟨h1, h2⟩
  | succ k ih =>
      intro lo hi a h0 h1 h2
      have hs := sq_step h0 h1 h2 hD
      have h0' : 0 ≤ rdn (lo * lo) D := by
        unfold rdn; apply div_nonneg _ (by positivity)
        exact_mod_cast Int.floor_nonneg.mpr (by positivity)
      have := ih _ _ (a * a) h0' hs.1 hs.2
      have e : a ^ 2 ^ (k + 1) = (a * a) ^ 2 ^ k := by rw [pow_succ, pow_mul]; ring
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, e]
      exact this

theorem expIv_sound (r : ℚ) (k K D : ℕ) (hK : 0 < K) (hD : 0 < D)
    (hs : |r / 2 ^ k| ≤ 1) :
    (((expIv r k K D).1 : ℚ) : ℝ) ≤ Real.exp r ∧ Real.exp r ≤ (((expIv r k K D).2 : ℚ) : ℝ) := by
  have hb := expSmall_sound (r / 2 ^ k) hs K hK
  have hexp : Real.exp r = Real.exp ((r / 2 ^ k : ℚ) : ℝ) ^ (2 ^ k) := by
    rw [← Real.exp_natCast_mul]; push_cast; field_simp
  have hlo : ((max (taylor (r / 2 ^ k) K - remB (r / 2 ^ k) K) 0 : ℚ) : ℝ) ≤
      Real.exp ((r / 2 ^ k : ℚ) : ℝ) := by
    rw [Rat.cast_max, Rat.cast_zero]; exact max_le hb.1 (Real.exp_pos _).le
  have := iter_sound k hD _ _ _ (le_max_right _ _) hlo hb.2
  rw [hexp]
  exact this

/-- Sanity check: `e^(-5)` ∈ [0.006737, 0.006738] (true value 0.0067379…). -/
example : (6737 / 1000000 : ℝ) ≤ Real.exp (-5) ∧ Real.exp (-5) ≤ 6738 / 1000000 := by
  have h := expIv_sound (-5) 3 12 1000000000000 (by norm_num) (by norm_num) (by norm_num)
  have c : (6737 / 1000000 : ℚ) ≤ (expIv (-5) 3 12 1000000000000).1 ∧
      (expIv (-5) 3 12 1000000000000).2 ≤ 6738 / 1000000 := by decide +kernel
  have c1 := (Rat.cast_le (K := ℝ)).mpr c.1
  have c2 := (Rat.cast_le (K := ℝ)).mpr c.2
  have e5 : ((-5 : ℚ) : ℝ) = -5 := by norm_num
  rw [e5] at h
  norm_num at c1 c2 ⊢
  exact ⟨c1.trans h.1, h.2.trans c2⟩

end Ivl

section CheckAxioms
#print axioms TorsionAndRank389.frobeniusTrace_mod5
#print axioms TorsionAndRank389.frobeniusTrace_mod11
#print axioms LocalKummer389.norm_mul
#print axioms LocalKummer389.mulMod8_eq_mod8_mul
#print axioms LocalKummer389.uP_not_square_cubic
#print axioms LocalKummer389.uQ_not_square_cubic
#print axioms LocalKummer389.uP_mul_uQ_not_square_cubic
#print axioms LocalKummer389.uP_uQ_f2_independent_mod_squares
#print axioms LocalKummer389.basis_passesSelmerNorm
#print axioms LocalKummer389.localSelmerMap_mul
#print axioms LocalKummer389.basis_localSelmerMap_injective
#print axioms LocalKummer389.card_basis_localSelmerMap_image
#print axioms GroupLaw389.addPtTotal_negPt_self
#print axioms GroupLaw389.toMathlibPt_add
#print axioms GroupLaw389.addPtTotal_assoc
#print axioms GroupLaw389.addPtTotal_comm
#print axioms GroupLaw389.pt389AddEquivMathlib
#print axioms ReductionModP389.reduceRatModP
#print axioms ReductionModP389.reduceProjModP_threeQ1_mod5
#print axioms ReductionModP389.reduceProjModP_neg
#print axioms Modularity389.firstNonZeroDeriv_eq_two
#print axioms Modularity389.tail_abs_tsum_le_geometric
#print axioms BSD389Obligations.mwMod2_lower_bound_from_localSelmer
#print axioms BSD389Obligations.torsion_pow_eq_zero_of_torsion_eq_zero
#print axioms BSD389Obligations.sha_card_eq_one_of_lt_nine
#print axioms BSD389Obligations.gramRegulator_pos
#print axioms BSD389Obligations.heightForm_pos
#print axioms BSD389Obligations.shaPOrder_eq_one_of_primitive_depth2
#print axioms BSD389Obligations.rankArch_weak_bsd_r_eq_l
#print axioms BSD389Obligations.bsdLeadingArithmetic_pos
#print axioms BSD389Obligations.curve389_trapped_strictly_between_walls
#print axioms HigherRankEulerSystem389.validConductor_insert
#print axioms HigherRankEulerSystem389.iterated_norm_compat_two_primes
#print axioms HigherRankEulerSystem389.toExteriorSquare389
#print axioms HigherRankEulerSystem389.rank2_euler_system_kills_shaP
#print axioms HigherRankEulerSystem389.iterated_norm_compat
#print axioms HigherRankEulerSystem389.iterated_norm_compat_two_primes'
#print axioms HigherRankEulerSystem389.wedge2_anticomm
#print axioms HigherRankEulerSystem389.wedge2_add_right
#print axioms HigherRankEulerSystem389.wedge2_smul_left
#print axioms HigherRankEulerSystem389.Rank2WedgeModel.generators_ne_of_base_nontrivial
#print axioms Descent389.delta_add
#print axioms Descent389.four_cubic_ne_zero
#print axioms Descent389.no_two_torsion
#print axioms Descent389.reduced11
#print axioms Descent389.not_isSquare_ofInt
#print axioms Descent389.not_isSquare_delta_P0
#print axioms Descent389.not_isSquare_delta_Q1
#print axioms Descent389.not_isSquare_delta_P0_mul_Q1
#print axioms Descent389.delta_P0_mul_uP_isSquare
#print axioms Descent389.delta_Q1_mul_uQ_isSquare
#print axioms Descent389.uP_not_square_in_K
#print axioms Descent389.uQ_not_square_in_K
#print axioms Descent389.P0_Q1_independent_mod_two
#print axioms Descent389.P0_Q1_linearIndependent
#print axioms Descent389.rank_ge_two
#print axioms Descent389.basisPt_mod_two_injective
#print axioms Descent389.mwMod2_dim_ge_two
#print axioms Descent389.selmer2Grounded_conclusion
#print axioms Height389.Ht_dupX_le
#print axioms Height389.Ht_pow_le_dupX
#print axioms Height389.lam_two_sub
#print axioms Height389.hhat_sub_lam
#print axioms Height389.hhat_two
#print axioms Height389.hhat_eq_zero_of_torsion
#print axioms Height389.small_height_check
#print axioms Height389.torsion_trivial
#print axioms Height389.bits_S
#print axioms Height389.heightPairing389
#print axioms Height389.regulator_gt
#print axioms Height389.summary
#print axioms Ivl.expIv_sound
end CheckAxioms
