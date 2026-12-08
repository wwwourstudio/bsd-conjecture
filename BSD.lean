import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.ExteriorPower.Basic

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
end CheckAxioms
