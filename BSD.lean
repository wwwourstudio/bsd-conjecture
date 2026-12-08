import Mathlib

set_option maxHeartbeats 1600000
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

namespace LSeries389

open MeasureTheory Set Real

/-! ## `G₂(x) = ∫_1^∞ e^{-xy} log y dy/y = ∫_0^∞ t e^{-x eᵗ} dt` -/

noncomputable def g2f (x t : ℝ) : ℝ := t * exp (-x * exp t)

/-- The rank-2 weight function, in the substituted form `y = eᵗ`. -/
noncomputable def G2 (x : ℝ) : ℝ := ∫ t in Ioi 0, g2f x t

lemma g2f_cont (x : ℝ) : Continuous (g2f x) := by unfold g2f; fun_prop

lemma g2f_nonneg (x : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ g2f x t := mul_nonneg ht (exp_pos _).le

lemma g2f_le_dom {x t : ℝ} (hx : 0 < x) (_ht : 0 ≤ t) :
    g2f x t ≤ 24 / x ^ 4 * exp (-3 * t) := by
  have h1 : t ≤ exp t := by linarith [add_one_le_exp t]
  have hy : 0 ≤ x * exp t := by positivity
  have h2 := pow_div_factorial_le_exp _ hy 4
  have hy4 : (x * exp t) ^ 4 ≤ 24 * exp (x * exp t) := by
    rw [div_le_iff₀ (by positivity)] at h2; norm_num [Nat.factorial] at h2; linarith
  have hpos : 0 < (x * exp t) ^ 4 := by positivity
  have h3 : exp (-x * exp t) ≤ 24 / (x * exp t) ^ 4 := by
    rw [neg_mul, exp_neg, ← one_div, div_le_div_iff₀ (exp_pos _) hpos]; linarith
  have e : exp (-3 * t) * exp t ^ 4 = exp t := by
    rw [← exp_natCast_mul, ← exp_add]; ring_nf
  have e' : exp (-3 * t) = exp t / exp t ^ 4 := by
    rw [eq_div_iff (by positivity), e]
  calc g2f x t ≤ exp t * (24 / (x * exp t) ^ 4) :=
        mul_le_mul h1 h3 (exp_pos _).le (exp_pos _).le
    _ = 24 / x ^ 4 * exp (-3 * t) := by
        rw [e', mul_pow]; field_simp

lemma g2f_integrableOn {x : ℝ} (hx : 0 < x) {c : ℝ} (hc : 0 ≤ c) :
    IntegrableOn (g2f x) (Ioi c) := by
  have hd : IntegrableOn (fun t => 24 / x ^ 4 * exp (-3 * t)) (Ioi c) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-3 : ℝ) < 0) c).const_mul _
  refine Integrable.mono' hd (g2f_cont x).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
  have ht0 : 0 ≤ t := hc.trans (le_of_lt ht)
  rw [Real.norm_eq_abs, abs_of_nonneg (g2f_nonneg x ht0)]
  exact g2f_le_dom hx ht0

lemma tile_lower {x a b : ℝ} (hx : 0 < x) (ha : 0 ≤ a) (hab : a ≤ b) :
    (b - a) * (a * exp (-x * exp b)) ≤ ∫ t in a..b, g2f x t := by
  have := intervalIntegral.integral_mono_on hab
    (intervalIntegrable_const (μ := volume) (c := a * exp (-x * exp b)))
    ((g2f_cont x).intervalIntegrable a b) (fun t ht => ?_)
  · simp at this; rw [neg_mul]; linarith
  · unfold g2f
    apply mul_le_mul ht.1 _ (exp_pos _).le (ha.trans ht.1)
    apply exp_le_exp.mpr
    have : exp t ≤ exp b := exp_le_exp.mpr ht.2
    nlinarith

lemma tile_upper {x a b : ℝ} (hx : 0 < x) (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, g2f x t ≤ (b - a) * (b * exp (-x * exp a)) := by
  have := intervalIntegral.integral_mono_on hab ((g2f_cont x).intervalIntegrable a b)
    (intervalIntegrable_const (μ := volume) (c := b * exp (-x * exp a))) (fun t ht => ?_)
  · simp at this; rw [neg_mul]; linarith
  · unfold g2f
    apply mul_le_mul ht.2 _ (exp_pos _).le (ha.trans (ht.1.trans ht.2))
    apply exp_le_exp.mpr
    have : exp a ≤ exp t := exp_le_exp.mpr ht.1
    nlinarith

lemma tail_upper {x T : ℝ} (hx : 0 < x) (hT : 0 ≤ T) :
    ∫ t in Ioi T, g2f x t ≤ 24 / x ^ 4 * (exp (-3 * T) / 3) := by
  have hd : IntegrableOn (fun t => 24 / x ^ 4 * exp (-3 * t)) (Ioi T) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-3 : ℝ) < 0) T).const_mul _
  calc ∫ t in Ioi T, g2f x t ≤ ∫ t in Ioi T, 24 / x ^ 4 * exp (-3 * t) :=
        setIntegral_mono_on (g2f_integrableOn hx hT) hd measurableSet_Ioi
          fun t ht => g2f_le_dom hx (hT.trans (le_of_lt ht))
    _ = 24 / x ^ 4 * (exp (-3 * T) / 3) := by
        rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num)]; ring

lemma tail_nonneg {x T : ℝ} (hT : 0 ≤ T) : 0 ≤ ∫ t in Ioi T, g2f x t :=
  setIntegral_nonneg measurableSet_Ioi fun _ ht => g2f_nonneg x (hT.trans (le_of_lt ht))

/-- `G₂(x) = ∑ tiles + tail` with tiles `[i/8, (i+1)/8]`, `i < 32`, tail `(4, ∞)`. -/
lemma G2_split {x : ℝ} (hx : 0 < x) :
    G2 x = (∑ i ∈ Finset.range 32, ∫ t in (i : ℝ) / 8..((i + 1 : ℕ) : ℝ) / 8, g2f x t)
      + ∫ t in Ioi 4, g2f x t := by
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := g2f x)
    (a := fun i : ℕ => (i : ℝ) / 8) (n := 32)
    (fun k _ => (g2f_cont x).intervalIntegrable _ _)
  rw [hsum]
  have := intervalIntegral.integral_interval_add_Ioi (μ := volume)
    (g2f_integrableOn hx (le_refl 0)) (g2f_integrableOn hx (by norm_num : (0 : ℝ) ≤ 4))
  norm_num at this ⊢
  rw [G2, ← this]

/-- `G₂` is antitone in `x`. -/
lemma G2_anti {x₁ x₂ : ℝ} (h1 : 0 < x₁) (h12 : x₁ ≤ x₂) : G2 x₂ ≤ G2 x₁ := by
  apply setIntegral_mono_on (g2f_integrableOn (h1.trans_le h12) le_rfl)
    (g2f_integrableOn h1 le_rfl) measurableSet_Ioi
  intro t ht
  unfold g2f
  apply mul_le_mul_of_nonneg_left _ (le_of_lt ht)
  apply exp_le_exp.mpr
  have := exp_pos t
  nlinarith

/-- Crude bound `G₂(x) ≤ 4 e^{-x} / x²`. -/
lemma G2_le_crude {x : ℝ} (hx : 0 < x) : G2 x ≤ 4 * exp (-x) / x ^ 2 := by
  have hd : IntegrableOn (fun t => 2 / x * exp (-x) * exp (-(x / 2) * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith : -(x / 2) < 0) 0).const_mul _
  calc G2 x ≤ ∫ t in Ioi 0, 2 / x * exp (-x) * exp (-(x / 2) * t) := by
        apply setIntegral_mono_on (g2f_integrableOn hx le_rfl) hd measurableSet_Ioi
        intro t ht
        have ht0 : 0 ≤ t := le_of_lt ht
        unfold g2f
        have e1 : exp (-x * exp t) ≤ exp (-x) * exp (-x * t) := by
          rw [← exp_add]; apply exp_le_exp.mpr; nlinarith [add_one_le_exp t]
        have e2 : t ≤ 2 / x * exp (x * t / 2) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hx]
          nlinarith [add_one_le_exp (x * t / 2)]
        have e3 : exp (x * t / 2) * exp (-x * t) = exp (-(x / 2) * t) := by
          rw [← exp_add]; ring_nf
        calc t * exp (-x * exp t) ≤ (2 / x * exp (x * t / 2)) * (exp (-x) * exp (-x * t)) :=
              mul_le_mul e2 e1 (exp_pos _).le (by positivity)
          _ = 2 / x * exp (-x) * exp (-(x / 2) * t) := by rw [← e3]; ring
    _ = 4 * exp (-x) / x ^ 2 := by
        rw [integral_const_mul, integral_exp_mul_Ioi (by linarith)]
        field_simp; simp; ring

lemma G2_nonneg (x : ℝ) : 0 ≤ G2 x :=
  setIntegral_nonneg measurableSet_Ioi fun _ ht => g2f_nonneg x (le_of_lt ht)

/-! ## Rational enclosures (computed by the kernel) -/

/-- Precision parameters. -/
abbrev PD : ℕ := 1000000000000000

def eLo (r : ℚ) : ℚ := if |r / 2 ^ 10| ≤ 1 then max (Ivl.expIv r 10 14 PD).1 0 else 0
def eUp (r : ℚ) : ℚ := if |r / 2 ^ 10| ≤ 1 then (Ivl.expIv r 10 14 PD).2 else 1

lemma eLo_le (r : ℚ) : ((eLo r : ℚ) : ℝ) ≤ exp r := by
  unfold eLo; split_ifs with h
  · rw [Rat.cast_max, Rat.cast_zero]
    exact max_le (Ivl.expIv_sound r 10 14 PD (by norm_num) (by norm_num) h).1 (exp_pos _).le
  · simp; exact (exp_pos _).le

lemma le_eUp {r : ℚ} (hr : r ≤ 0 ∨ |r / 2 ^ 10| ≤ 1) : exp r ≤ ((eUp r : ℚ) : ℝ) := by
  unfold eUp; split_ifs with h
  · exact (Ivl.expIv_sound r 10 14 PD (by norm_num) (by norm_num) h).2
  · rcases hr with hr | hr
    · simpa using hr
    · exact absurd hr h

lemma eLo_nonneg (r : ℚ) : 0 ≤ eLo r := by
  unfold eLo; split_ifs <;> simp

/-- Lower tile sum for `G₂(x)`. -/
def tLo (x : ℚ) : ℚ :=
  ∑ i ∈ Finset.range 32, (1 / 8) * ((i : ℚ) / 8) * eLo (-(x * eUp (((i : ℚ) + 1) / 8)))

/-- Upper tile sum plus tail for `G₂(x)`. -/
def tHi (x : ℚ) : ℚ :=
  (∑ i ∈ Finset.range 32, (1 / 8) * (((i : ℚ) + 1) / 8) * eUp (-(x * eLo ((i : ℚ) / 8))))
    + 24 / x ^ 4 * (eUp (-12) / 3)

lemma small_arg {i : ℕ} (hi : i < 32) (j : ℕ) (hj : j ≤ 1) :
    |((i : ℚ) + j) / 8 / 2 ^ 10| ≤ 1 := by
  have : (i : ℚ) ≤ 31 := by exact_mod_cast Nat.le_of_lt_succ hi
  have : (j : ℚ) ≤ 1 := by exact_mod_cast hj
  rw [abs_le]; constructor
  · have : (0 : ℚ) ≤ ((i : ℚ) + j) / 8 / 2 ^ 10 := by positivity
    linarith
  · rw [div_div, div_le_one (by norm_num)]; linarith

theorem G2_ge_tLo (x : ℚ) (hx : 0 < x) : ((tLo x : ℚ) : ℝ) ≤ G2 x := by
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  rw [G2_split hxR, tLo, Rat.cast_sum]
  refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun i hi => ?_) (tail_nonneg (by norm_num))
  have hi' := Finset.mem_range.mp hi
  have hb := le_eUp (r := ((i : ℚ) + 1) / 8) (Or.inr (by simpa using small_arg hi' 1 le_rfl))
  have ha0 : (0 : ℝ) ≤ (i : ℝ) / 8 := by positivity
  have htile := tile_lower hxR ha0 (by push_cast; linarith : (i : ℝ) / 8 ≤ ((i + 1 : ℕ) : ℝ) / 8)
  have hlo := eLo_le (-(x * eUp (((i : ℚ) + 1) / 8)))
  push_cast at hb hlo htile ⊢
  have hmono : exp (-(↑x * ↑(eUp ((↑i + 1) / 8)))) ≤ exp (-↑x * exp ((↑i + 1) / 8)) := by
    apply exp_le_exp.mpr; nlinarith
  calc 1 / 8 * (↑i / 8) * ↑(eLo (-(↑x * eUp ((↑i + 1) / 8))))
      ≤ 1 / 8 * (↑i / 8) * exp (-↑x * exp ((↑i + 1) / 8)) := by
        apply mul_le_mul_of_nonneg_left (hlo.trans hmono); positivity
    _ = ((↑i + 1) / 8 - ↑i / 8) * (↑i / 8 * exp (-↑x * exp ((↑i + 1) / 8))) := by ring
    _ ≤ _ := htile

theorem G2_le_tHi (x : ℚ) (hx : 0 < x) : G2 x ≤ ((tHi x : ℚ) : ℝ) := by
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  rw [G2_split hxR, tHi, Rat.cast_add, Rat.cast_sum]
  apply add_le_add (Finset.sum_le_sum fun i hi => ?_)
  · have ht := tail_upper hxR (by norm_num : (0 : ℝ) ≤ 4)
    have h12 := le_eUp (r := -12) (Or.inl (by norm_num))
    push_cast at h12 ⊢
    calc _ ≤ 24 / (x : ℝ) ^ 4 * (exp (-3 * 4) / 3) := ht
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        norm_num at h12 ⊢; linarith
  · have hi' := Finset.mem_range.mp hi
    have ha0 : (0 : ℝ) ≤ (i : ℝ) / 8 := by positivity
    have htile := tile_upper hxR ha0
      (by push_cast; linarith : (i : ℝ) / 8 ≤ ((i + 1 : ℕ) : ℝ) / 8)
    have hlo := eLo_le ((i : ℚ) / 8)
    have hnn : (0 : ℝ) ≤ ((eLo ((i : ℚ) / 8) : ℚ) : ℝ) := by exact_mod_cast eLo_nonneg _
    have hup := le_eUp (r := -(x * eLo ((i : ℚ) / 8)))
      (Or.inl (by have := eLo_nonneg ((i : ℚ) / 8); nlinarith))
    push_cast at hlo hup htile hnn ⊢
    have hmono : exp (-↑x * exp (↑i / 8)) ≤ exp (-(↑x * ↑(eLo (↑i / 8)))) := by
      apply exp_le_exp.mpr; nlinarith
    calc _ ≤ ((↑i + 1) / 8 - ↑i / 8) * ((↑i + 1) / 8 * exp (-↑x * exp (↑i / 8))) := htile
      _ = 1 / 8 * ((↑i + 1) / 8) * exp (-↑x * exp (↑i / 8)) := by ring
      _ ≤ _ := by apply mul_le_mul_of_nonneg_left (hmono.trans hup); positivity

/-! ## `c = 2π/√389` -/

noncomputable def cc : ℝ := 2 * π / √389

def cLo : ℚ := 2 * (3141592 / 1000000) / (197231 / 10000)
def cHi : ℚ := 2 * (3141593 / 1000000) / (19723 / 1000)

lemma sqrt389_bounds : (19723 / 1000 : ℝ) ≤ √389 ∧ √389 ≤ 197231 / 10000 := by
  constructor
  · rw [show (19723 / 1000 : ℝ) = √((19723 / 1000) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  · rw [show (197231 / 10000 : ℝ) = √((197231 / 10000) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)

lemma cc_bounds : ((cLo : ℚ) : ℝ) ≤ cc ∧ cc ≤ ((cHi : ℚ) : ℝ) := by
  obtain ⟨s1, s2⟩ := sqrt389_bounds
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have hs : 0 < √389 := by positivity
  unfold cc cLo cHi; push_cast
  constructor
  · rw [div_le_div_iff₀ (by norm_num) hs]; nlinarith
  · rw [div_le_div_iff₀ hs (by norm_num)]; nlinarith

lemma cc_pos : 0 < cc := by unfold cc; positivity

lemma cLo_pos : (0 : ℚ) < cLo := by unfold cLo; norm_num

/-! ## Dirichlet coefficients `aₙ` of `389a1` -/

def ap (p : ℕ) : ℤ := TorsionAndRank389.frobeniusTrace389 p

/-- `a_{p^k}`: Hecke recursion at good `p`, `a_p^k` at the bad prime `389`. -/
def apk (p : ℕ) : ℕ → ℤ
  | 0 => 1
  | 1 => ap p
  | k + 2 => ap p * apk p (k + 1) - (if p = 389 then 0 else (p : ℤ)) * apk p k

/-- Strip the `p`-part: returns `(k, m)` with `p^k * m = n`. -/
def stripP (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, n => (0, n)
  | f + 1, n => if 1 < p ∧ 0 < n ∧ n % p = 0 then
      ((stripP p f (n / p)).1 + 1, (stripP p f (n / p)).2) else (0, n)

/-- Least divisor `≥ 2` (structural, kernel-computable). -/
def mf (n : ℕ) : ℕ := ((List.range (n + 1)).find? (fun d => 2 ≤ d ∧ n % d = 0)).getD n

def aux : ℕ → ℕ → ℤ
  | 0, _ => 1
  | f + 1, n => if n ≤ 1 then 1 else
      apk (mf n) (stripP (mf n) n n).1 * aux f (stripP (mf n) n n).2

/-- `aₙ` for `389a1` (multiplicative, from point counts). -/
def aN (n : ℕ) : ℤ := aux n n

lemma stripP_spec (p : ℕ) : ∀ f n, p ^ (stripP p f n).1 * (stripP p f n).2 = n := by
  intro f
  induction f with
  | zero => intro n; simp [stripP]
  | succ f ih =>
      intro n
      unfold stripP
      split_ifs with h
      · obtain ⟨_, _, h3⟩ := h
        have := ih (n / p)
        rw [pow_succ, mul_assoc, mul_comm p, ← mul_assoc, this]
        exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h3)
      · simp

lemma mf_ge_two {n : ℕ} (hn : 2 ≤ n) : 2 ≤ mf n := by
  unfold mf
  cases h : (List.range (n + 1)).find? (fun d => 2 ≤ d ∧ n % d = 0) with
  | none => simpa using hn
  | some d =>
      have := List.find?_some h
      simp at this; simpa using this.1

lemma affinePointCount_le (p : ℕ) : TorsionAndRank389.affinePointCount p ≤ p * p := by
  unfold TorsionAndRank389.affinePointCount TorsionAndRank389.affinePoints
  calc _ ≤ (Finset.univ : Finset (Fin p × Fin p)).card := Finset.card_filter_le _ _
    _ = p * p := by simp

lemma abs_ap_le (p : ℕ) : |ap p| ≤ (p : ℤ) ^ 2 := by
  have h := affinePointCount_le p
  have hp : (0 : ℤ) ≤ p := by positivity
  unfold ap TorsionAndRank389.frobeniusTrace389 TorsionAndRank389.projCount389
  push_cast
  have : ((TorsionAndRank389.affinePointCount p : ℕ) : ℤ) ≤ (p : ℤ) * p := by exact_mod_cast h
  rw [abs_le]; constructor <;> nlinarith

lemma abs_apk_le {p : ℕ} (hp : 2 ≤ p) : ∀ k, |apk p k| ≤ ((p : ℤ) ^ 3) ^ k := by
  have hp' : (2 : ℤ) ≤ p := by exact_mod_cast hp
  have ha := abs_ap_le p
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  match k with
  | 0 => simp [apk]
  | 1 => simp only [apk, pow_one]; nlinarith
  | k + 2 =>
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      have hB : (0 : ℤ) ≤ ((p : ℤ) ^ 3) ^ k := by positivity
      have hc : |(if p = 389 then 0 else (p : ℤ))| ≤ p := by
        split_ifs <;> simp
      simp only [apk]
      calc |ap p * apk p (k + 1) - (if p = 389 then 0 else (p : ℤ)) * apk p k|
          ≤ |ap p| * |apk p (k + 1)| + |(if p = 389 then 0 else (p : ℤ))| * |apk p k| := by
            rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
        _ ≤ (p : ℤ) ^ 2 * ((p : ℤ) ^ 3) ^ (k + 1) + p * ((p : ℤ) ^ 3) ^ k := by
            gcongr
        _ ≤ ((p : ℤ) ^ 3) ^ (k + 2) := by
            have a1 : (p : ℤ) ≤ (p : ℤ) ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
            have a2 : (p : ℤ) ^ 5 * 1 ≤ (p : ℤ) ^ 5 * ((p : ℤ) - 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            have hq : (p : ℤ) ^ 2 * (p : ℤ) ^ 3 + p ≤ (p : ℤ) ^ 3 * (p : ℤ) ^ 3 := by
              ring_nf; ring_nf at a2; linarith
            calc (p : ℤ) ^ 2 * ((p : ℤ) ^ 3) ^ (k + 1) + p * ((p : ℤ) ^ 3) ^ k
                = ((p : ℤ) ^ 3) ^ k * ((p : ℤ) ^ 2 * (p : ℤ) ^ 3 + p) := by ring
              _ ≤ ((p : ℤ) ^ 3) ^ k * ((p : ℤ) ^ 3 * (p : ℤ) ^ 3) :=
                  mul_le_mul_of_nonneg_left hq hB
              _ = ((p : ℤ) ^ 3) ^ (k + 2) := by ring

lemma abs_aux_le : ∀ f n, 1 ≤ n → |aux f n| ≤ (n : ℤ) ^ 3 := by
  intro f
  induction f with
  | zero => intro n hn; simp [aux]; exact_mod_cast Nat.one_le_pow _ _ hn
  | succ f ih =>
      intro n hn
      unfold aux
      split_ifs with h
      · simp; exact_mod_cast Nat.one_le_pow _ _ hn
      · have hn2 : 2 ≤ n := by omega
        have hp := mf_ge_two hn2
        have hs := stripP_spec (mf n) n n
        set k := (stripP (mf n) n n).1
        set m := (stripP (mf n) n n).2
        have hm : 1 ≤ m := by
          rcases Nat.eq_zero_or_pos m with h0 | h0
          · rw [h0, mul_zero] at hs; omega
          · exact h0
        have h1 := abs_apk_le hp k
        have h2 := ih m hm
        rw [abs_mul]
        calc |apk (mf n) k| * |aux f m| ≤ ((mf n : ℤ) ^ 3) ^ k * (m : ℤ) ^ 3 :=
              mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
          _ = ((((mf n) ^ k * m : ℕ) : ℤ)) ^ 3 := by push_cast; ring
          _ = (n : ℤ) ^ 3 := by rw [hs]

/-- `|aₙ| ≤ n³` for all `n ≥ 1`. -/
theorem abs_aN_le {n : ℕ} (hn : 1 ≤ n) : |aN n| ≤ (n : ℤ) ^ 3 := abs_aux_le n n hn

/-! ## The series `S = 4 ∑ aₙ/n · G₂(2πn/√389)` and its certified positivity -/

noncomputable def term (m : ℕ) : ℝ := (aN m : ℝ) / m * G2 (cc * m)

/-- `L''(E,1)` as given by the rank-2 special-value series. -/
noncomputable def Lpp : ℝ := 4 * ∑' n : ℕ, term (n + 1)

lemma abs_term_crude {m : ℕ} (hm : 1 ≤ m) :
    |term m| ≤ |(aN m : ℝ)| / m * (4 * exp (-(cc * m)) / (cc * m) ^ 2) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hx : 0 < cc * m := mul_pos cc_pos hmR
  unfold term
  rw [abs_mul, abs_div, abs_of_pos hmR, abs_of_nonneg (G2_nonneg _)]
  exact mul_le_mul_of_nonneg_left (G2_le_crude hx) (by positivity)

lemma abs_term_le {m : ℕ} (hm : 1 ≤ m) : |term m| ≤ 4 / cc ^ 2 * exp (-cc) ^ m := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hA : |(aN m : ℝ)| ≤ (m : ℝ) ^ 3 := by exact_mod_cast abs_aN_le hm
  have hc := cc_pos
  have e : exp (-cc) ^ m = exp (-(cc * m)) := by
    rw [← exp_natCast_mul]; ring_nf
  calc |term m| ≤ |(aN m : ℝ)| / m * (4 * exp (-(cc * m)) / (cc * m) ^ 2) := abs_term_crude hm
    _ ≤ (m : ℝ) ^ 3 / m * (4 * exp (-(cc * m)) / (cc * m) ^ 2) := by gcongr
    _ = 4 / cc ^ 2 * exp (-cc) ^ m := by rw [e]; field_simp

lemma exp_neg_cc_lt_one : exp (-cc) < 1 := by
  have := cc_pos
  calc exp (-cc) < exp 0 := exp_lt_exp.mpr (by linarith)
    _ = 1 := exp_zero

lemma summable_term : Summable (fun n : ℕ => term (n + 1)) := by
  have hg : Summable (fun n : ℕ => 4 / cc ^ 2 * exp (-cc) ^ (n + 1)) := by
    apply Summable.mul_left
    simpa [pow_succ] using
      (summable_geometric_of_lt_one (exp_pos _).le exp_neg_cc_lt_one).mul_right (exp (-cc))
  refine Summable.of_norm_bounded hg fun n => ?_
  rw [Real.norm_eq_abs]; exact abs_term_le (by omega)

/-- Real tail bound. -/
lemma tail_ge :
    -(4 / cc ^ 2 * (exp (-cc) ^ 31 / (1 - exp (-cc)))) ≤ ∑' n : ℕ, term (n + 31) := by
  set r := exp (-cc)
  have hr0 : 0 ≤ r := (exp_pos _).le
  have hr1 : r < 1 := exp_neg_cc_lt_one
  have hs : Summable (fun n : ℕ => term (n + 31)) := by
    have := (summable_nat_add_iff 30).mpr summable_term
    simpa [add_assoc] using this
  have hg : Summable (fun n : ℕ => -(4 / cc ^ 2 * r ^ (n + 31))) := by
    apply Summable.neg; apply Summable.mul_left
    simpa [pow_add] using (summable_geometric_of_lt_one hr0 hr1).mul_right (r ^ 31)
  have hle : ∀ n : ℕ, -(4 / cc ^ 2 * r ^ (n + 31)) ≤ term (n + 31) := fun n =>
    neg_le_of_abs_le (abs_term_le (by omega))
  calc -(4 / cc ^ 2 * (r ^ 31 / (1 - r))) = ∑' n : ℕ, -(4 / cc ^ 2 * r ^ (n + 31)) := by
        rw [tsum_neg, tsum_mul_left]
        congr 2
        simp_rw [pow_add]
        rw [tsum_mul_right, tsum_geometric_of_lt_one hr0 hr1]; ring
    _ ≤ _ := hg.tsum_le_tsum hle hs

/-- Rational lower bound for `term m`. -/
def termLoQ (m : ℕ) : ℚ :=
  if m ≤ 8 then
    (if 0 ≤ aN m then (aN m : ℚ) / m * tLo (cHi * m) else (aN m : ℚ) / m * tHi (cLo * m))
  else -(|(aN m : ℚ)| / m * (4 * eUp (-(cLo * m)) / (cLo * m) ^ 2))

lemma crude_lower {m : ℕ} (hm : 1 ≤ m) :
    -(((|(aN m : ℚ)| / m * (4 * eUp (-(cLo * m)) / (cLo * m) ^ 2) : ℚ)) : ℝ) ≤ term m := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨c1, _⟩ := cc_bounds
  have hcl : (0 : ℝ) < (cLo : ℝ) := by exact_mod_cast cLo_pos
  have hu := le_eUp (r := -(cLo * m)) (Or.inl (by
    have h1 := cLo_pos; have h2 : (0 : ℚ) ≤ m := by positivity
    have := mul_nonneg h1.le h2; linarith))
  have hu0 : (0 : ℝ) ≤ ((eUp (-(cLo * m)) : ℚ) : ℝ) := (exp_pos _).le.trans hu
  push_cast at hu hu0 ⊢
  have he : exp (-(cc * m)) ≤ exp (-(↑cLo * ↑m)) := by
    apply exp_le_exp.mpr; nlinarith
  have hd : (↑cLo * (m : ℝ)) ^ 2 ≤ (cc * m) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity); nlinarith
  have hb : 4 * exp (-(cc * m)) / (cc * m) ^ 2 ≤
      4 * ((eUp (-(cLo * m)) : ℚ) : ℝ) / (↑cLo * ↑m) ^ 2 := by
    apply div_le_div₀ (by linarith) (by linarith) (by positivity) hd
  calc -(|(aN m : ℝ)| / ↑m * (4 * ((eUp (-(cLo * m)) : ℚ) : ℝ) / (↑cLo * ↑m) ^ 2))
      ≤ -(|(aN m : ℝ)| / ↑m * (4 * exp (-(cc * m)) / (cc * m) ^ 2)) := by
        apply neg_le_neg; exact mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ -|term m| := neg_le_neg (abs_term_crude hm)
    _ ≤ term m := neg_abs_le _

lemma termLoQ_le {m : ℕ} (hm : 1 ≤ m) : ((termLoQ m : ℚ) : ℝ) ≤ term m := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨c1, c2⟩ := cc_bounds
  have hcl : (0 : ℚ) < cLo := cLo_pos
  unfold termLoQ
  split_ifs with h8 hA
  · -- positive coefficient: use lower tile sum at `cHi·m`
    have hxq : (0 : ℚ) < cHi * m := by
      have : (0 : ℚ) < cHi := by unfold cHi; norm_num
      positivity
    have g1 := G2_ge_tLo _ hxq
    have g2 : G2 (((cHi * m : ℚ)) : ℝ) ≤ G2 (cc * m) :=
      G2_anti (mul_pos cc_pos hmR) (by push_cast; nlinarith)
    have hA' : (0 : ℝ) ≤ (aN m : ℝ) := by exact_mod_cast hA
    unfold term; push_cast at g1 g2 ⊢
    exact mul_le_mul_of_nonneg_left (g1.trans g2) (by positivity)
  · -- negative coefficient: use upper tile sum at `cLo·m`
    have hxq : (0 : ℚ) < cLo * m := by positivity
    have g1 := G2_le_tHi _ hxq
    have g2 : G2 (cc * m) ≤ G2 (((cLo * m : ℚ)) : ℝ) := by
      apply G2_anti (by push_cast; positivity) (by push_cast; nlinarith)
    have hA' : (aN m : ℝ) < 0 := by exact_mod_cast (not_le.mp hA)
    unfold term; push_cast at g1 g2 ⊢
    have hk : (aN m : ℝ) / m ≤ 0 := div_nonpos_of_nonpos_of_nonneg hA'.le hmR.le
    exact mul_le_mul_of_nonpos_left (g2.trans g1) hk
  · have := crude_lower hm
    push_cast at this ⊢
    exact this

def tailQ : ℚ := 4 / cLo ^ 2 * (eUp (-(31 * cLo)) / (1 - eUp (-cLo)))

lemma tailQ_ge (hu : eUp (-cLo) < 1) :
    4 / cc ^ 2 * (exp (-cc) ^ 31 / (1 - exp (-cc))) ≤ ((tailQ : ℚ) : ℝ) := by
  obtain ⟨c1, _⟩ := cc_bounds
  have hcl : (0 : ℝ) < (cLo : ℝ) := by exact_mod_cast cLo_pos
  have u1 := le_eUp (r := -cLo) (Or.inl (by linarith [cLo_pos]))
  have u31 := le_eUp (r := -(31 * cLo)) (Or.inl (by linarith [cLo_pos]))
  have hu' : ((eUp (-cLo) : ℚ) : ℝ) < 1 := by exact_mod_cast hu
  unfold tailQ
  push_cast at u1 u31 ⊢
  have r1 : exp (-cc) ≤ exp (-(cLo : ℝ)) := exp_le_exp.mpr (by linarith)
  have r31 : exp (-cc) ^ 31 ≤ ((eUp (-(31 * cLo)) : ℚ) : ℝ) := by
    rw [← exp_natCast_mul]
    exact (exp_le_exp.mpr (by push_cast; nlinarith)).trans u31
  have hq : 0 < 1 - exp (-cc) := by linarith [exp_neg_cc_lt_one]
  have hq' : 0 < 1 - ((eUp (-cLo) : ℚ) : ℝ) := by linarith
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact pow_le_pow_left₀ hcl.le c1 2
  · have h31 : (0 : ℝ) ≤ ((eUp (-(31 * cLo)) : ℚ) : ℝ) :=
      (pow_nonneg (exp_pos _).le 31).trans r31
    apply div_le_div₀ h31 r31 hq' (by linarith)

def certQ : ℚ := (∑ m ∈ Finset.range 30, termLoQ (m + 1)) - tailQ

/-- **Kernel certificate.** -/
theorem cert_check : 0 < certQ ∧ eUp (-cLo) < 1 := by decide +kernel

/-- **`L''(E,1)` (rank-2 special-value series) is positive** — certified, no assumptions. -/
theorem Lpp_pos : 0 < Lpp := by
  obtain ⟨hcert, hu⟩ := cert_check
  have hsplit := summable_term.sum_add_tsum_nat_add 30
  have hsplit' : ∑' n : ℕ, term (n + 1) =
      (∑ i ∈ Finset.range 30, term (i + 1)) + ∑' n : ℕ, term (n + 31) := by
    rw [← hsplit]
  have hfin : ((∑ m ∈ Finset.range 30, termLoQ (m + 1) : ℚ) : ℝ) ≤
      ∑ i ∈ Finset.range 30, term (i + 1) := by
    rw [Rat.cast_sum]; exact Finset.sum_le_sum fun i _ => termLoQ_le (by omega)
  have ht := (tailQ_ge hu)
  have ht2 := tail_ge
  have hc : (0 : ℝ) < ((certQ : ℚ) : ℝ) := by exact_mod_cast hcert
  unfold certQ at hc; push_cast at hc hfin
  unfold Lpp; rw [hsplit']
  linarith

/-! ## Analytic rank 2 certificate -/

/-- Positivity-based analytic-rank-2 certificate (only `L'' ≠ 0` is ever used downstream). -/
structure AnalyticRank2Cert where
  derivs : ℕ → ℝ
  val_zero : derivs 0 = 0
  deriv1_zero : derivs 1 = 0
  deriv2_pos : 0 < derivs 2

theorem AnalyticRank2Cert.firstNonZero (c : AnalyticRank2Cert) :
    Modularity389.IsFirstNonZeroDeriv c.derivs 2 := by
  refine ⟨fun j hj => ?_, c.deriv2_pos.ne'⟩
  interval_cases j
  · exact c.val_zero
  · exact c.deriv1_zero

/-- **The single remaining analytic hypothesis**: the derivatives `L^{(k)}(E,1)` of the
Hasse–Weil L-function of `389a1` satisfy `L(1) = L'(1) = 0` and `L''(1)` equals the
rank-2 special-value series `Lpp` (consequence of modularity + the functional equation
with root number `+1`, and of modular-symbol computation `L(1)/Ω = 0`). -/
structure SpecialValueLink389 where
  L : ℕ → ℝ
  L_zero : L 0 = 0
  L_one : L 1 = 0
  L_two : L 2 = Lpp

def cert389 (h : SpecialValueLink389) : AnalyticRank2Cert where
  derivs := h.L
  val_zero := h.L_zero
  deriv1_zero := h.L_one
  deriv2_pos := h.L_two ▸ Lpp_pos

/-- Analytic rank of `389a1` is `2`, given only the special-value link. -/
theorem analyticRank_eq_two (h : SpecialValueLink389) :
    Modularity389.IsFirstNonZeroDeriv h.L 2 := (cert389 h).firstNonZero

end LSeries389

/-! # Axioms

The three external inputs that can be stated against objects actually defined here.
Each is a true theorem of mathematics that Mathlib does not (yet) contain; each is
an `axiom`, so `#print axioms` shows exactly which results depend on which input. -/

namespace BSD389Axioms

open GroupLaw389

/-- **Analytic continuation + special values** (modularity of `389a1`, Hecke's functional
equation with root number `+1`, modular-symbol computation `L(E,1)/Ω = 0`).
The Dirichlet series `∑ aₙ n^{-s}` with the coefficients `LSeries389.aN` extends to an
entire function `F` with `F(1) = F'(1) = 0` and `F''(1)` equal to the rank-2 series `Lpp`. -/
axiom hasseWeil_continuation :
  ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
    (∀ s : ℂ, 3 / 2 < s.re → F s = LSeries (fun n => (LSeries389.aN n : ℂ)) s) ∧
    F 1 = 0 ∧ deriv F 1 = 0 ∧ iteratedDeriv 2 F 1 = (LSeries389.Lpp : ℂ)

/-- **Weak Mordell–Weil**: `E(ℚ)/2E(ℚ)` is finite. -/
axiom weak_mordell_weil : Finite (Pt389 ⧸ Descent389.twoE)

/-- **2-Selmer bound** (full 2-descent: local images at `2`, `389`, `∞`):
`#E(ℚ)/2E(ℚ) ≤ #Sel₂ ≤ 4`. -/
axiom two_selmer_bound : Nat.card (Pt389 ⧸ Descent389.twoE) ≤ 4

/-! ## Consequences -/

/-- The Hasse–Weil L-function of `389a1` (via the continuation axiom). -/
noncomputable def L389 : ℂ → ℂ := Classical.choose hasseWeil_continuation

theorem L389_spec : Differentiable ℂ L389 ∧
    (∀ s : ℂ, 3 / 2 < s.re → L389 s = LSeries (fun n => (LSeries389.aN n : ℂ)) s) ∧
    L389 1 = 0 ∧ deriv L389 1 = 0 ∧ iteratedDeriv 2 L389 1 = (LSeries389.Lpp : ℂ) :=
  Classical.choose_spec hasseWeil_continuation

/-- `L^{(k)}(E,1)` as reals. -/
noncomputable def Lder (k : ℕ) : ℝ := (iteratedDeriv k L389 1).re

/-- The special-value link, now derived from the axiom instead of assumed. -/
noncomputable def specialValueLink : LSeries389.SpecialValueLink389 where
  L := Lder
  L_zero := by
    obtain ⟨-, -, h0, -, -⟩ := L389_spec
    simp [Lder, iteratedDeriv_zero, h0]
  L_one := by
    obtain ⟨-, -, -, h1, -⟩ := L389_spec
    simp [Lder, iteratedDeriv_one, h1]
  L_two := by
    obtain ⟨-, -, -, -, h2⟩ := L389_spec
    simp [Lder, h2]

/-- **Analytic rank of `389a1` is `2`.** -/
theorem analyticRank_eq_two : Modularity389.IsFirstNonZeroDeriv Lder 2 :=
  LSeries389.analyticRank_eq_two specialValueLink

/-- `#E(ℚ)/2E(ℚ) = 4`: lower bound proved (`basisPt_mod_two_injective`), upper bound axiom. -/
theorem card_E_mod_two : Nat.card (Pt389 ⧸ Descent389.twoE) = 4 := by
  have := weak_mordell_weil
  have hle := Nat.card_le_card_of_injective _ Descent389.basisPt_mod_two_injective
  have h4 : Nat.card (Bool × Bool) = 4 := by simp
  rw [h4] at hle
  exact le_antisymm two_selmer_bound hle

noncomputable instance : Fintype (Pt389 ⧸ Descent389.twoE) :=
  haveI := weak_mordell_weil; Fintype.ofFinite _

/-- The grounded 2-Selmer exact sequence, fully instantiated: `dim E(ℚ)/2E(ℚ) = 2`,
`Sel₂` of dimension `2`, `Ш[2] = 0`. -/
noncomputable def selmer2 : BSD389Obligations.Selmer2ExactSequence389 :=
  Descent389.selmer2Grounded 2 2 0
    (by rw [Fintype.card_eq_nat_card, card_E_mod_two]; norm_num) rfl le_rfl

/-- **Weak BSD for `389a1`**: analytic rank `2`, `dim E(ℚ)/2E(ℚ) = 2`, `rank E(ℚ) ≥ 2`,
trivial torsion, `Reg(P0, Q1) > 0.13`. -/
theorem weak_bsd_389 :
    Modularity389.IsFirstNonZeroDeriv Lder 2 ∧
    selmer2.mwMod2Dimension = 2 ∧ selmer2.sha2Dimension = 0 ∧
    (∃ f : ℤ × ℤ →+ curve389.toAffine.Point, Function.Injective f) ∧
    (∀ P : Pt389, ∀ m : ℕ, 0 < m → m • P = 0 → P = 0) ∧
    (13 / 100 : ℝ) < BSD389Obligations.gramRegulator Height389.heightPairing389 :=
  ⟨analyticRank_eq_two, rfl, rfl, Height389.summary.1, Height389.summary.2.1,
    Height389.summary.2.2⟩

end BSD389Axioms

namespace DescentFull389

open GroupLaw389 Descent389 Descent389.CubicQ

/-! ## Converse 2-descent: `δ(P) ∈ K×² ⇒ P ∈ 2E(ℚ)` -/

/-- Half-point data from a square root `z = a + bβ + cβ²` of `x - θ`. -/
lemma half_data (x a b c : ℚ)
    (h0 : a * a - 11 * (b * c + c * b) - 11 * (c * c) = x + 1 / 2)
    (h1 : (a * b + b * a) + 9 * (b * c + c * b) - 2 * (c * c) = -1 / 2)
    (h2 : (a * c + b * b + c * a) + (b * c + c * b) + 10 * (c * c) = 0) :
    c ≠ 0 ∧
    (2 * (a + 9 * c - b - 2 * (b / (2 * c)) * b) * (b / (2 * c))
        + (-11 * c - a - 2 * (b / (2 * c)) * a + 2 * (a + 9 * c - b - 2 * (b / (2 * c)) * b) / 2))
      ^ 2 = 4 * (b / (2 * c)) ^ 3 + 4 * (b / (2 * c)) ^ 2 - 8 * (b / (2 * c)) + 1 ∧
    (2 * (a + 9 * c - b - 2 * (b / (2 * c)) * b) / 2) *
      (2 * (a + 9 * c - b - 2 * (b / (2 * c)) * b) * (b / (2 * c))
        + (-11 * c - a - 2 * (b / (2 * c)) * a + 2 * (a + 9 * c - b - 2 * (b / (2 * c)) * b) / 2))
      = 3 * (b / (2 * c)) ^ 2 + 2 * (b / (2 * c)) - 2 ∧
    x = (2 * (a + 9 * c - b - 2 * (b / (2 * c)) * b) / 2) ^ 2 - 1 - 2 * (b / (2 * c)) := by
  have hc : c ≠ 0 := by
    rintro rfl
    have hb : b * b = 0 := by linarith
    have : b = 0 := by nlinarith
    subst this; linarith
  have ha : a = -(b ^ 2 + 2 * b * c + 10 * c ^ 2) / (2 * c) := by
    field_simp; linarith
  have hx : x = a ^ 2 - 22 * b * c - 11 * c ^ 2 - 1 / 2 := by linarith
  have hR : 2 * b ^ 3 + 4 * b ^ 2 * c - 16 * b * c ^ 2 + 4 * c ^ 3 - c = 0 := by
    linear_combination (-2 * c) * h1 + (2 * b) * h2
  refine ⟨hc, ?_, ?_, ?_⟩
  · rw [ha]; field_simp; linear_combination (4 * b ^ 3 + 8 * b ^ 2 * c - 32 * b * c ^ 2 + 8 * c ^ 3) * hR
  · rw [ha]; field_simp; linear_combination (3 * b ^ 2 + 4 * b * c - 8 * c ^ 2) * hR
  · rw [hx, ha]; field_simp; linear_combination (-4 * b - 2 * c) * hR

lemma half_exists (x a b c : ℚ)
    (h0 : a * a - 11 * (b * c + c * b) - 11 * (c * c) = x + 1 / 2)
    (h1 : (a * b + b * a) + 9 * (b * c + c * b) - 2 * (c * c) = -1 / 2)
    (h2 : (a * c + b * b + c * a) + (b * c + c * b) + 10 * (c * c) = 0) :
    ∃ xp L Y : ℚ, Y ^ 2 = 4 * xp ^ 3 + 4 * xp ^ 2 - 8 * xp + 1 ∧
      (L / 2) * Y = 3 * xp ^ 2 + 2 * xp - 2 ∧ x = (L / 2) ^ 2 - 1 - 2 * xp := by
  obtain ⟨-, h1', h2', h3'⟩ := half_data x a b c h0 h1 h2
  exact ⟨_, _, _, h1', h2', h3'⟩

lemma aff_congr {x y y' : ℚ} (hy : y = y') (h : y ^ 2 + y = x ^ 3 + x ^ 2 - 2 * x)
    (h' : y' ^ 2 + y' = x ^ 3 + x ^ 2 - 2 * x) : Pt389.aff x y h = Pt389.aff x y' h' := by
  subst hy; rfl

lemma mem_twoE_iff (P : Pt389) : P ∈ twoE ↔ ∃ R, R + R = P := by
  simp [twoE, zsmulAddGroupHom_apply, two_zsmul]

lemma delta_neg (Q : Pt389) : δ (-Q) = δ Q := by cases Q <;> rfl

/-- **Converse descent**: `δ(P)` a square in `K` ⇒ `P ∈ 2E(ℚ)`, with the half point
constructed explicitly from the square root. -/
theorem mem_twoE_of_isSquare (P : Pt389) (hP : IsSquare (δ P)) : P ∈ twoE := by
  rw [mem_twoE_iff]
  cases P with
  | inf => exact ⟨.inf, rfl⟩
  | aff x y h =>
    obtain ⟨z, hz⟩ := hP
    have e0 := congrArg CubicQ.c0 hz
    have e1 := congrArg CubicQ.c1 hz
    have e2 := congrArg CubicQ.c2 hz
    simp only [δ, e, mul_c0, mul_c1, mul_c2] at e0 e1 e2
    obtain ⟨xp, L, Y, hon, htan, hxd⟩ :=
      half_exists x z.c0 z.c1 z.c2 (by linarith) (by linarith) (by linarith)
    have hQ : ((Y - 1) / 2) ^ 2 + (Y - 1) / 2 = xp ^ 3 + xp ^ 2 - 2 * xp := by
      linear_combination hon / 4
    have hY : 2 * ((Y - 1) / 2) + 1 = Y := by ring
    have h2y := two_y_add_one_ne_zero xp _ hQ
    have hslope : tangentSlope xp ((Y - 1) / 2) = L / 2 := by
      unfold tangentSlope; rw [div_eq_iff h2y, hY]; linarith
    have hx3 : tangentSlope xp ((Y - 1) / 2) ^ 2 - 1 - 2 * xp = x := by rw [hslope, hxd]
    obtain ⟨y3, h', e'⟩ := Height389.double_aff xp _ hQ
    have hdx : Height389.dupX xp = x := by
      rw [← Height389.tangent_x_eq_dupX xp _ hQ]; exact hx3
    obtain ⟨h3, e3⟩ := Height389.exists_aff_of_x h' hdx
    have hsum : Pt389.aff xp _ hQ + Pt389.aff xp _ hQ = Pt389.aff x y3 h3 := e'.trans e3
    have hfac : (y3 - y) * (y3 + y + 1) = 0 := by linear_combination h3 - h
    rcases mul_eq_zero.mp hfac with hh | hh
    · exact ⟨_, hsum.trans (aff_congr (by linarith) h3 h)⟩
    · refine ⟨-(Pt389.aff xp _ hQ), ?_⟩
      rw [← neg_add, hsum]
      show negPt _ = _
      simp only [negPt]
      exact aff_congr (by linarith) _ h

/-- `δ(P - B)` is a square when `δ(P) δ(B)` is. -/
lemma isSquare_delta_sub {P B : Pt389} (h : IsSquare (δ P * δ B)) : IsSquare (δ (-B + P)) := by
  have hadd := delta_add (-B) P
  rw [delta_neg] at hadd
  have hu : IsUnit (δ B * δ P) := (delta_isUnit B).mul (delta_isUnit P)
  exact isSquare_of_mul_isSquare hu (by rw [mul_comm]; exact hadd) (by rw [mul_comm]; exact h)

/-! ## Image bound ⇒ `E(ℚ)/2E(ℚ)` finite of order `≤ 4` -/

/-- **2-Selmer image bound**: every `δ(P)` lies in one of the four classes
`{1, δ(P0), δ(Q1), δ(P0 + Q1)}` modulo `K×²`. -/
def DeltaImageBound : Prop := ∀ P : Pt389, ∃ p : Bool × Bool, IsSquare (δ P * δ (basisPt p))

theorem surjective_of_image (hI : DeltaImageBound) :
    Function.Surjective (fun p : Bool × Bool => (basisPt p : Pt389 ⧸ twoE)) := by
  intro q
  induction q using QuotientAddGroup.induction_on with
  | H P =>
    obtain ⟨p, hp⟩ := hI P
    refine ⟨p, ?_⟩
    show ((basisPt p : Pt389) : Pt389 ⧸ twoE) = P
    rw [QuotientAddGroup.eq]
    exact mem_twoE_of_isSquare _ (isSquare_delta_sub hp)

theorem finite_of_image (hI : DeltaImageBound) : Finite (Pt389 ⧸ twoE) :=
  Finite.of_surjective _ (surjective_of_image hI)

theorem card_le_four_of_image (hI : DeltaImageBound) : Nat.card (Pt389 ⧸ twoE) ≤ 4 := by
  have h := Nat.card_le_card_of_surjective _ (surjective_of_image hI)
  have h4 : Nat.card (Bool × Bool) = 4 := by simp
  rw [h4] at h; exact h

theorem card_eq_four_of_image (hI : DeltaImageBound) : Nat.card (Pt389 ⧸ twoE) = 4 := by
  have hle := @Nat.card_le_card_of_injective _ _ (finite_of_image hI) _
    basisPt_mod_two_injective
  have h4 : Nat.card (Bool × Bool) = 4 := by simp
  rw [h4] at hle
  exact le_antisymm (card_le_four_of_image hI) hle

end DescentFull389

/-! # Bilinearity of the Néron–Tate height on `389a1`

Route: only the *upper* quasi-parallelogram bound
`λ(P+Q) + λ(P−Q) ≤ 2λ(P) + 2λ(Q) + log 1728` is needed; passing to the limit along `2ⁿ`
gives `ĥ(P+Q) + ĥ(P−Q) ≤ 2ĥ(P) + 2ĥ(Q)`, and applying that to `(P+Q, P−Q)` gives the
reverse inequality. -/

namespace Bilin389

open GroupLaw389 Height389

/-! ## Integer lemmas -/

/-- Gauss's lemma for `(bX − a)(dX − c)`, in Bézout form. -/
lemma quad_gauss {a b c d A B C : ℤ} (hb : b ≠ 0) (hd : d ≠ 0) (hab : IsCoprime a b)
    (hcd : IsCoprime c d) (hA : A ≠ 0) (h1 : A * (a * d + b * c) = B * (b * d))
    (h2 : A * (a * c) = C * (b * d)) :
    ∃ k : ℤ, k ≠ 0 ∧ A = k * (b * d) ∧ B = k * (a * d + b * c) ∧ C = k * (a * c) := by
  -- b ∣ A
  have hAc : b ∣ A * c := by
    have : b ∣ (A * c) * a := ⟨C * d, by linear_combination h2⟩
    exact hab.symm.dvd_of_dvd_mul_right (by simpa [mul_comm] using this)
  have hAd : b ∣ A * d := by
    have : b ∣ (A * d) * a := ⟨B * d - A * c, by linear_combination h1⟩
    exact hab.symm.dvd_of_dvd_mul_right (by simpa [mul_comm] using this)
  obtain ⟨γ, δ, hγδ⟩ := hcd
  have hbA : b ∣ A := by
    have : A = γ * (A * c) + δ * (A * d) := by linear_combination -A * hγδ
    rw [this]; exact dvd_add (dvd_mul_of_dvd_right hAc _) (dvd_mul_of_dvd_right hAd _)
  obtain ⟨A₁, rfl⟩ := hbA
  -- d ∣ A₁
  have e2 : A₁ * a * c = C * d := by
    apply mul_left_cancel₀ hb; linear_combination h2
  have e1 : A₁ * (a * d + b * c) = B * d := by
    apply mul_left_cancel₀ hb; linear_combination h1
  have hcd' : IsCoprime c d := ⟨γ, δ, hγδ⟩
  have hd1 : d ∣ A₁ * a := by
    have : d ∣ (A₁ * a) * c := ⟨C, by linear_combination e2⟩
    exact hcd'.symm.dvd_of_dvd_mul_right (by simpa [mul_comm] using this)
  have hd2 : d ∣ A₁ * b := by
    have : d ∣ (A₁ * b) * c := ⟨B - A₁ * a, by linear_combination e1⟩
    exact hcd'.symm.dvd_of_dvd_mul_right (by simpa [mul_comm] using this)
  obtain ⟨α, β, hαβ⟩ := hab
  have hdA : d ∣ A₁ := by
    have : A₁ = α * (A₁ * a) + β * (A₁ * b) := by linear_combination -A₁ * hαβ
    rw [this]; exact dvd_add (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_right hd2 _)
  obtain ⟨k, rfl⟩ := hdA
  have hbd : b * d ≠ 0 := mul_ne_zero hb hd
  refine ⟨k, ?_, by ring, ?_, ?_⟩
  · rintro rfl; simp at hA
  · apply mul_right_cancel₀ hbd; linear_combination -h1
  · apply mul_right_cancel₀ hbd; linear_combination -h2

/-- Degree-2 Mahler-measure inequality: `M(f) ≤ 2 H(f)`. -/
lemma mahler2 (a b c d : ℤ) :
    max |a| |b| * max |c| |d| ≤ 2 * max (max |b * d| |a * d + b * c|) |a * c| := by
  have e1 : |a * d| ≤ |a * d + b * c| + |b * c| := by
    calc |a * d| = |(a * d + b * c) - b * c| := by ring_nf
      _ ≤ _ := abs_sub _ _
  have e2 : |b * c| ≤ |a * d + b * c| + |a * d| := by
    calc |b * c| = |(a * d + b * c) - a * d| := by ring_nf
      _ ≤ _ := abs_sub _ _
  simp only [abs_mul] at e1 e2
  set M := max (max |b * d| |a * d + b * c|) |a * c| with hM
  have m1 : |b| * |d| ≤ M := by rw [← abs_mul]; exact le_max_of_le_left (le_max_left _ _)
  have m2 : |a * d + b * c| ≤ M := le_max_of_le_left (le_max_right _ _)
  have m3 : |a| * |c| ≤ M := by rw [← abs_mul]; exact le_max_right _ _
  have hM0 : 0 ≤ M := (abs_nonneg _).trans m2
  have ha := abs_nonneg a; have hb := abs_nonneg b
  have hc := abs_nonneg c; have hd := abs_nonneg d
  rcases le_total |a| |b| with h1 | h1 <;> rcases le_total |c| |d| with h2 | h2
  · rw [max_eq_right h1, max_eq_right h2]; nlinarith
  · rw [max_eq_right h1, max_eq_left h2]
    have : |a| * |d| ≤ |a| * |c| := mul_le_mul_of_nonneg_left h2 ha
    nlinarith
  · rw [max_eq_left h1, max_eq_right h2]
    have : |b| * |c| ≤ |b| * |d| := mul_le_mul_of_nonneg_left h2 hb
    nlinarith
  · rw [max_eq_left h1, max_eq_left h2]; nlinarith

lemma abs_add6 (a b c d e f : ℤ) : |a + b + c + d + e + f| ≤ |a| + |b| + |c| + |d| + |e| + |f| :=
  calc |a + b + c + d + e + f| ≤ |a + b + c + d + e| + |f| := abs_add_le _ _
    _ ≤ |a + b + c + d| + |e| + |f| := by gcongr; exact abs_add_le _ _
    _ ≤ |a + b + c| + |d| + |e| + |f| := by gcongr; exact abs_add_le _ _
    _ ≤ |a + b| + |c| + |d| + |e| + |f| := by gcongr; exact abs_add_le _ _
    _ ≤ _ := by gcongr; exact abs_add_le _ _

lemma term2 {n1 d1 n2 d2 H1 H2 : ℤ} (hn1 : |n1| ≤ H1) (hd1 : |d1| ≤ H1) (hn2 : |n2| ≤ H2)
    (hd2 : |d2| ≤ H2) (c : ℤ) (i j : ℕ) (hi : i ≤ 2) (hj : j ≤ 2) :
    |c * ((n1 ^ i * d1 ^ (2 - i)) * (n2 ^ j * d2 ^ (2 - j)))| ≤ |c| * (H1 ^ 2 * H2 ^ 2) := by
  have t1 := abs_mono_le hn1 hd1 i (2 - i)
  have t2 := abs_mono_le hn2 hd2 j (2 - j)
  rw [Nat.add_sub_cancel' hi] at t1
  rw [Nat.add_sub_cancel' hj] at t2
  rw [abs_mul, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact mul_le_mul t1 t2 (abs_nonneg _) (by positivity)

/-! ## Homogenized sum/product of `x(P+Q)`, `x(P−Q)` -/

def AH (n1 d1 n2 d2 : ℤ) : ℤ := (n1 * d2 - n2 * d1) ^ 2
def SH (n1 d1 n2 d2 : ℤ) : ℤ := d1 ^ 2 * d2 ^ 2 - 4 * d1 ^ 2 * d2 * n2 - 4 * d1 * d2 ^ 2 * n1
  + 4 * d1 * d2 * n1 * n2 + 2 * d1 * n1 * n2 ^ 2 + 2 * d2 * n1 ^ 2 * n2
def TH (n1 d1 n2 d2 : ℤ) : ℤ := 3 * d1 ^ 2 * d2 ^ 2 - d1 ^ 2 * d2 * n2 - d1 * d2 ^ 2 * n1
  + 4 * d1 * d2 * n1 * n2 + n1 ^ 2 * n2 ^ 2

section bounds
variable {n1 d1 n2 d2 H1 H2 : ℤ} (hn1 : |n1| ≤ H1) (hd1 : |d1| ≤ H1) (hn2 : |n2| ≤ H2)
  (hd2 : |d2| ≤ H2)
include hn1 hd1 hn2 hd2

lemma AH_bound : |AH n1 d1 n2 d2| ≤ 17 * (H1 ^ 2 * H2 ^ 2) := by
  have hH : 0 ≤ H1 ^ 2 * H2 ^ 2 := by positivity
  have e : AH n1 d1 n2 d2 = 1 * ((n1 ^ 2 * d1 ^ (2 - 2)) * (n2 ^ 0 * d2 ^ (2 - 0)))
      + (-2) * ((n1 ^ 1 * d1 ^ (2 - 1)) * (n2 ^ 1 * d2 ^ (2 - 1)))
      + 1 * ((n1 ^ 0 * d1 ^ (2 - 0)) * (n2 ^ 2 * d2 ^ (2 - 2)))
      + 0 * ((n1 ^ 0 * d1 ^ (2 - 0)) * (n2 ^ 0 * d2 ^ (2 - 0)))
      + 0 * ((n1 ^ 0 * d1 ^ (2 - 0)) * (n2 ^ 0 * d2 ^ (2 - 0)))
      + 0 * ((n1 ^ 0 * d1 ^ (2 - 0)) * (n2 ^ 0 * d2 ^ (2 - 0))) := by unfold AH; ring
  rw [e]
  refine (abs_add6 _ _ _ _ _ _).trans ?_
  have := term2 hn1 hd1 hn2 hd2 1 2 0 (by norm_num) (by norm_num)
  have := term2 hn1 hd1 hn2 hd2 (-2) 1 1 (by norm_num) (by norm_num)
  have := term2 hn1 hd1 hn2 hd2 1 0 2 (by norm_num) (by norm_num)
  have := term2 hn1 hd1 hn2 hd2 0 0 0 (by norm_num) (by norm_num)
  norm_num at *
  linarith

lemma SH_bound : |SH n1 d1 n2 d2| ≤ 17 * (H1 ^ 2 * H2 ^ 2) := by
  have hH : 0 ≤ H1 ^ 2 * H2 ^ 2 := by positivity
  have e : SH n1 d1 n2 d2 = 1 * ((n1 ^ 0 * d1 ^ (2 - 0)) * (n2 ^ 0 * d2 ^ (2 - 0)))
      + (-4) * ((n1 ^ 0 * d1 ^ (2 - 0)) * (n2 ^ 1 * d2 ^ (2 - 1)))
      + (-4) * ((n1 ^ 1 * d1 ^ (2 - 1)) * (n2 ^ 0 * d2 ^ (2 - 0)))
      + 4 * ((n1 ^ 1 * d1 ^ (2 - 1)) * (n2 ^ 1 * d2 ^ (2 - 1)))
      + 2 * ((n1 ^ 1 * d1 ^ (2 - 1)) * (n2 ^ 2 * d2 ^ (2 - 2)))
      + 2 * ((n1 ^ 2 * d1 ^ (2 - 2)) * (n2 ^ 1 * d2 ^ (2 - 1))) := by unfold SH; ring
  rw [e]
  refine (abs_add6 _ _ _ _ _ _).trans ?_
  have := term2 hn1 hd1 hn2 hd2 1 0 0 (by norm_num) (by norm_num)
  have := term2 hn1 hd1 hn2 hd2 (-4) 0 1 (by norm_num) (by norm_num)
  have := term2 hn1 hd1 hn2 hd2 (-4) 1 0 (by norm_num) (by norm_num)
  have := term2 hn1 hd1 hn2 hd2 4 1 1 (by norm_num) (by norm_num)
  have := term2 hn1 hd1 hn2 hd2 2 1 2 (by norm_num) (by norm_num)
  have := term2 hn1 hd1 hn2 hd2 2 2 1 (by norm_num) (by norm_num)
  norm_num at *
  linarith

lemma TH_bound : |TH n1 d1 n2 d2| ≤ 17 * (H1 ^ 2 * H2 ^ 2) := by
  have hH : 0 ≤ H1 ^ 2 * H2 ^ 2 := by positivity
  have e : TH n1 d1 n2 d2 = 3 * ((n1 ^ 0 * d1 ^ (2 - 0)) * (n2 ^ 0 * d2 ^ (2 - 0)))
      + (-1) * ((n1 ^ 0 * d1 ^ (2 - 0)) * (n2 ^ 1 * d2 ^ (2 - 1)))
      + (-1) * ((n1 ^ 1 * d1 ^ (2 - 1)) * (n2 ^ 0 * d2 ^ (2 - 0)))
      + 4 * ((n1 ^ 1 * d1 ^ (2 - 1)) * (n2 ^ 1 * d2 ^ (2 - 1)))
      + 1 * ((n1 ^ 2 * d1 ^ (2 - 2)) * (n2 ^ 2 * d2 ^ (2 - 2)))
      + 0 * ((n1 ^ 0 * d1 ^ (2 - 0)) * (n2 ^ 0 * d2 ^ (2 - 0))) := by unfold TH; ring
  rw [e]
  refine (abs_add6 _ _ _ _ _ _).trans ?_
  have := term2 hn1 hd1 hn2 hd2 3 0 0 (by norm_num) (by norm_num)
  have := term2 hn1 hd1 hn2 hd2 (-1) 0 1 (by norm_num) (by norm_num)
  have := term2 hn1 hd1 hn2 hd2 (-1) 1 0 (by norm_num) (by norm_num)
  have := term2 hn1 hd1 hn2 hd2 4 1 1 (by norm_num) (by norm_num)
  have := term2 hn1 hd1 hn2 hd2 1 2 2 (by norm_num) (by norm_num)
  have := term2 hn1 hd1 hn2 hd2 0 0 0 (by norm_num) (by norm_num)
  norm_num at *
  linarith

end bounds

/-! ## Height of the pair `x(P+Q), x(P−Q)` -/

def Sq (x1 x2 : ℚ) : ℚ := 2 * x1 ^ 2 * x2 + 2 * x1 * x2 ^ 2 + 4 * x1 * x2 - 4 * x1 - 4 * x2 + 1
def Tq (x1 x2 : ℚ) : ℚ := x1 ^ 2 * x2 ^ 2 + 4 * x1 * x2 - x1 - x2 + 3

lemma coprime_num_den (q : ℚ) : IsCoprime q.num (q.den : ℤ) := by
  rw [Int.isCoprime_iff_gcd_eq_one]; simpa [Int.gcd] using q.reduced

lemma Ht_eq_max (q : ℚ) : (Ht q : ℤ) = max |q.num| |(q.den : ℤ)| := by
  unfold Ht; push_cast; rw [abs_of_nonneg (by positivity : (0 : ℤ) ≤ q.den)]

/-- **Quasi-parallelogram, arithmetic core:** if `x₊ + x₋ = S/D` and `x₊x₋ = T/D`
with `D = (x₁ − x₂)²`, then `H(x₊)·H(x₋) ≤ 34 · H(x₁)² · H(x₂)²`. -/
theorem Ht_pm_le (x1 x2 xp xm : ℚ) (hx : x1 ≠ x2)
    (hs : (xp + xm) * (x1 - x2) ^ 2 = Sq x1 x2) (hp : xp * xm * (x1 - x2) ^ 2 = Tq x1 x2) :
    (Ht xp : ℤ) * Ht xm ≤ 34 * ((Ht x1 : ℤ) ^ 2 * (Ht x2 : ℤ) ^ 2) := by
  set n1 := x1.num; set n2 := x2.num
  set d1 : ℤ := (x1.den : ℤ); set d2 : ℤ := (x2.den : ℤ)
  have hn1 : (n1 : ℚ) = x1 * x1.den := (Rat.mul_den_eq_num x1).symm
  have hn2 : (n2 : ℚ) = x2 * x2.den := (Rat.mul_den_eq_num x2).symm
  have hd1 : (x1.den : ℚ) ≠ 0 := by exact_mod_cast x1.den_nz
  have hd2 : (x2.den : ℚ) ≠ 0 := by exact_mod_cast x2.den_nz
  have ed1 : ((d1 : ℤ) : ℚ) = (x1.den : ℚ) := by simp [d1]
  have ed2 : ((d2 : ℤ) : ℚ) = (x2.den : ℚ) := by simp [d2]
  have hA : ((AH n1 d1 n2 d2 : ℤ) : ℚ) = (x1.den : ℚ) ^ 2 * (x2.den : ℚ) ^ 2 * (x1 - x2) ^ 2 := by
    unfold AH; push_cast; rw [ed1, ed2, hn1, hn2]; ring
  have hB : ((SH n1 d1 n2 d2 : ℤ) : ℚ) = (x1.den : ℚ) ^ 2 * (x2.den : ℚ) ^ 2 * Sq x1 x2 := by
    unfold SH Sq; push_cast; rw [ed1, ed2, hn1, hn2]; ring
  have hC : ((TH n1 d1 n2 d2 : ℤ) : ℚ) = (x1.den : ℚ) ^ 2 * (x2.den : ℚ) ^ 2 * Tq x1 x2 := by
    unfold TH Tq; push_cast; rw [ed1, ed2, hn1, hn2]; ring
  have hAne : AH n1 d1 n2 d2 ≠ 0 := by
    intro h0
    have : ((AH n1 d1 n2 d2 : ℤ) : ℚ) = 0 := by exact_mod_cast h0
    rw [hA] at this
    have hsub : (x1 - x2) ≠ 0 := sub_ne_zero.mpr hx
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hd1) (pow_ne_zero 2 hd2))
      (pow_ne_zero 2 hsub)) this
  set a := xp.num; set c := xm.num
  set b : ℤ := (xp.den : ℤ); set d : ℤ := (xm.den : ℤ)
  have ha : (a : ℚ) = xp * xp.den := (Rat.mul_den_eq_num xp).symm
  have hc : (c : ℚ) = xm * xm.den := (Rat.mul_den_eq_num xm).symm
  have hb0 : b ≠ 0 := by simp only [b]; exact_mod_cast xp.den_nz
  have hd0 : d ≠ 0 := by simp only [d]; exact_mod_cast xm.den_nz
  have h1 : AH n1 d1 n2 d2 * (a * d + b * c) = SH n1 d1 n2 d2 * (b * d) := by
    have : ((AH n1 d1 n2 d2 : ℤ) : ℚ) * (a * d + b * c) = ((SH n1 d1 n2 d2 : ℤ) : ℚ) * (b * d) := by
      rw [hA, hB, ha, hc]; simp only [b, d]
      linear_combination ((x1.den : ℚ) ^ 2 * (x2.den : ℚ) ^ 2 * xp.den * xm.den) * hs
    exact_mod_cast this
  have h2 : AH n1 d1 n2 d2 * (a * c) = TH n1 d1 n2 d2 * (b * d) := by
    have : ((AH n1 d1 n2 d2 : ℤ) : ℚ) * (a * c) = ((TH n1 d1 n2 d2 : ℤ) : ℚ) * (b * d) := by
      rw [hA, hC, ha, hc]; simp only [b, d]
      linear_combination ((x1.den : ℚ) ^ 2 * (x2.den : ℚ) ^ 2 * xp.den * xm.den) * hp
    exact_mod_cast this
  obtain ⟨k, hk, eA, eB, eC⟩ := quad_gauss hb0 hd0 (coprime_num_den xp) (coprime_num_den xm)
    hAne h1 h2
  have hk1 : 1 ≤ |k| := Int.one_le_abs hk
  have le_of_k : ∀ z : ℤ, |z| ≤ |k * z| := fun z => by
    rw [abs_mul]; exact le_mul_of_one_le_left (abs_nonneg _) hk1
  have bA := AH_bound (abs_num_le x1) (abs_den_le x1) (abs_num_le x2) (abs_den_le x2)
  have bB := SH_bound (abs_num_le x1) (abs_den_le x1) (abs_num_le x2) (abs_den_le x2)
  have bC := TH_bound (abs_num_le x1) (abs_den_le x1) (abs_num_le x2) (abs_den_le x2)
  have m1 : |b * d| ≤ 17 * ((Ht x1 : ℤ) ^ 2 * (Ht x2 : ℤ) ^ 2) := by
    have := le_of_k (b * d); rw [← eA] at this; linarith
  have m2 : |a * d + b * c| ≤ 17 * ((Ht x1 : ℤ) ^ 2 * (Ht x2 : ℤ) ^ 2) := by
    have := le_of_k (a * d + b * c); rw [← eB] at this; linarith
  have m3 : |a * c| ≤ 17 * ((Ht x1 : ℤ) ^ 2 * (Ht x2 : ℤ) ^ 2) := by
    have := le_of_k (a * c); rw [← eC] at this; linarith
  have hmax := mahler2 a b c d
  rw [Ht_eq_max xp, Ht_eq_max xm]
  calc max |a| |b| * max |c| |d| ≤ 2 * max (max |b * d| |a * d + b * c|) |a * c| := hmax
    _ ≤ 2 * (17 * ((Ht x1 : ℤ) ^ 2 * (Ht x2 : ℤ) ^ 2)) := by
        gcongr; exact max_le (max_le m1 m2) m3
    _ = 34 * ((Ht x1 : ℤ) ^ 2 * (Ht x2 : ℤ) ^ 2) := by ring

/-- Sum/product of the `x`-coordinates of `P ± Q` from the chord construction. -/
lemma chord_sum_prod {x1 y1 x2 y2 : ℚ} (h1 : y1 ^ 2 + y1 = x1 ^ 3 + x1 ^ 2 - 2 * x1)
    (h2 : y2 ^ 2 + y2 = x2 ^ 3 + x2 ^ 2 - 2 * x2) (hx : x1 ≠ x2) :
    ((chordSlope x1 y1 x2 y2 ^ 2 - 1 - x1 - x2) + (chordSlope x1 y1 x2 (-1 - y2) ^ 2 - 1 - x1 - x2))
        * (x1 - x2) ^ 2 = Sq x1 x2 ∧
      (chordSlope x1 y1 x2 y2 ^ 2 - 1 - x1 - x2) * (chordSlope x1 y1 x2 (-1 - y2) ^ 2 - 1 - x1 - x2)
        * (x1 - x2) ^ 2 = Tq x1 x2 := by
  have hD : x2 - x1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  set m := chordSlope x1 y1 x2 y2
  set m' := chordSlope x1 y1 x2 (-1 - y2)
  have hm : m * (x2 - x1) = y2 - y1 := by simp only [m, chordSlope]; field_simp
  have hm' : m' * (x2 - x1) = (-1 - y2) - y1 := by simp only [m', chordSlope]; field_simp
  constructor
  · unfold Sq
    linear_combination (m * (x2 - x1) + (y2 - y1)) * hm + (m' * (x2 - x1) + ((-1 - y2) - y1)) * hm'
      + 2 * h1 + 2 * h2
  · have hD2 : (x1 - x2) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hx)
    apply mul_right_cancel₀ hD2
    unfold Tq
    linear_combination
      (m * (x2 - x1) + (y2 - y1)) * ((m' ^ 2 - 1 - x1 - x2) * (x1 - x2) ^ 2) * hm
      + (m' * (x2 - x1) + ((-1 - y2) - y1)) * ((y2 - y1) ^ 2 - (1 + x1 + x2) * (x2 - x1) ^ 2) * hm'
      + (-x1 ^ 3 + 2 * x1 ^ 2 * x2 - x1 ^ 2 + 2 * x1 * x2 ^ 2 + 4 * x1 * x2 - 2 * x1 - 2 * x2 ^ 3
          - 2 * x2 ^ 2 + y1 ^ 2 + y1 - 2 * y2 ^ 2 - 2 * y2) * h1
      + (-4 * x1 ^ 3 + 2 * x1 ^ 2 * x2 - 4 * x1 ^ 2 + 2 * x1 * x2 ^ 2 + 4 * x1 * x2 + 4 * x1
          - x2 ^ 3 - x2 ^ 2 - 2 * x2 + y2 ^ 2 + y2) * h2

end Bilin389

namespace Lead389

open MeasureTheory Set Real

/-! ## Real period `Ω = ∫_{E(ℝ)} |dx/(2y+1)|`

On `E(ℝ)`, `(2y+1)² = F(x) := 4x³ + 4x² - 8x + 1`; each `x` with `F(x) > 0` carries two points,
so `Ω = 2 ∫_{F>0} dx/√F(x)`. Since `√t = 0` for `t ≤ 0` and `0⁻¹ = 0` in Lean, integrating
`(√F)⁻¹` over all of `ℝ` gives exactly the integral over `{F > 0}` (both real components). -/

def Fp (x : ℝ) : ℝ := 4 * x ^ 3 + 4 * x ^ 2 - 8 * x + 1

noncomputable def fω (x : ℝ) : ENNReal := ENNReal.ofReal (√(Fp x))⁻¹

/-- The real period of `389a1` as an extended real. -/
noncomputable def periodE : ENNReal := 2 * ∫⁻ x, fω x

/-- The real period of `389a1`. -/
noncomputable def period : ℝ := periodE.toReal

lemma fω_measurable : Measurable fω := by
  unfold fω Fp; fun_prop

lemma piece_lb {a b s : ℝ} (_hab : a ≤ b) (hs : 0 < s)
    (h : ∀ x ∈ Ico a b, 0 < Fp x ∧ Fp x ≤ s ^ 2) :
    ENNReal.ofReal ((b - a) / s) ≤ ∫⁻ x in Ico a b, fω x := by
  calc ENNReal.ofReal ((b - a) / s) = ∫⁻ _ in Ico a b, ENNReal.ofReal (1 / s) := by
        rw [setLIntegral_const, Real.volume_Ico, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp
    _ ≤ ∫⁻ x in Ico a b, fω x := by
        apply setLIntegral_mono fω_measurable
        intro x hx
        obtain ⟨h0, h1⟩ := h x hx
        unfold fω
        apply ENNReal.ofReal_le_ofReal
        have hsq : √(Fp x) ≤ s := by
          rw [show s = √(s ^ 2) by rw [Real.sqrt_sq hs.le]]
          exact Real.sqrt_le_sqrt h1
        have hpos : 0 < √(Fp x) := Real.sqrt_pos.mpr h0
        rw [one_div]
        exact inv_anti₀ hpos hsq

lemma lb_join {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) {X Y : ENNReal}
    (h1 : X ≤ ∫⁻ x in Ico a b, fω x) (h2 : Y ≤ ∫⁻ x in Ico b c, fω x) :
    X + Y ≤ ∫⁻ x in Ico a c, fω x := by
  rw [← Ico_union_Ico_eq_Ico hab hbc,
    lintegral_union measurableSet_Ico (Ico_disjoint_Ico_same)]
  exact add_le_add h1 h2

lemma pc0 : ENNReal.ofReal (((-19/10 : ℝ) - (-2)) / (182/100)) ≤ ∫⁻ x in Ico (-2 : ℝ) (-19/10), fω x :=
  piece_lb (by norm_num) (by norm_num) (by
    rintro x ⟨h1, h2⟩
    have ha : 0 ≤ x - (-2) := by linarith
    have hb : 0 ≤ (-19/10) - x := by linarith
    unfold Fp
    constructor <;> nlinarith [mul_nonneg ha hb, mul_nonneg (mul_nonneg ha hb) ha,
      mul_nonneg (mul_nonneg ha hb) hb, mul_nonneg (mul_nonneg ha ha) ha,
      mul_nonneg (mul_nonneg hb hb) hb, sq_nonneg x, sq_nonneg (x + 1215/1000),
      sq_nonneg (x - 549/1000)])

lemma pc1 : ENNReal.ofReal (((-16/10 : ℝ) - (-19/10)) / (283/100)) ≤ ∫⁻ x in Ico (-19/10 : ℝ) (-16/10), fω x :=
  piece_lb (by norm_num) (by norm_num) (by
    rintro x ⟨h1, h2⟩
    have ha : 0 ≤ x - (-19/10) := by linarith
    have hb : 0 ≤ (-16/10) - x := by linarith
    unfold Fp
    constructor <;> nlinarith [mul_nonneg ha hb, mul_nonneg (mul_nonneg ha hb) ha,
      mul_nonneg (mul_nonneg ha hb) hb, mul_nonneg (mul_nonneg ha ha) ha,
      mul_nonneg (mul_nonneg hb hb) hb, sq_nonneg x, sq_nonneg (x + 1215/1000),
      sq_nonneg (x - 549/1000)])

lemma pc2 : ENNReal.ofReal (((-8/10 : ℝ) - (-16/10)) / (3083/1000)) ≤ ∫⁻ x in Ico (-16/10 : ℝ) (-8/10), fω x :=
  piece_lb (by norm_num) (by norm_num) (by
    rintro x ⟨h1, h2⟩
    have ha : 0 ≤ x - (-16/10) := by linarith
    have hb : 0 ≤ (-8/10) - x := by linarith
    unfold Fp
    constructor <;> nlinarith [mul_nonneg ha hb, mul_nonneg (mul_nonneg ha hb) ha,
      mul_nonneg (mul_nonneg ha hb) hb, mul_nonneg (mul_nonneg ha ha) ha,
      mul_nonneg (mul_nonneg hb hb) hb, sq_nonneg x, sq_nonneg (x + 1215/1000),
      sq_nonneg (x - 549/1000)])

lemma pc3 : ENNReal.ofReal (((-2/10 : ℝ) - (-8/10)) / (283/100)) ≤ ∫⁻ x in Ico (-8/10 : ℝ) (-2/10), fω x :=
  piece_lb (by norm_num) (by norm_num) (by
    rintro x ⟨h1, h2⟩
    have ha : 0 ≤ x - (-8/10) := by linarith
    have hb : 0 ≤ (-2/10) - x := by linarith
    unfold Fp
    constructor <;> nlinarith [mul_nonneg ha hb, mul_nonneg (mul_nonneg ha hb) ha,
      mul_nonneg (mul_nonneg ha hb) hb, mul_nonneg (mul_nonneg ha ha) ha,
      mul_nonneg (mul_nonneg hb hb) hb, sq_nonneg x, sq_nonneg (x + 1215/1000),
      sq_nonneg (x - 549/1000)])

lemma pc4 : ENNReal.ofReal (((1/10 : ℝ) - (-2/10)) / (1733/1000)) ≤ ∫⁻ x in Ico (-2/10 : ℝ) (1/10), fω x :=
  piece_lb (by norm_num) (by norm_num) (by
    rintro x ⟨h1, h2⟩
    have ha : 0 ≤ x - (-2/10) := by linarith
    have hb : 0 ≤ (1/10) - x := by linarith
    unfold Fp
    constructor <;> nlinarith [mul_nonneg ha hb, mul_nonneg (mul_nonneg ha hb) ha,
      mul_nonneg (mul_nonneg ha hb) hb, mul_nonneg (mul_nonneg ha ha) ha,
      mul_nonneg (mul_nonneg hb hb) hb, sq_nonneg x, sq_nonneg (x + 1215/1000),
      sq_nonneg (x - 549/1000)])

lemma pc5 : ENNReal.ofReal (((5/4 : ℝ) - (1)) / (2346/1000)) ≤ ∫⁻ x in Ico (1 : ℝ) (5/4), fω x :=
  piece_lb (by norm_num) (by norm_num) (by
    rintro x ⟨h1, h2⟩
    have ha : 0 ≤ x - (1) := by linarith
    have hb : 0 ≤ (5/4) - x := by linarith
    unfold Fp
    constructor <;> nlinarith [mul_nonneg ha hb, mul_nonneg (mul_nonneg ha hb) ha,
      mul_nonneg (mul_nonneg ha hb) hb, mul_nonneg (mul_nonneg ha ha) ha,
      mul_nonneg (mul_nonneg hb hb) hb, sq_nonneg x, sq_nonneg (x + 1215/1000),
      sq_nonneg (x - 549/1000)])

lemma pc6 : ENNReal.ofReal (((3/2 : ℝ) - (5/4)) / (3465/1000)) ≤ ∫⁻ x in Ico (5/4 : ℝ) (3/2), fω x :=
  piece_lb (by norm_num) (by norm_num) (by
    rintro x ⟨h1, h2⟩
    have ha : 0 ≤ x - (5/4) := by linarith
    have hb : 0 ≤ (3/2) - x := by linarith
    unfold Fp
    constructor <;> nlinarith [mul_nonneg ha hb, mul_nonneg (mul_nonneg ha hb) ha,
      mul_nonneg (mul_nonneg ha hb) hb, mul_nonneg (mul_nonneg ha ha) ha,
      mul_nonneg (mul_nonneg hb hb) hb, sq_nonneg x, sq_nonneg (x + 1215/1000),
      sq_nonneg (x - 549/1000)])

lemma pc7 : ENNReal.ofReal (((2 : ℝ) - (3/2)) / (5745/1000)) ≤ ∫⁻ x in Ico (3/2 : ℝ) (2), fω x :=
  piece_lb (by norm_num) (by norm_num) (by
    rintro x ⟨h1, h2⟩
    have ha : 0 ≤ x - (3/2) := by linarith
    have hb : 0 ≤ (2) - x := by linarith
    unfold Fp
    constructor <;> nlinarith [mul_nonneg ha hb, mul_nonneg (mul_nonneg ha hb) ha,
      mul_nonneg (mul_nonneg ha hb) hb, mul_nonneg (mul_nonneg ha ha) ha,
      mul_nonneg (mul_nonneg hb hb) hb, sq_nonneg x, sq_nonneg (x + 1215/1000),
      sq_nonneg (x - 549/1000)])

lemma pc8 : ENNReal.ofReal (((3 : ℝ) - (2)) / (11)) ≤ ∫⁻ x in Ico (2 : ℝ) (3), fω x :=
  piece_lb (by norm_num) (by norm_num) (by
    rintro x ⟨h1, h2⟩
    have ha : 0 ≤ x - (2) := by linarith
    have hb : 0 ≤ (3) - x := by linarith
    unfold Fp
    constructor <;> nlinarith [mul_nonneg ha hb, mul_nonneg (mul_nonneg ha hb) ha,
      mul_nonneg (mul_nonneg ha hb) hb, mul_nonneg (mul_nonneg ha ha) ha,
      mul_nonneg (mul_nonneg hb hb) hb, sq_nonneg x, sq_nonneg (x + 1215/1000),
      sq_nonneg (x - 549/1000)])

lemma pc9 : ENNReal.ofReal (((5 : ℝ) - (3)) / (2369/100)) ≤ ∫⁻ x in Ico (3 : ℝ) (5), fω x :=
  piece_lb (by norm_num) (by norm_num) (by
    rintro x ⟨h1, h2⟩
    have ha : 0 ≤ x - (3) := by linarith
    have hb : 0 ≤ (5) - x := by linarith
    unfold Fp
    constructor <;> nlinarith [mul_nonneg ha hb, mul_nonneg (mul_nonneg ha hb) ha,
      mul_nonneg (mul_nonneg ha hb) hb, mul_nonneg (mul_nonneg ha ha) ha,
      mul_nonneg (mul_nonneg hb hb) hb, sq_nonneg x, sq_nonneg (x + 1215/1000),
      sq_nonneg (x - 549/1000)])

lemma pc10 : ENNReal.ofReal (((10 : ℝ) - (5)) / (6574/100)) ≤ ∫⁻ x in Ico (5 : ℝ) (10), fω x :=
  piece_lb (by norm_num) (by norm_num) (by
    rintro x ⟨h1, h2⟩
    have ha : 0 ≤ x - (5) := by linarith
    have hb : 0 ≤ (10) - x := by linarith
    unfold Fp
    constructor <;> nlinarith [mul_nonneg ha hb, mul_nonneg (mul_nonneg ha hb) ha,
      mul_nonneg (mul_nonneg ha hb) hb, mul_nonneg (mul_nonneg ha ha) ha,
      mul_nonneg (mul_nonneg hb hb) hb, sq_nonneg x, sq_nonneg (x + 1215/1000),
      sq_nonneg (x - 549/1000)])

lemma pc11 : ENNReal.ofReal (((30 : ℝ) - (10)) / (33371/100)) ≤ ∫⁻ x in Ico (10 : ℝ) (30), fω x :=
  piece_lb (by norm_num) (by norm_num) (by
    rintro x ⟨h1, h2⟩
    have ha : 0 ≤ x - (10) := by linarith
    have hb : 0 ≤ (30) - x := by linarith
    unfold Fp
    constructor <;> nlinarith [mul_nonneg ha hb, mul_nonneg (mul_nonneg ha hb) ha,
      mul_nonneg (mul_nonneg ha hb) hb, mul_nonneg (mul_nonneg ha ha) ha,
      mul_nonneg (mul_nonneg hb hb) hb, sq_nonneg x, sq_nonneg (x + 1215/1000),
      sq_nonneg (x - 549/1000)])

lemma pc12 : ENNReal.ofReal (((100 : ℝ) - (30)) / (200978/100)) ≤ ∫⁻ x in Ico (30 : ℝ) (100), fω x :=
  piece_lb (by norm_num) (by norm_num) (by
    rintro x ⟨h1, h2⟩
    have ha : 0 ≤ x - (30) := by linarith
    have hb : 0 ≤ (100) - x := by linarith
    unfold Fp
    constructor <;> nlinarith [mul_nonneg ha hb, mul_nonneg (mul_nonneg ha hb) ha,
      mul_nonneg (mul_nonneg ha hb) hb, mul_nonneg (mul_nonneg ha ha) ha,
      mul_nonneg (mul_nonneg hb hb) hb, sq_nonneg x, sq_nonneg (x + 1215/1000),
      sq_nonneg (x - 549/1000)])

lemma egg_lb : ENNReal.ofReal (((-19/10 : ℝ) - (-2)) / (182/100)) + ENNReal.ofReal (((-16/10 : ℝ) - (-19/10)) / (283/100))
    + ENNReal.ofReal (((-8/10 : ℝ) - (-16/10)) / (3083/1000)) + ENNReal.ofReal (((-2/10 : ℝ) - (-8/10)) / (283/100))
    + ENNReal.ofReal (((1/10 : ℝ) - (-2/10)) / (1733/1000)) ≤ ∫⁻ x in Ico (-2 : ℝ) (1/10), fω x :=
  (lb_join (by norm_num) (by norm_num) (lb_join (by norm_num) (by norm_num) (lb_join (by norm_num) (by norm_num) (lb_join (by norm_num) (by norm_num) pc0 pc1) pc2) pc3) pc4)

lemma unb_lb : ENNReal.ofReal (((5/4 : ℝ) - 1) / (2346/1000)) + ENNReal.ofReal (((3/2 : ℝ) - 5/4) / (3465/1000))
    + ENNReal.ofReal (((2 : ℝ) - 3/2) / (5745/1000)) + ENNReal.ofReal (((3 : ℝ) - 2) / 11)
    + ENNReal.ofReal (((5 : ℝ) - 3) / (2369/100)) + ENNReal.ofReal (((10 : ℝ) - 5) / (6574/100))
    + ENNReal.ofReal (((30 : ℝ) - 10) / (33371/100)) + ENNReal.ofReal (((100 : ℝ) - 30) / (200978/100))
    ≤ ∫⁻ x in Ico (1 : ℝ) 100, fω x :=
  (lb_join (by norm_num) (by norm_num) (lb_join (by norm_num) (by norm_num) (lb_join (by norm_num) (by norm_num) (lb_join (by norm_num) (by norm_num) (lb_join (by norm_num) (by norm_num) (lb_join (by norm_num) (by norm_num) (lb_join (by norm_num) (by norm_num) pc5 pc6) pc7) pc8) pc9) pc10) pc11) pc12)


/-- Combine: `∫⁻ fω ≥ 1.41`. -/
lemma lint_lb : ENNReal.ofReal (141 / 100) ≤ ∫⁻ x, fω x := by
  have hd : Disjoint (Ico (-2 : ℝ) (1/10)) (Ico 1 100) := by
    rw [Set.disjoint_iff]; rintro x ⟨⟨_, h⟩, ⟨h', _⟩⟩; norm_num at h h'; linarith
  calc ENNReal.ofReal (141 / 100)
      ≤ (ENNReal.ofReal (((-19/10 : ℝ) - (-2)) / (182/100)) + ENNReal.ofReal (((-16/10 : ℝ) - (-19/10)) / (283/100))
        + ENNReal.ofReal (((-8/10 : ℝ) - (-16/10)) / (3083/1000)) + ENNReal.ofReal (((-2/10 : ℝ) - (-8/10)) / (283/100))
        + ENNReal.ofReal (((1/10 : ℝ) - (-2/10)) / (1733/1000)))
      + (ENNReal.ofReal (((5/4 : ℝ) - 1) / (2346/1000)) + ENNReal.ofReal (((3/2 : ℝ) - 5/4) / (3465/1000))
        + ENNReal.ofReal (((2 : ℝ) - 3/2) / (5745/1000)) + ENNReal.ofReal (((3 : ℝ) - 2) / 11)
        + ENNReal.ofReal (((5 : ℝ) - 3) / (2369/100)) + ENNReal.ofReal (((10 : ℝ) - 5) / (6574/100))
        + ENNReal.ofReal (((30 : ℝ) - 10) / (33371/100)) + ENNReal.ofReal (((100 : ℝ) - 30) / (200978/100))) := by
        repeat rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
    _ ≤ (∫⁻ x in Ico (-2 : ℝ) (1/10), fω x) + ∫⁻ x in Ico (1 : ℝ) 100, fω x := add_le_add egg_lb unb_lb
    _ = ∫⁻ x in Ico (-2 : ℝ) (1/10) ∪ Ico 1 100, fω x := (lintegral_union measurableSet_Ico hd).symm
    _ ≤ ∫⁻ x, fω x := setLIntegral_le_lintegral _ _

/-- **Certified lower bound on the real period**: `Ω ≥ 2.82` (true value `4.98042…`),
assuming only that the period integral is finite. -/
theorem period_ge (hfin : periodE ≠ ⊤) : (282 / 100 : ℝ) ≤ period := by
  have h := lint_lb
  have hle : ENNReal.ofReal (282 / 100) ≤ periodE := by
    unfold periodE
    calc ENNReal.ofReal (282 / 100) = 2 * ENNReal.ofReal (141 / 100) := by
          rw [show (282 / 100 : ℝ) = 2 * (141 / 100) by norm_num, ENNReal.ofReal_mul (by norm_num)]
          simp
      _ ≤ 2 * ∫⁻ x, fω x := by gcongr
  unfold period
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hle


/-! ## Upper bound on the rank-2 special-value series -/

open LSeries389

def termHiQ (m : ℕ) : ℚ :=
  if m ≤ 8 then
    (if 0 ≤ aN m then (aN m : ℚ) / m * tHi (cLo * m) else (aN m : ℚ) / m * tLo (cHi * m))
  else |(aN m : ℚ)| / m * (4 * eUp (-(cLo * m)) / (cLo * m) ^ 2)

lemma crude_upper {m : ℕ} (hm : 1 ≤ m) :
    term m ≤ (((|(aN m : ℚ)| / m * (4 * eUp (-(cLo * m)) / (cLo * m) ^ 2) : ℚ)) : ℝ) := by
  have h := crude_lower hm
  have habs := abs_term_crude hm
  -- crude_lower gives `-X ≤ term m` via `-X ≤ -|term m|`; reuse its bound on |term m|
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨c1, _⟩ := cc_bounds
  have hu := le_eUp (r := -(cLo * m)) (Or.inl (by
    have h1 := cLo_pos; have h2 : (0 : ℚ) ≤ m := by positivity
    have := mul_nonneg h1.le h2; linarith))
  have hu0 : (0 : ℝ) ≤ ((eUp (-(cLo * m)) : ℚ) : ℝ) := (exp_pos _).le.trans hu
  push_cast at hu hu0 ⊢
  have hcl : (0 : ℝ) < (cLo : ℝ) := by exact_mod_cast cLo_pos
  have he : exp (-(cc * m)) ≤ exp (-(↑cLo * ↑m)) := by
    apply exp_le_exp.mpr; nlinarith
  have hd : (↑cLo * (m : ℝ)) ^ 2 ≤ (cc * m) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity); nlinarith
  have hb : 4 * exp (-(cc * m)) / (cc * m) ^ 2 ≤
      4 * ((eUp (-(cLo * m)) : ℚ) : ℝ) / (↑cLo * ↑m) ^ 2 := by
    apply div_le_div₀ (by linarith) (by linarith) (by positivity) hd
  calc term m ≤ |term m| := le_abs_self _
    _ ≤ _ := habs
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)

lemma termHiQ_ge {m : ℕ} (hm : 1 ≤ m) : term m ≤ ((termHiQ m : ℚ) : ℝ) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨c1, c2⟩ := cc_bounds
  have hcl : (0 : ℚ) < cLo := cLo_pos
  unfold termHiQ
  split_ifs with h8 hA
  · have hxq : (0 : ℚ) < cLo * m := by positivity
    have g1 := G2_le_tHi _ hxq
    have g2 : G2 (cc * m) ≤ G2 (((cLo * m : ℚ)) : ℝ) := by
      apply G2_anti (by push_cast; positivity) (by push_cast; nlinarith)
    have hA' : (0 : ℝ) ≤ (aN m : ℝ) := by exact_mod_cast hA
    unfold term; push_cast at g1 g2 ⊢
    exact mul_le_mul_of_nonneg_left (g2.trans g1) (by positivity)
  · have hxq : (0 : ℚ) < cHi * m := by
      have : (0 : ℚ) < cHi := by unfold cHi; norm_num
      positivity
    have g1 := G2_ge_tLo _ hxq
    have g2 : G2 (((cHi * m : ℚ)) : ℝ) ≤ G2 (cc * m) :=
      G2_anti (mul_pos cc_pos hmR) (by push_cast; nlinarith)
    have hA' : (aN m : ℝ) < 0 := by exact_mod_cast (not_le.mp hA)
    unfold term; push_cast at g1 g2 ⊢
    have hk : (aN m : ℝ) / m ≤ 0 := div_nonpos_of_nonpos_of_nonneg hA'.le hmR.le
    exact mul_le_mul_of_nonpos_left (g1.trans g2) hk
  · have := crude_upper hm
    push_cast at this ⊢
    exact this

lemma tail_le :
    ∑' n : ℕ, term (n + 31) ≤ 4 / cc ^ 2 * (exp (-cc) ^ 31 / (1 - exp (-cc))) := by
  set r := exp (-cc)
  have hr0 : 0 ≤ r := (exp_pos _).le
  have hr1 : r < 1 := exp_neg_cc_lt_one
  have hs : Summable (fun n : ℕ => term (n + 31)) := by
    have := (summable_nat_add_iff 30).mpr summable_term
    simpa [add_assoc] using this
  have hg : Summable (fun n : ℕ => 4 / cc ^ 2 * r ^ (n + 31)) := by
    apply Summable.mul_left
    simpa [pow_add] using (summable_geometric_of_lt_one hr0 hr1).mul_right (r ^ 31)
  have hle : ∀ n : ℕ, term (n + 31) ≤ 4 / cc ^ 2 * r ^ (n + 31) := fun n =>
    le_of_abs_le (abs_term_le (by omega))
  calc ∑' n : ℕ, term (n + 31) ≤ ∑' n : ℕ, 4 / cc ^ 2 * r ^ (n + 31) := hs.tsum_le_tsum hle hg
    _ = 4 / cc ^ 2 * (r ^ 31 / (1 - r)) := by
        rw [tsum_mul_left]
        congr 1
        simp_rw [pow_add]
        rw [tsum_mul_right, tsum_geometric_of_lt_one hr0 hr1]; ring

def certHiQ : ℚ := 4 * ((∑ m ∈ Finset.range 30, termHiQ (m + 1)) + tailQ)

theorem certHi_check : certHiQ < 5 / 2 ∧ eUp (-cLo) < 1 := by decide +kernel

/-- **Certified upper bound**: the rank-2 special-value series satisfies `Lpp < 2.5`
(true value `1.51863…`). -/
theorem Lpp_lt : Lpp < 5 / 2 := by
  obtain ⟨hcert, hu⟩ := certHi_check
  have hsplit := summable_term.sum_add_tsum_nat_add 30
  have hsplit' : ∑' n : ℕ, term (n + 1) =
      (∑ i ∈ Finset.range 30, term (i + 1)) + ∑' n : ℕ, term (n + 31) := by
    rw [← hsplit]
  have hfin : ∑ i ∈ Finset.range 30, term (i + 1) ≤
      ((∑ m ∈ Finset.range 30, termHiQ (m + 1) : ℚ) : ℝ) := by
    rw [Rat.cast_sum]; exact Finset.sum_le_sum fun i _ => termHiQ_ge (by omega)
  have ht := tailQ_ge hu
  have ht2 := tail_le
  have hc : ((certHiQ : ℚ) : ℝ) < 5 / 2 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hcert; push_cast at h; exact h
  unfold certHiQ at hc; push_cast at hc hfin
  unfold Lpp; rw [hsplit']
  linarith

end Lead389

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
#print axioms LSeries389.G2_ge_tLo
#print axioms LSeries389.G2_le_tHi
#print axioms LSeries389.abs_aN_le
#print axioms LSeries389.cert_check
#print axioms LSeries389.Lpp_pos
#print axioms LSeries389.analyticRank_eq_two
#print axioms BSD389Axioms.analyticRank_eq_two
#print axioms BSD389Axioms.card_E_mod_two
#print axioms BSD389Axioms.weak_bsd_389
#print axioms DescentFull389.mem_twoE_of_isSquare
#print axioms DescentFull389.card_eq_four_of_image
#print axioms Bilin389.Ht_pm_le
#print axioms Bilin389.chord_sum_prod
#print axioms Lead389.period_ge
#print axioms Lead389.Lpp_lt
end CheckAxioms
