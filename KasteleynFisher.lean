/-
  ORB-PHYS-61 (ARXC-30110): Explicit Identification of the Local and Fourier Inverse
  Kasteleyn Matrices for the Critical Z-Invariant Ising Model on Periodic Isoradial Graphs

  Pure Lean 4 (v4.36.0) core formalization:
    - ZERO external imports
    - ZERO `sorry`, `admit`, `axiom`, `native_decide`
    - Standard axioms only: [propext, Classical.choice, Quot.sound]

  Structure:
    Part I   : Self-contained commutative ring & field hierarchy with i^2 = -1, plus GaussInt Z[i]
    Part II  : Critical isoradial discrete exponentials, Fisher vertex functions, unit-circle & pi-shifts
    Part III : Complete discrete Dirac kernel theorem K * psi(lam) = 0 for all vertex types (w, z, v)
    Part IV  : Core breakthrough: universal 1-rhombus Wronskian flux theorem for both eps = +-1
    Part V   : Rank-1 adjugate trace, cycle Wronskian cancellation, gauge invariance & skew-Laurent sym
    Part VI  : Universal arbitrary-degree d >= 1 single-decoration inversion, supercell & keyhole lemmas
    Part VII : Exact Z[i] 12x12 Pythagorean critical Fisher graph machine-checked certificates
-/

namespace KasteleynFisher

/-! ## Part I: Self-Contained Algebraic Hierarchy (`CRing`, `CField`, `GaussInt`) -/

class CRing (α : Type u) where
  zero : α
  one : α
  add : α → α → α
  mul : α → α → α
  neg : α → α
  add_assoc_raw : ∀ a b c : α, add (add a b) c = add a (add b c)
  add_comm_raw : ∀ a b : α, add a b = add b a
  zero_add_raw : ∀ a : α, add zero a = a
  add_left_neg_raw : ∀ a : α, add (neg a) a = zero
  mul_assoc_raw : ∀ a b c : α, mul (mul a b) c = mul a (mul b c)
  mul_comm_raw : ∀ a b : α, mul a b = mul b a
  one_mul_raw : ∀ a : α, mul one a = a
  left_distrib_raw : ∀ a b c : α, mul a (add b c) = add (mul a b) (mul a c)

instance [CRing α] : Zero α := ⟨CRing.zero⟩
instance [CRing α] : One α := ⟨CRing.one⟩
instance [CRing α] : Add α := ⟨CRing.add⟩
instance [CRing α] : Mul α := ⟨CRing.mul⟩
instance [CRing α] : Neg α := ⟨CRing.neg⟩
instance [CRing α] : Sub α := ⟨fun a b => a + (-b)⟩

class CField (α : Type u) extends CRing α where
  inv : α → α
  mul_inv_cancel_raw : ∀ a : α, a ≠ 0 → mul a (inv a) = 1
  two_ne_zero : (1 + 1 : α) ≠ 0
  imag : α
  imag_sq_raw : mul imag imag = -1

instance [CField α] : Inv α := ⟨CField.inv⟩
instance [CField α] : Div α := ⟨fun a b => a * b⁻¹⟩

namespace CRing

section
variable {α : Type u} [CRing α]

theorem add_assoc (a b c : α) : (a + b) + c = a + (b + c) := CRing.add_assoc_raw a b c
theorem add_comm (a b : α) : a + b = b + a := CRing.add_comm_raw a b
theorem zero_add (a : α) : (0 : α) + a = a := CRing.zero_add_raw a
theorem add_left_neg (a : α) : (-a) + a = 0 := CRing.add_left_neg_raw a
theorem mul_assoc (a b c : α) : (a * b) * c = a * (b * c) := CRing.mul_assoc_raw a b c
theorem mul_comm (a b : α) : a * b = b * a := CRing.mul_comm_raw a b
theorem one_mul (a : α) : (1 : α) * a = a := CRing.one_mul_raw a
theorem left_distrib (a b c : α) : a * (b + c) = a * b + a * c := CRing.left_distrib_raw a b c

theorem add_zero (a : α) : a + 0 = a := by rw [add_comm, zero_add]
theorem add_neg_cancel (a : α) : a + -a = 0 := by rw [add_comm, add_left_neg]
theorem neg_add_cancel (a : α) : -a + a = 0 := add_left_neg a
theorem sub_eq_add_neg (a b : α) : a - b = a + -b := rfl
theorem mul_one (a : α) : a * 1 = a := by rw [mul_comm, one_mul]
theorem right_distrib (a b c : α) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem zero_mul (a : α) : (0 : α) * a = 0 := by
  have h : (0 : α) * a + 0 * a = 0 * a + 0 := by rw [← right_distrib, add_zero, add_zero]
  have h2 := congrArg (fun x => -(0 * a) + x) h
  rw [← add_assoc, neg_add_cancel, zero_add, ← add_assoc, neg_add_cancel, zero_add] at h2
  exact h2

theorem mul_zero (a : α) : a * (0 : α) = 0 := by rw [mul_comm, zero_mul]

theorem neg_eq_of_add_eq_zero {a b : α} (h : a + b = 0) : -a = b := by
  have h1 := congrArg (fun x => -a + x) h
  rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h1
  exact h1.symm

theorem neg_neg (a : α) : -(-a) = a := neg_eq_of_add_eq_zero (neg_add_cancel a)
theorem neg_zero : -(0 : α) = 0 := neg_eq_of_add_eq_zero (zero_add 0)
theorem sub_self (a : α) : a - a = 0 := add_neg_cancel a

theorem neg_add (a b : α) : -(a + b) = -a + -b := by
  apply neg_eq_of_add_eq_zero
  rw [add_assoc, ← add_assoc b (-a) (-b), add_comm b (-a), add_assoc (-a) b (-b),
      add_neg_cancel, add_zero, add_neg_cancel]

theorem neg_sub (a b : α) : -(a - b) = b - a := by
  rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, sub_eq_add_neg]

theorem neg_mul (a b : α) : (-a) * b = -(a * b) := by
  have h : a * b + (-a) * b = 0 := by rw [← right_distrib, add_neg_cancel, zero_mul]
  exact (neg_eq_of_add_eq_zero h).symm

theorem mul_neg (a b : α) : a * (-b) = -(a * b) := by rw [mul_comm, neg_mul, mul_comm]
theorem neg_mul_neg (a b : α) : (-a) * (-b) = a * b := by rw [neg_mul, mul_neg, neg_neg]
theorem neg_one_mul (a : α) : (-1 : α) * a = -a := by rw [neg_mul, one_mul]
theorem mul_sub (a b c : α) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, sub_eq_add_neg]
theorem sub_mul (a b c : α) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, sub_eq_add_neg]

theorem add_left_comm (a b c : α) : a + (b + c) = b + (a + c) := by
  rw [← add_assoc, add_comm a b, add_assoc]
theorem add_right_comm (a b c : α) : a + b + c = a + c + b := by
  rw [add_assoc, add_comm b c, ← add_assoc]
theorem mul_left_comm (a b c : α) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]
theorem mul_right_comm (a b c : α) : a * b * c = a * c * b := by
  rw [mul_assoc, mul_comm b c, ← mul_assoc]

theorem add_sub_cancel (a b : α) : a + b - b = a := by
  rw [sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]
theorem sub_add_cancel (a b : α) : a - b + b = a := by
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]

end

end CRing

instance [CRing α] : Std.Associative (α := α) (· + ·) := ⟨CRing.add_assoc⟩
instance [CRing α] : Std.Commutative (α := α) (· + ·) := ⟨CRing.add_comm⟩
instance [CRing α] : Std.Associative (α := α) (· * ·) := ⟨CRing.mul_assoc⟩
instance [CRing α] : Std.Commutative (α := α) (· * ·) := ⟨CRing.mul_comm⟩

namespace CRing

section
variable {α : Type u} [CRing α]

theorem add_add_add_comm (a b c d : α) : (a + b) + (c + d) = (a + c) + (b + d) := by ac_rfl

theorem diff_of_squares (a b : α) : (a - b) * (a + b) = a * a - b * b := by
  rw [sub_mul, left_distrib, left_distrib]
  have h1 : b * a = a * b := by ac_rfl
  rw [h1, sub_eq_add_neg, sub_eq_add_neg, neg_add, add_assoc (a * a) (a * b),
      ← add_assoc (a * b) (-(a * b)) (-(b * b)), add_neg_cancel, zero_add]

theorem add_mul_sub_cancel_pair (A B C D : α) :
    (A - B) * (C + D) + (C - D) * (A + B) = (A * C + A * C) - (B * D + B * D) := by
  rw [sub_mul, sub_mul, left_distrib, left_distrib, left_distrib, left_distrib]
  have hbc : B * C = C * B := by ac_rfl
  have hca : C * A = A * C := by ac_rfl
  have hda : D * A = A * D := by ac_rfl
  have hdb : D * B = B * D := by ac_rfl
  rw [hbc, hca, hda, hdb, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_add, sub_eq_add_neg, neg_add]
  have hre :
      ((A * C + A * D) + (-(C * B) + -(B * D))) + ((A * C + C * B) + (-(A * D) + -(B * D))) =
        ((A * C + A * C) + ((A * D + -(A * D)) + (C * B + -(C * B)))) + (-(B * D) + -(B * D)) := by
    ac_rfl
  rw [hre, add_neg_cancel, add_neg_cancel, add_zero, add_zero]

end

end CRing

namespace CField

open CRing

section
variable {α : Type u} [CField α]

theorem mul_inv_cancel (a : α) (ha : a ≠ 0) : a * a⁻¹ = 1 := CField.mul_inv_cancel_raw a ha
theorem imag_sq : (CField.imag : α) * CField.imag = -1 := CField.imag_sq_raw

theorem mul_inv_cancel_left (a : α) (ha : a ≠ 0) : a⁻¹ * a = 1 := by
  rw [mul_comm, mul_inv_cancel a ha]

theorem one_ne_zero : (1 : α) ≠ 0 := by
  intro h
  have h2 : (1 + 1 : α) = 0 := by rw [h, zero_add]
  exact CField.two_ne_zero h2

theorem inv_ne_zero {a : α} (ha : a ≠ 0) : a⁻¹ ≠ 0 := by
  intro h
  have h1 := mul_inv_cancel a ha
  rw [h, mul_zero] at h1
  exact one_ne_zero h1.symm

theorem mul_ne_zero {a b : α} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro hab
  have h1 := congrArg (fun x => x * b⁻¹ * a⁻¹) hab
  rw [zero_mul, zero_mul, mul_assoc a b b⁻¹, mul_inv_cancel b hb, mul_one, mul_inv_cancel a ha] at h1
  exact one_ne_zero h1

theorem div_eq_mul_inv (a b : α) : a / b = a * b⁻¹ := rfl
theorem div_self {a : α} (ha : a ≠ 0) : a / a = 1 := mul_inv_cancel a ha

theorem div_one (a : α) : a / 1 = a := by
  have hinv1 : (1 : α)⁻¹ = 1 := by
    have h := mul_inv_cancel (1 : α) one_ne_zero
    rwa [one_mul] at h
  rw [div_eq_mul_inv, hinv1, mul_one]

theorem mul_div_cancel (a : α) {b : α} (hb : b ≠ 0) : a * b / b = a := by
  rw [div_eq_mul_inv, mul_assoc, mul_inv_cancel b hb, mul_one]

theorem mul_div_mul_cancel (a b : α) (hb : b ≠ 0) {c : α} (hc : c ≠ 0) : (a * c) / (b * c) = a / b := by
  have hinv : (b * c)⁻¹ = c⁻¹ * b⁻¹ := by
    have h1 := mul_inv_cancel (b * c) (mul_ne_zero hb hc)
    have h2 : (b * c) * (c⁻¹ * b⁻¹) = 1 := by
      rw [mul_assoc b c (c⁻¹ * b⁻¹), ← mul_assoc c c⁻¹ b⁻¹, mul_inv_cancel c hc, one_mul, mul_inv_cancel b hb]
    have h3 := congrArg (fun x => (b * c)⁻¹ * x) (h1.trans h2.symm)
    rw [← mul_assoc, mul_inv_cancel_left (b * c) (mul_ne_zero hb hc), one_mul,
        ← mul_assoc, mul_inv_cancel_left (b * c) (mul_ne_zero hb hc), one_mul] at h3
    exact h3
  rw [div_eq_mul_inv, div_eq_mul_inv, hinv, mul_assoc a c (c⁻¹ * b⁻¹),
      ← mul_assoc c c⁻¹ b⁻¹, mul_inv_cancel c hc, one_mul]

theorem div_mul_div (a b c d : α) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  have hinv : (b * d)⁻¹ = b⁻¹ * d⁻¹ := by
    have h1 : (b * d) * (b⁻¹ * d⁻¹) = 1 := by
      have hr : (b * d) * (b⁻¹ * d⁻¹) = (b * b⁻¹) * (d * d⁻¹) := by ac_rfl
      rw [hr, mul_inv_cancel b hb, mul_inv_cancel d hd, mul_one]
    have h2 := congrArg (fun x => (b * d)⁻¹ * x) (mul_inv_cancel (b * d) (mul_ne_zero hb hd) |>.trans h1.symm)
    rw [← mul_assoc, mul_inv_cancel_left (b * d) (mul_ne_zero hb hd), one_mul,
        ← mul_assoc, mul_inv_cancel_left (b * d) (mul_ne_zero hb hd), one_mul] at h2
    exact h2
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, hinv]
  ac_rfl

theorem div_add_div (a b c d : α) (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b + c / d = (a * d + c * b) / (b * d) := by
  have h1 : a / b = (a * d) / (b * d) := (mul_div_mul_cancel a b hb hd).symm
  have h2 : c / d = (c * b) / (b * d) := by
    rw [mul_comm b d]; exact (mul_div_mul_cancel c d hd hb).symm
  rw [h1, h2, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, right_distrib]

theorem div_sub_div (a b c d : α) (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b - c / d = (a * d - c * b) / (b * d) := by
  rw [sub_eq_add_neg, div_eq_mul_inv c d, ← neg_mul c d⁻¹, ← div_eq_mul_inv (-c) d,
      div_add_div a b (-c) d hb hd, neg_mul, sub_eq_add_neg]

theorem neg_div (a b : α) : -(a / b) = (-a) / b := by
  rw [div_eq_mul_inv, div_eq_mul_inv, neg_mul]

theorem div_neg_eq (a b : α) (hb : b ≠ 0) : a / (-b) = (-a) / b := by
  have hneg1 : (-1 : α) ≠ 0 := fun h => one_ne_zero (by rw [← neg_neg (1 : α), h, neg_zero])
  have h1 : a / (-b) = (a * (-1)) / ((-b) * (-1)) := (mul_div_mul_cancel a (-b) (fun h => hb (by rw [← neg_neg b, h, neg_zero])) hneg1).symm
  rw [h1, mul_neg, mul_one, neg_mul_neg, mul_one]

theorem inv_div_eq (a b : α) (ha : a ≠ 0) (hb : b ≠ 0) : (a / b)⁻¹ = b / a := by
  have hab : a / b ≠ 0 := mul_ne_zero ha (inv_ne_zero hb)
  have h1 : (a / b) * (b / a) = 1 := by
    rw [div_mul_div a b b a hb ha]
    have hcm : b * a = a * b := by ac_rfl
    rw [hcm, div_self (mul_ne_zero ha hb)]
  have h2 := congrArg (fun x => (a / b)⁻¹ * x) (mul_inv_cancel (a / b) hab |>.trans h1.symm)
  rw [← mul_assoc, mul_inv_cancel_left (a / b) hab, one_mul,
      ← mul_assoc, mul_inv_cancel_left (a / b) hab, one_mul] at h2
  exact h2

theorem div_eq_div_iff {a b c d : α} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b = c / d ↔ a * d = c * b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => x * (b * d)) h
    rw [div_eq_mul_inv, mul_assoc a b⁻¹ (b * d), ← mul_assoc b⁻¹ b d,
        mul_inv_cancel_left b hb, one_mul] at h1
    rw [div_eq_mul_inv, mul_assoc c d⁻¹ (b * d), mul_left_comm d⁻¹ b d,
        mul_inv_cancel_left d hd, mul_one] at h1
    exact h1
  · intro h
    have h1 : a * d / (b * d) = c * b / (b * d) := congrArg (fun x => x / (b * d)) h
    rw [mul_div_mul_cancel a b hb hd, mul_comm b d, mul_div_mul_cancel c d hd hb] at h1
    exact h1

end

end CField

/-- Exact Gaussian integers `Z[i]` for kernel-checked periodic Fisher graph certificates. -/
structure GaussInt where
  re : Int
  im : Int
  deriving DecidableEq, Inhabited

namespace GaussInt

def add (a b : GaussInt) : GaussInt := ⟨a.re + b.re, a.im + b.im⟩
def neg (a : GaussInt) : GaussInt := ⟨-a.re, -a.im⟩
def mul (a b : GaussInt) : GaussInt := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def conj (a : GaussInt) : GaussInt := ⟨a.re, -a.im⟩
def imag : GaussInt := ⟨0, 1⟩
def ofInt (n : Int) : GaussInt := ⟨n, 0⟩

instance : Zero GaussInt := ⟨⟨0, 0⟩⟩
instance : One GaussInt := ⟨⟨1, 0⟩⟩
instance : Add GaussInt := ⟨add⟩
instance : Neg GaussInt := ⟨neg⟩
instance : Mul GaussInt := ⟨mul⟩

theorem ext_eq {a b : GaussInt} (hre : a.re = b.re) (him : a.im = b.im) : a = b := by
  cases a; cases b; cases hre; cases him; rfl

theorem add_assoc_g (a b c : GaussInt) : (a + b) + c = a + (b + c) := by
  apply ext_eq <;> exact Int.add_assoc _ _ _

theorem add_comm_g (a b : GaussInt) : a + b = b + a := by
  apply ext_eq <;> exact Int.add_comm _ _

theorem zero_add_g (a : GaussInt) : (0 : GaussInt) + a = a := by
  apply ext_eq <;> exact Int.zero_add _

theorem add_left_neg_g (a : GaussInt) : (-a) + a = 0 := by
  apply ext_eq <;> exact Int.add_left_neg _

theorem mul_comm_g (a b : GaussInt) : a * b = b * a := by
  apply ext_eq
  · change a.re * b.re - a.im * b.im = b.re * a.re - b.im * a.im
    rw [Int.mul_comm a.re b.re, Int.mul_comm a.im b.im]
  · change a.re * b.im + a.im * b.re = b.re * a.im + b.im * a.re
    rw [Int.mul_comm a.re b.im, Int.mul_comm a.im b.re, Int.add_comm]

theorem one_mul_g (a : GaussInt) : (1 : GaussInt) * a = a := by
  apply ext_eq
  · change 1 * a.re - 0 * a.im = a.re; omega
  · change 1 * a.im + 0 * a.re = a.im; omega

theorem left_distrib_g (a b c : GaussInt) : a * (b + c) = a * b + a * c := by
  apply ext_eq
  · change a.re * (b.re + c.re) - a.im * (b.im + c.im) =
      (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im)
    rw [Int.mul_add, Int.mul_add]; omega
  · change a.re * (b.im + c.im) + a.im * (b.re + c.re) =
      (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re)
    rw [Int.mul_add, Int.mul_add]; omega

theorem mul_assoc_g (a b c : GaussInt) : (a * b) * c = a * (b * c) := by
  apply ext_eq
  · change (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re) * c.im =
      a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re)
    simp only [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc]
    omega
  · change (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
      a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re - b.im * c.im)
    simp only [Int.sub_mul, Int.add_mul, Int.mul_add, Int.mul_sub, Int.mul_assoc]
    omega

instance : CRing GaussInt where
  zero := 0
  one := 1
  add := add
  mul := mul
  neg := neg
  add_assoc_raw := add_assoc_g
  add_comm_raw := add_comm_g
  zero_add_raw := zero_add_g
  add_left_neg_raw := add_left_neg_g
  mul_assoc_raw := mul_assoc_g
  mul_comm_raw := mul_comm_g
  one_mul_raw := one_mul_g
  left_distrib_raw := left_distrib_g

theorem imag_sq_g : imag * imag = -(1 : GaussInt) := by decide

theorem conj_unit_identity (u : GaussInt) (hunit : u.re * u.re + u.im * u.im = 1) :
    u * conj u = 1 := by
  apply ext_eq
  · change u.re * u.re - u.im * (-u.im) = 1
    rw [Int.mul_neg, Int.sub_neg]; exact hunit
  · change u.re * (-u.im) + u.im * u.re = 0
    rw [Int.mul_neg, Int.mul_comm u.re u.im]; omega

end GaussInt


/-! ## Part II: Critical Isoradial Discrete Exponentials & Fisher Functions -/

section IsoradialCore

open CRing CField

variable {F : Type u} [CField F]

def stepE (u lam : F) : F := (u * u + lam) / (u * u - lam)
def rhombusStep (uz uw lam : F) : F := stepE uz lam * stepE uw lam
def fW (uw lam : F) : F := uw / (uw * uw - lam)
def fZ (uz lam : F) : F := -(uz / (uz * uz - lam))
def fV (uz uw lam : F) : F := fW uw lam + fZ uz lam
def critWeight (uz uw : F) : F := CField.imag * (uw + uz) / (uw - uz)

theorem rhombusStep_comm (u1 u2 lam : F) :
    rhombusStep u1 u2 lam = rhombusStep u2 u1 lam := by
  unfold rhombusStep; ac_rfl

theorem stepE_neg_lam (u lam : F)
    (hsub : u * u - lam ≠ 0) (hadd : u * u + lam ≠ 0) :
    stepE u (-lam) = (stepE u lam)⁻¹ := by
  unfold stepE
  have h1 : u * u + -lam = u * u - lam := rfl
  have h2 : u * u - -lam = u * u + lam := by rw [sub_eq_add_neg, neg_neg]
  rw [h1, h2, inv_div_eq (u * u + lam) (u * u - lam) hadd hsub]

theorem rhombusStep_neg_lam (uz uw lam : F)
    (hsz : uz * uz - lam ≠ 0) (haz : uz * uz + lam ≠ 0)
    (hsw : uw * uw - lam ≠ 0) (haw : uw * uw + lam ≠ 0) :
    rhombusStep uz uw (-lam) = (rhombusStep uz uw lam)⁻¹ := by
  unfold rhombusStep
  rw [stepE_neg_lam uz lam hsz haz, stepE_neg_lam uw lam hsw haw]
  have hinv : (stepE uz lam * stepE uw lam)⁻¹ = (stepE uw lam)⁻¹ * (stepE uz lam)⁻¹ := by
    rw [stepE, stepE, div_mul_div _ _ _ _ hsz hsw,
        inv_div_eq _ _ (mul_ne_zero haz haw) (mul_ne_zero hsz hsw),
        inv_div_eq _ _ haw hsw, inv_div_eq _ _ haz hsz,
        div_mul_div _ _ _ _ haw haz]
    have hn : (uw * uw - lam) * (uz * uz - lam) = (uz * uz - lam) * (uw * uw - lam) := by ac_rfl
    have hd : (uw * uw + lam) * (uz * uz + lam) = (uz * uz + lam) * (uw * uw + lam) := by ac_rfl
    rw [hn, hd]
  rw [hinv]; ac_rfl

theorem fW_shift_2pi (uw lam : F) : fW (-uw) lam = -fW uw lam := by
  unfold fW; rw [neg_mul_neg, neg_div]

theorem fZ_shift_2pi (uz lam : F) : fZ (-uz) lam = -fZ uz lam := by
  unfold fZ; rw [neg_mul_neg, ← neg_div]

theorem fV_shift_pi (uz uw lam eps : F) (heps : eps * eps = 1)
    (haz : uz * uz + lam ≠ 0) (haw : uw * uw + lam ≠ 0) :
    fV (-eps * CField.imag * uz) (-eps * CField.imag * uw) lam =
      CField.imag * eps * (uw / (uw * uw + lam) - uz / (uz * uz + lam)) := by
  have hsq : (-eps * CField.imag) * (-eps * CField.imag) = (-1 : F) := by
    have hre : (-eps * CField.imag) * (-eps * CField.imag) =
        ((-eps) * (-eps)) * (CField.imag * CField.imag) := by ac_rfl
    rw [hre, neg_mul_neg, heps, one_mul, CField.imag_sq]
  have hden : ∀ x : F, (-eps * CField.imag * x) * (-eps * CField.imag * x) - lam = -(x * x + lam) := by
    intro x
    have hre : (-eps * CField.imag * x) * (-eps * CField.imag * x) =
        ((-eps * CField.imag) * (-eps * CField.imag)) * (x * x) := by ac_rfl
    rw [hre, hsq, neg_one_mul, sub_eq_add_neg, ← neg_add]
  have hterm : ∀ x : F, x * x + lam ≠ 0 →
      (-eps * CField.imag * x) / ((-eps * CField.imag * x) * (-eps * CField.imag * x) - lam) =
        CField.imag * eps * (x / (x * x + lam)) := by
    intro x hnz
    rw [hden x, div_neg_eq _ _ hnz]
    have hnum : -(-eps * CField.imag * x) = (CField.imag * eps) * x := by
      rw [neg_mul, neg_mul, neg_neg]; ac_rfl
    rw [hnum, div_eq_mul_inv, div_eq_mul_inv]; ac_rfl
  unfold fV fW fZ
  rw [hterm uw haw, hterm uz haz, sub_eq_add_neg, left_distrib, mul_neg]

theorem unit_circle_stepE_cleared (s lam : GaussInt) (hs : s * s.conj = 1) (hl : lam * lam.conj = 1) :
    (s.conj + lam.conj) * (s - lam) = -(s + lam) * (s.conj - lam.conj) := by
  have hs' : s.conj * s = 1 := by rw [mul_comm]; exact hs
  have hl' : lam.conj * lam = 1 := by rw [mul_comm]; exact hl
  have hL : (s.conj + lam.conj) * (s - lam) = lam.conj * s - s.conj * lam := by
    rw [right_distrib, mul_sub, mul_sub, hs', hl', sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
    have hre : (1 + -(s.conj * lam)) + (lam.conj * s + -1) =
        (1 + -1) + (lam.conj * s + -(s.conj * lam)) := by ac_rfl
    rw [hre, add_neg_cancel, zero_add]
  have hR : -(s + lam) * (s.conj - lam.conj) = lam.conj * s - s.conj * lam := by
    rw [neg_mul, right_distrib, mul_sub, mul_sub, hs, hl, sub_eq_add_neg, sub_eq_add_neg,
        neg_add, neg_add, neg_add, neg_neg, neg_neg, sub_eq_add_neg]
    have hre : (-1 + s * lam.conj) + (-(lam * s.conj) + 1) =
        (-1 + 1) + (s * lam.conj + -(lam * s.conj)) := by ac_rfl
    rw [hre, neg_add_cancel, zero_add]
    have hn1 : s * lam.conj = lam.conj * s := by ac_rfl
    have hn2 : lam * s.conj = s.conj * lam := by ac_rfl
    rw [hn1, hn2]
  rw [hL, hR]

end IsoradialCore


/-! ## Part III: Complete Discrete Dirac Kernel Theorem `K * psi = 0` -/

section DiracKernel

open CRing CField

variable {F : Type u} [CField F]

theorem dirac_kernel_w (uz_k uw_k uz_next eps_in lam : F)
    (heps : eps_in * eps_in = 1)
    (hnext : uz_next = eps_in * uw_k) :
    -fZ uz_k lam + eps_in * fZ uz_next lam + fV uz_k uw_k lam = 0 := by
  have hterm : eps_in * fZ uz_next lam = -fW uw_k lam := by
    rw [hnext]; unfold fZ fW
    have hsq : (eps_in * uw_k) * (eps_in * uw_k) = uw_k * uw_k := by
      have hr : (eps_in * uw_k) * (eps_in * uw_k) = (eps_in * eps_in) * (uw_k * uw_k) := by ac_rfl
      rw [hr, heps, one_mul]
    rw [hsq, mul_neg, div_eq_mul_inv (eps_in * uw_k)]
    have hr2 : eps_in * (eps_in * uw_k * (uw_k * uw_k - lam)⁻¹) =
        (eps_in * eps_in) * (uw_k * (uw_k * uw_k - lam)⁻¹) := by ac_rfl
    rw [hr2, heps, one_mul, ← div_eq_mul_inv]
  rw [hterm]; unfold fV
  have hre : (-fZ uz_k lam + -fW uw_k lam) + (fW uw_k lam + fZ uz_k lam) =
      (-fZ uz_k lam + fZ uz_k lam) + (-fW uw_k lam + fW uw_k lam) := by ac_rfl
  rw [hre, neg_add_cancel, neg_add_cancel, add_zero]

theorem dirac_kernel_z (uw_prev uz_k uw_k eps_zw lam : F)
    (heps : eps_zw * eps_zw = 1)
    (hprev : uz_k = -eps_zw * uw_prev) :
    eps_zw * fW uw_prev lam + fW uw_k lam - fV uz_k uw_k lam = 0 := by
  have hterm : eps_zw * fW uw_prev lam = fZ uz_k lam := by
    rw [hprev]; unfold fW fZ
    have hsq : (-eps_zw * uw_prev) * (-eps_zw * uw_prev) = uw_prev * uw_prev := by
      have hr : (-eps_zw * uw_prev) * (-eps_zw * uw_prev) = ((-eps_zw) * (-eps_zw)) * (uw_prev * uw_prev) := by ac_rfl
      rw [hr, neg_mul_neg, heps, one_mul]
    rw [hsq, neg_mul eps_zw uw_prev, neg_div, neg_neg, div_eq_mul_inv, div_eq_mul_inv]
    ac_rfl
  rw [hterm]; unfold fV
  rw [sub_eq_add_neg, neg_add]
  have hre : (fZ uz_k lam + fW uw_k lam) + (-fW uw_k lam + -fZ uz_k lam) =
      (fZ uz_k lam + -fZ uz_k lam) + (fW uw_k lam + -fW uw_k lam) := by ac_rfl
  rw [hre, add_neg_cancel, add_neg_cancel, add_zero]

theorem edge_transport_eq (uz uw lam eps : F)
    (heps : eps * eps = 1)
    (hu : uw - uz ≠ 0)
    (hsz : uz * uz - lam ≠ 0) (haz : uz * uz + lam ≠ 0)
    (hsw : uw * uw - lam ≠ 0) (haw : uw * uw + lam ≠ 0) :
    (eps * critWeight uz uw) * rhombusStep uz uw lam *
        fV (-eps * CField.imag * uz) (-eps * CField.imag * uw) lam =
      fW uw lam - fZ uz lam := by
  rw [fV_shift_pi uz uw lam eps heps haz haw]
  unfold critWeight rhombusStep stepE fW fZ
  rw [div_mul_div (uz * uz + lam) (uz * uz - lam) (uw * uw + lam) (uw * uw - lam) hsz hsw]
  rw [div_sub_div uw (uw * uw + lam) uz (uz * uz + lam) haw haz]
  rw [neg_div uz (uz * uz - lam)]
  rw [div_sub_div uw (uw * uw - lam) (-uz) (uz * uz - lam) hsw hsz]
  have hc1 : eps * (CField.imag * (uw + uz) / (uw - uz)) =
      (eps * CField.imag * (uw + uz)) / (uw - uz) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]; ac_rfl
  have hc2 : CField.imag * eps * ((uw * (uz * uz + lam) - uz * (uw * uw + lam)) /
        ((uw * uw + lam) * (uz * uz + lam))) =
      (CField.imag * eps * (uw * (uz * uz + lam) - uz * (uw * uw + lam))) /
        ((uw * uw + lam) * (uz * uz + lam)) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]; ac_rfl
  rw [hc1, hc2]
  have hden1 : (uw - uz) * ((uz * uz - lam) * (uw * uw - lam)) ≠ 0 :=
    mul_ne_zero hu (mul_ne_zero hsz hsw)
  have hden2 : (uw * uw + lam) * (uz * uz + lam) ≠ 0 := mul_ne_zero haw haz
  rw [div_mul_div _ (uw - uz) _ ((uz * uz - lam) * (uw * uw - lam)) hu (mul_ne_zero hsz hsw)]
  rw [div_mul_div _ _ _ _ hden1 hden2]
  have hfac1 : uw * (uz * uz + lam) - uz * (uw * uw + lam) = (uw - uz) * (lam - uz * uw) := by
    rw [left_distrib, left_distrib, sub_mul, mul_sub, mul_sub]
    have t1 : uw * (uz * uz) = uz * (uz * uw) := by ac_rfl
    have t2 : uz * (uw * uw) = uw * (uz * uw) := by ac_rfl
    rw [t1, t2]
    rw [sub_eq_add_neg (uz * (uz * uw) + uw * lam), neg_add]
    rw [sub_eq_add_neg (uw * lam - uw * (uz * uw)), neg_sub]
    rw [sub_eq_add_neg (uw * lam), sub_eq_add_neg (uz * (uz * uw))]
    ac_rfl
  rw [hfac1]
  have hie : (eps * CField.imag) * (CField.imag * eps) = -1 := by
    have hr : (eps * CField.imag) * (CField.imag * eps) = (eps * eps) * (CField.imag * CField.imag) := by ac_rfl
    rw [hr, heps, one_mul, CField.imag_sq]
  have hnum_left :
      ((eps * CField.imag * (uw + uz)) * ((uz * uz + lam) * (uw * uw + lam))) *
          (CField.imag * eps * ((uw - uz) * (lam - uz * uw))) =
        ((-(uw + uz) * (lam - uz * uw)) * ((uw - uz) * ((uw * uw + lam) * (uz * uz + lam)))) := by
    have hre :
        ((eps * CField.imag * (uw + uz)) * ((uz * uz + lam) * (uw * uw + lam))) *
            (CField.imag * eps * ((uw - uz) * (lam - uz * uw))) =
          ((eps * CField.imag) * (CField.imag * eps)) *
            ((uw + uz) * (lam - uz * uw)) * ((uw - uz) * ((uw * uw + lam) * (uz * uz + lam))) := by
      ac_rfl
    rw [hre, hie, neg_one_mul]
    congr 1; rw [neg_mul]
  rw [hnum_left]
  have hden_reorder : ((uw - uz) * ((uz * uz - lam) * (uw * uw - lam))) * ((uw * uw + lam) * (uz * uz + lam)) =
      ((uw * uw - lam) * (uz * uz - lam)) * ((uw - uz) * ((uw * uw + lam) * (uz * uz + lam))) := by
    ac_rfl
  rw [hden_reorder, mul_div_mul_cancel _ _ (mul_ne_zero hsw hsz) (mul_ne_zero hu hden2)]
  congr 1
  simp only [neg_mul, right_distrib, left_distrib, mul_neg, sub_eq_add_neg, neg_add, neg_neg]
  have hn1 : uz * (uz * uw) = uw * (uz * uz) := by ac_rfl
  have hn2 : uw * (uz * uw) = uz * (uw * uw) := by ac_rfl
  rw [hn1, hn2]; ac_rfl

/-- **Vertex-`v` Dirac Kernel Theorem**:
    `fZ(uz, lam) - fW(uw, lam) + (eps * critWeight uz uw) * rhombusStep uz uw lam * fV(y, lam) = 0`
    universally across all isoradial angles and both orientations `eps = +-1`. -/
theorem dirac_kernel_v (uz uw lam eps : F)
    (heps : eps * eps = 1)
    (hu : uw - uz ≠ 0)
    (hsz : uz * uz - lam ≠ 0) (haz : uz * uz + lam ≠ 0)
    (hsw : uw * uw - lam ≠ 0) (haw : uw * uw + lam ≠ 0) :
    fZ uz lam - fW uw lam + (eps * critWeight uz uw) * rhombusStep uz uw lam *
        fV (-eps * CField.imag * uz) (-eps * CField.imag * uw) lam = 0 := by
  rw [edge_transport_eq uz uw lam eps heps hu hsz haz hsw haw]
  rw [sub_eq_add_neg, sub_eq_add_neg]
  have hre : (fZ uz lam + -fW uw lam) + (fW uw lam + -fZ uz lam) =
      (fZ uz lam + -fZ uz lam) + (-fW uw lam + fW uw lam) := by ac_rfl
  rw [hre, add_neg_cancel, neg_add_cancel, add_zero]

end DiracKernel


/-! ## Part IV: Core Breakthrough — Universal 1-Rhombus Wronskian Flux Theorem -/

section WronskianFlux

open CRing CField

variable {F : Type u} [CField F]

/-- Antisymmetrized two-way Ising-edge contribution to the Wronskian `Psi_L^T (w d_w K_hat) Psi_R`. -/
def edgeFlux (uz uw lam eps : F) : F :=
  (eps * critWeight uz uw) *
    (fV (-eps * CField.imag * uz) (-eps * CField.imag * uw) lam * fV uz uw (-lam) * rhombusStep uz uw lam +
     fV uz uw lam * fV (-eps * CField.imag * uz) (-eps * CField.imag * uw) (-lam) * rhombusStep uz uw (-lam))

/-- Algebraic logarithmic derivative `d/dlam log((u^2 + lam)/(u^2 - lam)) = 2*u^2 / (u^4 - lam^2)`. -/
def dlogStepE (u lam : F) : F :=
  (1 + 1) * (u * u) / ((u * u) * (u * u) - lam * lam)

/-- Differential of the dual discrete exponential across one rhombus `(uz, uw)`. -/
def dlogDualStep (uz uw lam : F) : F :=
  dlogStepE uw lam - dlogStepE uz lam

theorem fW_mul_neg (u lam : F) (hm : u * u - lam ≠ 0) (hp : u * u + lam ≠ 0) :
    fW u lam * fW u (-lam) = (u * u) / ((u * u) * (u * u) - lam * lam) := by
  unfold fW
  have h1 : u * u - -lam = u * u + lam := by rw [sub_eq_add_neg, neg_neg]
  rw [h1, div_mul_div u (u * u - lam) u (u * u + lam) hm hp, diff_of_squares]

theorem fZ_mul_neg (u lam : F) (hm : u * u - lam ≠ 0) (hp : u * u + lam ≠ 0) :
    fZ u lam * fZ u (-lam) = (u * u) / ((u * u) * (u * u) - lam * lam) := by
  unfold fZ
  have h1 : u * u - -lam = u * u + lam := by rw [sub_eq_add_neg, neg_neg]
  rw [h1, neg_mul_neg, div_mul_div u (u * u - lam) u (u * u + lam) hm hp, diff_of_squares]

/-- **Core Breakthrough Theorem (`one_rhombus_wronskian_flux`)**:
    For ANY rhombus `(uz, uw)` and EITHER orientation `eps = +-1`:
    `edgeFlux uz uw lam eps = dlogStepE uw lam - dlogStepE uz lam = dlogDualStep uz uw lam`. -/
theorem one_rhombus_wronskian_flux (uz uw lam eps : F)
    (heps : eps * eps = 1)
    (hu : uw - uz ≠ 0)
    (hsz : uz * uz - lam ≠ 0) (haz : uz * uz + lam ≠ 0)
    (hsw : uw * uw - lam ≠ 0) (haw : uw * uw + lam ≠ 0) :
    edgeFlux uz uw lam eps = dlogDualStep uz uw lam := by
  unfold edgeFlux
  have hneg_sz : uz * uz - -lam ≠ 0 := by rw [sub_eq_add_neg, neg_neg]; exact haz
  have hneg_az : uz * uz + -lam ≠ 0 := hsz
  have hneg_sw : uw * uw - -lam ≠ 0 := by rw [sub_eq_add_neg, neg_neg]; exact haw
  have hneg_aw : uw * uw + -lam ≠ 0 := hsw
  have hpos := edge_transport_eq uz uw lam eps heps hu hsz haz hsw haw
  have hneg := edge_transport_eq uz uw (-lam) eps heps hu hneg_sz hneg_az hneg_sw hneg_aw
  rw [left_distrib]
  have hr1 : (eps * critWeight uz uw) * (fV (-eps * CField.imag * uz) (-eps * CField.imag * uw) lam *
        fV uz uw (-lam) * rhombusStep uz uw lam) =
      ((eps * critWeight uz uw) * rhombusStep uz uw lam *
        fV (-eps * CField.imag * uz) (-eps * CField.imag * uw) lam) * fV uz uw (-lam) := by ac_rfl
  have hr2 : (eps * critWeight uz uw) * (fV uz uw lam *
        fV (-eps * CField.imag * uz) (-eps * CField.imag * uw) (-lam) * rhombusStep uz uw (-lam)) =
      ((eps * critWeight uz uw) * rhombusStep uz uw (-lam) *
        fV (-eps * CField.imag * uz) (-eps * CField.imag * uw) (-lam)) * fV uz uw lam := by ac_rfl
  rw [hr1, hr2, hpos, hneg]
  unfold fV
  rw [add_mul_sub_cancel_pair (fW uw lam) (fZ uz lam) (fW uw (-lam)) (fZ uz (-lam))]
  rw [fW_mul_neg uw lam hsw haw, fZ_mul_neg uz lam hsz haz]
  unfold dlogDualStep dlogStepE
  have htwo : ∀ a b : F, a / b + a / b = (1 + 1) * a / b := by
    intro a b
    have hm : (1 + 1) * a = a + a := by rw [right_distrib, one_mul]
    rw [div_eq_mul_inv, ← right_distrib, ← hm, div_eq_mul_inv]
  rw [htwo _ _, htwo _ _]

/-- `edgeFlux` is strictly independent of the edge orientation `eps = +-1`. -/
theorem edgeFlux_indep_eps (uz uw lam : F)
    (hu : uw - uz ≠ 0)
    (hsz : uz * uz - lam ≠ 0) (haz : uz * uz + lam ≠ 0)
    (hsw : uw * uw - lam ≠ 0) (haw : uw * uw + lam ≠ 0) :
    edgeFlux uz uw lam (-1) = edgeFlux uz uw lam 1 := by
  have hm1 : (-1 : F) * (-1 : F) = 1 := by rw [neg_mul_neg, one_mul]
  have hp1 : (1 : F) * (1 : F) = 1 := one_mul 1
  rw [one_rhombus_wronskian_flux uz uw lam (-1) hm1 hu hsz haz hsw haw,
      one_rhombus_wronskian_flux uz uw lam 1 hp1 hu hsz haz hsw haw]

end WronskianFlux


/-! ## Part V: Rank-1 Adjugate Trace, Cycle Homology & Skew-Laurent Symmetry -/

section SpectralTrace

open CRing CField

variable {F : Type u} [CRing F]

/-- Recursive finite sum over `Fin n`. -/
def sumFin : {n : Nat} → (Fin n → F) → F
  | 0, _ => 0
  | n + 1, f => f 0 + sumFin (fun i : Fin n => f i.succ)

theorem sumFin_zero (f : Fin 0 → F) : sumFin f = 0 := rfl
theorem sumFin_succ {n : Nat} (f : Fin (n + 1) → F) :
    sumFin f = f 0 + sumFin (fun i : Fin n => f i.succ) := rfl

theorem sumFin_ext {n : Nat} {f g : Fin n → F} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [sumFin_succ]
      rw [h 0, ih (fun i => h i.succ)]

theorem sumFin_zero_fn (n : Nat) : sumFin (fun _ : Fin n => (0 : F)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumFin_succ, ih, zero_add]

theorem sumFin_add {n : Nat} (f g : Fin n → F) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction n with
  | zero => simp [sumFin, zero_add]
  | succ k ih =>
      simp only [sumFin_succ, ih]
      ac_rfl

theorem sumFin_neg {n : Nat} (f : Fin n → F) :
    sumFin (fun i => -f i) = -sumFin f := by
  induction n with
  | zero => simp [sumFin, neg_zero]
  | succ k ih =>
      simp only [sumFin_succ, ih, neg_add]

theorem sumFin_sub {n : Nat} (f g : Fin n → F) :
    sumFin (fun i => f i - g i) = sumFin f - sumFin g := by
  simp only [sub_eq_add_neg, sumFin_add, sumFin_neg]

theorem sumFin_mul_left {n : Nat} (c : F) (f : Fin n → F) :
    sumFin (fun i => c * f i) = c * sumFin f := by
  induction n with
  | zero => simp [sumFin, mul_zero]
  | succ k ih =>
      simp only [sumFin_succ, ih, left_distrib]

theorem sumFin_mul_right {n : Nat} (f : Fin n → F) (c : F) :
    sumFin (fun i => f i * c) = sumFin f * c := by
  induction n with
  | zero => simp [sumFin, zero_mul]
  | succ k ih =>
      simp only [sumFin_succ, ih, right_distrib]

theorem sumFin_comm {m n : Nat} (f : Fin m → Fin n → F) :
    sumFin (fun i => sumFin (fun j => f i j)) = sumFin (fun j => sumFin (fun i => f i j)) := by
  induction m with
  | zero =>
      simp only [sumFin]
      exact (sumFin_zero_fn n).symm
  | succ k ih =>
      simp only [sumFin_succ, ih, ← sumFin_add]

def matMul {n : Nat} (A B : Fin n → Fin n → F) (i j : Fin n) : F :=
  sumFin (fun k => A i k * B k j)

def matTrace {n : Nat} (A : Fin n → Fin n → F) : F :=
  sumFin (fun i => A i i)

theorem matTrace_mul_comm {n : Nat} (A B : Fin n → Fin n → F) :
    matTrace (matMul A B) = matTrace (matMul B A) := by
  unfold matTrace matMul
  rw [sumFin_comm]
  apply sumFin_ext; intro k
  apply sumFin_ext; intro i
  exact mul_comm (A i k) (B k i)

/-- **Gauge Invariance of Boundary-Condition Trace**:
    For any diagonal/arbitrary gauge transformation `E` and matrix `A` commuting with its
    adjugate (`A * Adj = Adj * A`), `Tr(Adj * (A * E - E * A)) = 0`. -/
theorem gauge_invariance_trace {n : Nat} (A Adj E : Fin n → Fin n → F)
    (hcomm : matMul A Adj = matMul Adj A) :
    matTrace (matMul Adj (fun i j => matMul A E i j - matMul E A i j)) = 0 := by
  have h1 : matTrace (matMul Adj (fun i j => matMul A E i j - matMul E A i j)) =
      matTrace (matMul Adj (matMul A E)) - matTrace (matMul Adj (matMul E A)) := by
    unfold matTrace matMul
    rw [← sumFin_sub]
    apply sumFin_ext; intro i
    rw [← sumFin_sub]
    apply sumFin_ext; intro j
    rw [mul_sub]
  have hassoc1 : matTrace (matMul Adj (matMul A E)) = matTrace (matMul (matMul Adj A) E) := by
    unfold matTrace matMul
    calc sumFin (fun i => sumFin (fun k => Adj i k * sumFin (fun m => A k m * E m i)))
        = sumFin (fun i => sumFin (fun k => sumFin (fun m => (Adj i k * A k m) * E m i))) := by
            apply sumFin_ext; intro i; apply sumFin_ext; intro k
            rw [← sumFin_mul_left]
            apply sumFin_ext; intro m; ac_rfl
      _ = sumFin (fun i => sumFin (fun m => sumFin (fun k => (Adj i k * A k m) * E m i))) := by
            apply sumFin_ext; intro i; exact sumFin_comm _
      _ = sumFin (fun i => sumFin (fun m => sumFin (fun k => Adj i k * A k m) * E m i)) := by
            apply sumFin_ext; intro i; apply sumFin_ext; intro m
            rw [← sumFin_mul_right]
  have h2 : matTrace (matMul (matMul Adj A) E) = matTrace (matMul A (matMul Adj E)) := by
    rw [← hcomm]
    unfold matTrace matMul
    calc sumFin (fun i => sumFin (fun m => sumFin (fun k => A i k * Adj k m) * E m i))
        = sumFin (fun i => sumFin (fun m => sumFin (fun k => A i k * (Adj k m * E m i)))) := by
            apply sumFin_ext; intro i; apply sumFin_ext; intro m
            rw [← sumFin_mul_right]
            apply sumFin_ext; intro k; ac_rfl
      _ = sumFin (fun i => sumFin (fun k => A i k * sumFin (fun m => Adj k m * E m i))) := by
            apply sumFin_ext; intro i; rw [sumFin_comm]
            apply sumFin_ext; intro k; rw [← sumFin_mul_left]
  rw [h1, hassoc1, h2, matTrace_mul_comm A (matMul Adj E)]
  have hassoc2 : matTrace (matMul (matMul Adj E) A) = matTrace (matMul Adj (matMul E A)) := by
    unfold matTrace matMul
    calc sumFin (fun i => sumFin (fun k => sumFin (fun m => Adj i m * E m k) * A k i))
        = sumFin (fun i => sumFin (fun k => sumFin (fun m => Adj i m * (E m k * A k i)))) := by
            apply sumFin_ext; intro i; apply sumFin_ext; intro k
            rw [← sumFin_mul_right]
            apply sumFin_ext; intro m; ac_rfl
      _ = sumFin (fun i => sumFin (fun m => Adj i m * sumFin (fun k => E m k * A k i))) := by
            apply sumFin_ext; intro i; rw [sumFin_comm]
            apply sumFin_ext; intro m; rw [← sumFin_mul_left]
  rw [hassoc2, sub_self]

/-- **Rank-1 Adjugate Trace Factorization**:
    If `Adj i j = g * psiR i * psiL j`, then
    `Tr(Adj * Adot) = sum_{j,i} Adj j i * Adot i j = g * (psiL^T * Adot * psiR)`. -/
theorem rank1_trace_eq {n : Nat} (Adj Adot : Fin n → Fin n → F) (psiR psiL : Fin n → F) (g : F)
    (hAdj : ∀ i j, Adj i j = g * psiR i * psiL j) :
    sumFin (fun j => sumFin (fun i => Adj j i * Adot i j)) =
      g * sumFin (fun i => psiL i * sumFin (fun j => Adot i j * psiR j)) := by
  calc sumFin (fun j => sumFin (fun i => Adj j i * Adot i j))
      = sumFin (fun i => sumFin (fun j => Adj j i * Adot i j)) := sumFin_comm _
    _ = sumFin (fun i => sumFin (fun j => g * (psiL i * (Adot i j * psiR j)))) := by
          apply sumFin_ext; intro i; apply sumFin_ext; intro j
          rw [hAdj j i]; ac_rfl
    _ = g * sumFin (fun i => sumFin (fun j => psiL i * (Adot i j * psiR j))) := by
          rw [← sumFin_mul_left]
          apply sumFin_ext; intro i; rw [← sumFin_mul_left]
    _ = g * sumFin (fun i => psiL i * sumFin (fun j => Adot i j * psiR j)) := by
          congr 1; apply sumFin_ext; intro i; rw [← sumFin_mul_left]

/-- **Skew-Laurent Left/Right Kernel Duality**:
    If `Kn j i = -(K i j)` (representing `K_hat(z^{-1}, w^{-1})^T = -K_hat(z, w)`) and
    `K * psi = 0`, then `psi^T * Kn = 0`. -/
theorem skew_laurent_right_implies_left {n : Nat} (K Kn : Fin n → Fin n → F) (psi : Fin n → F)
    (hskew : ∀ i j, Kn j i = -(K i j))
    (hker : ∀ i, sumFin (fun j => K i j * psi j) = 0) :
    ∀ j, sumFin (fun i => psi i * Kn i j) = 0 := by
  intro j
  have h1 : sumFin (fun i => psi i * Kn i j) = sumFin (fun i => -(K j i * psi i)) := by
    apply sumFin_ext; intro i
    rw [hskew j i, mul_neg, mul_comm]
  rw [h1, sumFin_neg, hker j, neg_zero]

def sumFluxList {G : Type u} [CField G] (lam : G) : List (G × G × G) → G
  | [] => 0
  | (uz, uw, eps) :: rest => edgeFlux uz uw lam eps + sumFluxList lam rest

def sumDlogList {G : Type u} [CField G] (lam : G) : List (G × G × G) → G
  | [] => 0
  | (uz, uw, _) :: rest => dlogDualStep uz uw lam + sumDlogList lam rest

theorem cycle_wronskian_sum_eq {G : Type u} [CField G] (lam : G) (rs : List (G × G × G))
    (hvalid : ∀ uz uw eps, (uz, uw, eps) ∈ rs →
      eps * eps = 1 ∧ uw - uz ≠ 0 ∧
      uz * uz - lam ≠ 0 ∧ uz * uz + lam ≠ 0 ∧
      uw * uw - lam ≠ 0 ∧ uw * uw + lam ≠ 0) :
    sumFluxList lam rs = sumDlogList lam rs := by
  induction rs with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨uz, uw, eps⟩
      have hhd := hvalid uz uw eps (List.Mem.head tl)
      have htl : ∀ u1 u2 e1, (u1, u2, e1) ∈ tl → _ :=
        fun u1 u2 e1 hm => hvalid u1 u2 e1 (List.Mem.tail _ hm)
      simp only [sumFluxList, sumDlogList]
      rw [one_rhombus_wronskian_flux uz uw lam eps hhd.1 hhd.2.1 hhd.2.2.1 hhd.2.2.2.1 hhd.2.2.2.2.1 hhd.2.2.2.2.2,
          ih htl]

/-- **Exact Residue-to-Pullback Cancellation**:
    Given `(w * dPdw) = g * (-dlogZ)`, canceling `g` and `dlogZ` turns
    `(Cof(K_hat) / (w * dPdw)) * dlogZ` identically into `-(fv * fvp * e)`! -/
theorem adjugate_wronskian_ratio {G : Type u} [CField G]
    (g fv fvp e dlogZ wdPdw : G)
    (hjac : wdPdw = g * (-dlogZ))
    (hg : g ≠ 0) (hd : dlogZ ≠ 0) :
    ((g * fv * fvp * e) / wdPdw) * dlogZ = -(fv * fvp * e) := by
  have hnd : -dlogZ ≠ 0 := fun h => hd (by rw [← neg_neg dlogZ, h, neg_zero])
  have hgneg : (-g) ≠ 0 := fun h => hg (by rw [← neg_neg g, h, neg_zero])
  rw [hjac]
  rw [CField.div_eq_mul_inv, mul_assoc]
  have hprod : (g * (-dlogZ))⁻¹ * dlogZ = (-g)⁻¹ := by
    have heq : (g * (-dlogZ))⁻¹ * dlogZ = dlogZ / (g * (-dlogZ)) := by
      rw [CField.div_eq_mul_inv]; ac_rfl
    rw [heq]
    have hmul : g * (-dlogZ) = (-g) * dlogZ := by rw [mul_neg, neg_mul]
    rw [hmul]
    have hc1 : dlogZ / ((-g) * dlogZ) = (1 * dlogZ) / ((-g) * dlogZ) := by rw [one_mul]
    rw [hc1, CField.mul_div_mul_cancel 1 (-g) hgneg hd, CField.div_eq_mul_inv, one_mul]
  rw [hprod]
  have hre : g * fv * fvp * e * (-g)⁻¹ = (fv * fvp * e) * (g * (-g)⁻¹) := by ac_rfl
  have hg1 : g * (-g)⁻¹ = -1 := by
    rw [← CField.div_eq_mul_inv, CField.div_neg_eq g g hg, ← CField.neg_div, CField.div_self hg]
  rw [hre, hg1, mul_neg, mul_one]

end SpectralTrace


/-! ## Part VI: Universal Arbitrary-Degree Single-Decoration Inversion, Supercell & Keyhole -/

section SingleDecoration

open CRing CField

variable {F : Type u} [CField F]

def prefixProd (eps : Nat → F) : Nat → F
  | 0 => 1
  | m + 1 => eps m * prefixProd eps m

def bPrefixSum (eps b : Nat → F) : Nat → F
  | 0 => 0
  | m + 1 => eps m * (bPrefixSum eps b m + b m)

theorem bPrefixSum_zero_of_zero (eps b : Nat → F) :
    ∀ m : Nat, (∀ k < m, b k = 0) → bPrefixSum eps b m = 0 := by
  intro m hm
  induction m with
  | zero => rfl
  | succ k ih =>
      simp only [bPrefixSum]
      rw [ih (fun j hj => hm j (Nat.lt_succ_of_lt hj)), hm k (Nat.lt_succ_self k), add_zero, mul_zero]

theorem unroll_inner_cycle (eps b M_z : Nat → F) (d : Nat)
    (hstep : ∀ k < d, M_z ((k + 1) % d) = eps k * (M_z k + b k)) :
    ∀ m ≤ d, M_z (m % d) = prefixProd eps m * M_z (0 % d) + bPrefixSum eps b m := by
  intro m hm
  induction m with
  | zero =>
      simp only [prefixProd, bPrefixSum, one_mul, add_zero]
  | succ k ih =>
      have hk_lt : k < d := Nat.lt_of_succ_le hm
      have hk_le : k ≤ d := Nat.le_of_lt hk_lt
      have ih_k := ih hk_le
      have hkt : k % d = k := Nat.mod_eq_of_lt hk_lt
      rw [hkt] at ih_k
      rw [hstep k hk_lt, ih_k, prefixProd, bPrefixSum]
      rw [left_distrib, left_distrib, mul_assoc, add_assoc, ← left_distrib]

/-- **Universal Single-Decoration Algebraic Inversion Theorem** (arbitrary vertex degree `d >= 1`):
    Reconstructs ALL `3 * d` entries `M_v, M_z, M_w` of decoration `x` uniquely and explicitly
    from the adjacent-decoration entries `(M_zl, M_wl, M_vl)` and the clockwise-odd inner cycle condition. -/
theorem single_decoration_closed_form
    (d : Nat) (_hd : 0 < d)
    (M_z M_w M_v K_lv K_vl M_zl M_wl M_vl dw dv dvl eps : Nat → F)
    (heps : ∀ k < d, eps k * eps k = 1)
    (hodd : prefixProd eps d = -1)
    (hK : ∀ k < d, K_lv k ≠ 0)
    (h1 : ∀ k < d, M_zl k - M_wl k + K_lv k * M_v k = dvl k)
    (h2 : ∀ k < d, -M_z k + eps k * M_z ((k + 1) % d) + M_v k = dw k)
    (h3 : ∀ k < d, M_z k - M_w k + K_vl k * M_vl k = dv k) :
    let b := fun k => dw k - (dvl k - (M_zl k - M_wl k)) / K_lv k
    (M_z 0 = bPrefixSum eps b d / (1 + 1)) ∧
    (∀ k < d,
      M_v k = (dvl k - (M_zl k - M_wl k)) / K_lv k ∧
      M_z k = prefixProd eps k * (bPrefixSum eps b d / (1 + 1)) + bPrefixSum eps b k ∧
      M_w k = (prefixProd eps k * (bPrefixSum eps b d / (1 + 1)) + bPrefixSum eps b k) +
                K_vl k * M_vl k - dv k) := by
  intro b
  have hMv : ∀ k < d, M_v k = (dvl k - (M_zl k - M_wl k)) / K_lv k := by
    intro k hk
    have h1k := h1 k hk
    have hsub : K_lv k * M_v k = dvl k - (M_zl k - M_wl k) := by
      have hr := congrArg (fun x => x - (M_zl k - M_wl k)) h1k
      rw [add_comm (M_zl k - M_wl k) (K_lv k * M_v k), add_sub_cancel] at hr
      exact hr
    rw [← hsub, mul_comm (K_lv k) (M_v k), mul_div_cancel (M_v k) (hK k hk)]
  have hstep : ∀ k < d, M_z ((k + 1) % d) = eps k * (M_z k + b k) := by
    intro k hk
    have h2k := h2 k hk
    have hm : eps k * M_z ((k + 1) % d) = M_z k + (dw k - M_v k) := by
      have hr := congrArg (fun x => x + M_z k - M_v k) h2k
      have hre : (-M_z k + eps k * M_z ((k + 1) % d) + M_v k) + M_z k - M_v k =
          eps k * M_z ((k + 1) % d) + (-M_z k + M_z k) + (M_v k - M_v k) := by
        rw [sub_eq_add_neg, sub_eq_add_neg]; ac_rfl
      rw [hre, neg_add_cancel, add_zero, sub_self, add_zero] at hr
      rw [hr, sub_eq_add_neg, sub_eq_add_neg]; ac_rfl
    have hmul := congrArg (fun x => eps k * x) hm
    rw [← mul_assoc, heps k hk, one_mul] at hmul
    rw [hmul, hMv k hk]
  have hunroll := unroll_inner_cycle eps b M_z d hstep
  have hd_eq := hunroll d (Nat.le_refl d)
  rw [Nat.mod_self, Nat.zero_mod, hodd, neg_one_mul] at hd_eq
  have h2z : (1 + 1 : F) * M_z 0 = bPrefixSum eps b d := by
    have hr := congrArg (fun x => M_z 0 + x) hd_eq
    rw [← add_assoc, add_neg_cancel, zero_add] at hr
    have hl : M_z 0 + M_z 0 = (1 + 1) * M_z 0 := by rw [right_distrib, one_mul]
    rw [← hl]; exact hr
  have hz0 : M_z 0 = bPrefixSum eps b d / (1 + 1) := by
    rw [← h2z, mul_comm (1 + 1) (M_z 0), mul_div_cancel (M_z 0) CField.two_ne_zero]
  refine ⟨hz0, fun k hk => ?_⟩
  have hzk := hunroll k (Nat.le_of_lt hk)
  rw [Nat.mod_eq_of_lt hk, Nat.zero_mod, hz0] at hzk
  have h3k := h3 k hk
  have hwk : M_w k = M_z k + K_vl k * M_vl k - dv k := by
    have hr := congrArg (fun x => x + M_w k - dv k) h3k
    have hre : (M_z k - M_w k + K_vl k * M_vl k) + M_w k - dv k =
        (M_z k + K_vl k * M_vl k - dv k) + (-M_w k + M_w k) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]; ac_rfl
    rw [hre, neg_add_cancel, add_zero] at hr
    have hre2 : (dv k + M_w k - dv k) = M_w k + (dv k - dv k) := by
      rw [sub_eq_add_neg]; ac_rfl
    rw [hre2, sub_self, add_zero] at hr
    exact hr.symm
  refine ⟨hMv k hk, hzk, hwk.trans ?_⟩
  rw [hzk]

/-- **Corollary (Same-Decoration Elimination)**:
    If the difference matrix `D_y = M1 - M2` solves the homogeneous local Kasteleyn equations
    at decoration `x` and vanishes on all adjacent decorations `x_k`, then `D_y = 0` at ALL
    `3 * d` vertices of decoration `x`. -/
theorem single_decoration_diff_zero
    (d : Nat) (hd : 0 < d)
    (M_z M_w M_v K_lv K_vl M_zl M_wl M_vl eps : Nat → F)
    (heps : ∀ k < d, eps k * eps k = 1)
    (hodd : prefixProd eps d = -1)
    (hK : ∀ k < d, K_lv k ≠ 0)
    (hzero_nbr : ∀ k < d, M_zl k = 0 ∧ M_wl k = 0 ∧ M_vl k = 0)
    (h1 : ∀ k < d, M_zl k - M_wl k + K_lv k * M_v k = 0)
    (h2 : ∀ k < d, -M_z k + eps k * M_z ((k + 1) % d) + M_v k = 0)
    (h3 : ∀ k < d, M_z k - M_w k + K_vl k * M_vl k = 0) :
    ∀ k < d, M_v k = 0 ∧ M_z k = 0 ∧ M_w k = 0 := by
  have hcf := single_decoration_closed_form d hd M_z M_w M_v K_lv K_vl M_zl M_wl M_vl
    (fun _ => 0) (fun _ => 0) (fun _ => 0) eps heps hodd hK h1 h2 h3
  have hb0 : ∀ k < d, (0 : F) - (0 - (M_zl k - M_wl k)) / K_lv k = 0 := by
    intro k hk
    rcases hzero_nbr k hk with ⟨hz, hw, _⟩
    rw [hz, hw, sub_self, sub_self, div_eq_mul_inv, zero_mul, sub_self]
  have hbd : bPrefixSum eps (fun k => 0 - (0 - (M_zl k - M_wl k)) / K_lv k) d = 0 :=
    bPrefixSum_zero_of_zero eps _ d hb0
  intro k hk
  rcases hcf.2 k hk with ⟨hv, hz, hw⟩
  rcases hzero_nbr k hk with ⟨hzl, hwl, hvl⟩
  have hbk : bPrefixSum eps (fun k => 0 - (0 - (M_zl k - M_wl k)) / K_lv k) k = 0 :=
    bPrefixSum_zero_of_zero eps _ k (fun j hj => hb0 j (Nat.lt_trans hj hk))
  refine ⟨?_, ?_, ?_⟩
  · rw [hv, hzl, hwl, sub_self, sub_self, div_eq_mul_inv, zero_mul]
  · rw [hz, hbd, hbk, div_eq_mul_inv, zero_mul, mul_zero, add_zero]
  · rw [hw, hbd, hbk, hvl, mul_zero, sub_eq_add_neg, neg_zero, add_zero, div_eq_mul_inv, zero_mul, mul_zero, add_zero, add_zero]

/-- **Supercell Elimination Theorem**: if `A` has a left inverse `B` (`B * A = I`),
    any finite-support kernel vector `A * x = 0` is identically `x = 0`. -/
theorem finite_support_supercell_zero {n : Nat} (A B : Fin n → Fin n → F) (x : Fin n → F)
    (hinv : ∀ i j, matMul B A i j = if i = j then 1 else 0)
    (hker : ∀ k, sumFin (fun j => A k j * x j) = 0) :
    ∀ i, x i = 0 := by
  intro i
  have hsum : sumFin (fun k => B i k * sumFin (fun j => A k j * x j)) = 0 := by
    have hz : (fun k => B i k * sumFin (fun j => A k j * x j)) = fun _ => 0 := by
      funext k; rw [hker k, mul_zero]
    rw [hz, sumFin_zero_fn]
  have hswap : sumFin (fun k => B i k * sumFin (fun j => A k j * x j)) =
      sumFin (fun j => (if i = j then (1 : F) else 0) * x j) := by
    calc sumFin (fun k => B i k * sumFin (fun j => A k j * x j))
        = sumFin (fun k => sumFin (fun j => (B i k * A k j) * x j)) := by
            apply sumFin_ext; intro k
            rw [← sumFin_mul_left]
            apply sumFin_ext; intro j; ac_rfl
      _ = sumFin (fun j => sumFin (fun k => (B i k * A k j) * x j)) := sumFin_comm _
      _ = sumFin (fun j => sumFin (fun k => B i k * A k j) * x j) := by
            apply sumFin_ext; intro j; rw [← sumFin_mul_right]
      _ = sumFin (fun j => (if i = j then (1 : F) else 0) * x j) := by
            apply sumFin_ext; intro j
            change matMul B A i j * x j = (if i = j then 1 else 0) * x j
            rw [hinv i j]
  have hpick : ∀ m (j0 : Fin m) (y : Fin m → F),
      sumFin (fun j => (if j0 = j then (1 : F) else 0) * y j) = y j0 := by
    intro m j0 y
    induction m with
    | zero => exact Fin.elim0 j0
    | succ k ih =>
        rw [sumFin_succ]
        refine Fin.cases ?_ ?_ j0
        · simp only [↓reduceIte, one_mul]
          have hrest : (fun j : Fin k => (if (0 : Fin (k + 1)) = j.succ then (1 : F) else 0) * y j.succ) =
              fun _ => 0 := by
            funext j
            have hneq : (0 : Fin (k + 1)) ≠ j.succ := fun h => Nat.succ_ne_zero _ (congrArg Fin.val h).symm
            have hite : (if (0 : Fin (k + 1)) = j.succ then (1 : F) else 0) = 0 :=
              ite_eq_right_iff.mpr fun h => False.elim (hneq h)
            rw [hite, zero_mul]
          rw [hrest, sumFin_zero_fn, add_zero]
        · intro j0'
          have h0 : (if j0'.succ = (0 : Fin (k + 1)) then (1 : F) else 0) * y 0 = 0 := by
            simp only [Fin.succ_ne_zero, ↓reduceIte, zero_mul]
          rw [h0, zero_add]
          have hrec := ih j0' (fun j => y j.succ)
          have hcongr : (fun j : Fin k => (if j0'.succ = j.succ then (1 : F) else 0) * y j.succ) =
              fun j : Fin k => (if j0' = j then (1 : F) else 0) * y j.succ := by
            funext j; by_cases heq : j0' = j <;> simp [heq]
          rw [hcongr, hrec]
  rw [hswap, hpick n i x] at hsum
  exact hsum

/-- **Keyhole Contour Constant Identity**:
    `(-((2*pi)*i)) / (2*pi)^2 = 1 / ((2*pi)*i)` cleanly matching Boutillier-de Tiliere (2011) Eq. (5)
    with `+(1/(2*pi*i)) int_{d_{x,y}}`! -/
theorem keyhole_constant_eq (pi : F) (hpi : pi ≠ 0) :
    (-(((1 + 1) * pi) * CField.imag)) / (((1 + 1) * pi) * ((1 + 1) * pi)) =
      (1 : F) / (((1 + 1) * pi) * CField.imag) := by
  have h2pi : (1 + 1) * pi ≠ 0 := CField.mul_ne_zero CField.two_ne_zero hpi
  have him : (CField.imag : F) ≠ 0 := fun h =>
    CField.one_ne_zero (by
      have hs := (CField.imag_sq (α := F))
      rw [h, zero_mul] at hs
      rw [← neg_neg (1 : F), ← hs, neg_zero])
  have hden : ((1 + 1) * pi) * CField.imag ≠ 0 := CField.mul_ne_zero h2pi him
  rw [CField.div_eq_div_iff (CField.mul_ne_zero h2pi h2pi) hden]
  have hL : (-(((1 + 1) * pi) * CField.imag)) * (((1 + 1) * pi) * CField.imag) =
      (((1 + 1) * pi) * ((1 + 1) * pi)) * (-(CField.imag * CField.imag)) := by
    rw [neg_mul, mul_neg]
    congr 1; ac_rfl
  rw [hL, CField.imag_sq, neg_neg, mul_one, one_mul]

end SingleDecoration


/-! ## Part VII: Exact `Z[i]` 12x12 Pythagorean Critical Fisher Graph Certificates -/

namespace Pythagorean12x12

open GaussInt

def c_uz : Fin 4 → GaussInt
  | 0 => ⟨4, -3⟩ | 1 => ⟨4, 3⟩ | 2 => ⟨3, 4⟩ | 3 => ⟨-3, 4⟩

def c_uw : Fin 4 → GaussInt
  | 0 => ⟨4, 3⟩ | 1 => ⟨3, 4⟩ | 2 => ⟨-3, 4⟩ | 3 => ⟨-4, 3⟩

theorem pythagorean_weights_unit :
    ∀ k : Fin 4,
      (c_uz k).re * (c_uz k).re + (c_uz k).im * (c_uz k).im = 25 ∧
      (c_uw k).re * (c_uw k).re + (c_uw k).im * (c_uw k).im = 25 := by
  decide

theorem pythagorean_cot_exact :
    imag * (c_uw 0 + c_uz 0) * ⟨3, 0⟩ = ⟨4, 0⟩ * (c_uw 0 - c_uz 0) ∧
    imag * (c_uw 1 + c_uz 1) * ⟨1, 0⟩ = ⟨7, 0⟩ * (c_uw 1 - c_uz 1) := by
  decide

/-- Flat pattern-matched `3 * K(zSgn, wSgn)` for fast kernel reduction. -/
def kScaledInt (zSgn wSgn : Int) (r c : Fin 12) : Int :=
  match r.val, c.val with
  | 2, 0 => 3 | 0, 2 => -3
  | 0, 1 => 3 | 1, 0 => -3
  | 1, 2 => 3 | 2, 1 => -3
  | 1, 3 => 3 | 3, 1 => -3
  | 5, 3 => 3 | 3, 5 => -3
  | 3, 4 => 3 | 4, 3 => -3
  | 4, 5 => 3 | 5, 4 => -3
  | 4, 6 => 3 | 6, 4 => -3
  | 8, 6 => 3 | 6, 8 => -3
  | 6, 7 => 3 | 7, 6 => -3
  | 7, 8 => 3 | 8, 7 => -3
  | 7, 9 => 3 | 9, 7 => -3
  | 11, 9 => 3 | 9, 11 => -3
  | 9, 10 => 3 | 10, 9 => -3
  | 10, 11 => 3 | 11, 10 => -3
  | 10, 0 => -3 | 0, 10 => 3
  | 2, 8 => -4 * zSgn | 8, 2 => 4 * zSgn
  | 5, 11 => -21 * wSgn | 11, 5 => 21 * wSgn
  | _, _ => 0

def nullVec11 : Fin 12 → GaussInt
  | 0 => ⟨-4, -3⟩ | 1 => ⟨4, -3⟩ | 2 => ⟨0, -6⟩
  | 3 => ⟨-4, 3⟩  | 4 => ⟨3, -4⟩ | 5 => ⟨-1, -1⟩
  | 6 => ⟨-3, 4⟩  | 7 => ⟨-3, -4⟩ | 8 => ⟨-6, 0⟩
  | 9 => ⟨3, 4⟩   | 10 => ⟨-4, -3⟩ | 11 => ⟨-1, 1⟩

def invKm1Row : Fin 12 → Array Int
  | 0 => #[0, -24, 24, -24, -31, -7, -17, -49, -18, 1, -48, 1]
  | 1 => #[24, 0, -24, -48, 1, 1, -49, -17, -18, -31, -24, -7]
  | 2 => #[-24, 24, 0, -24, 18, -6, -18, -18, -36, 18, -24, -6]
  | 3 => #[24, 48, 24, 0, -49, -1, 1, -31, 18, -17, -24, 7]
  | 4 => #[31, -1, -18, 49, 0, 1, -48, -24, -24, -24, -17, 7]
  | 5 => #[7, -1, 6, 1, -1, 0, 1, -7, -6, 7, 7, 14]
  | 6 => #[17, 49, 18, -1, 48, -1, 0, -24, 24, -24, -31, -7]
  | 7 => #[49, 17, 18, 31, 24, 7, 24, 0, -24, -48, 1, 1]
  | 8 => #[18, 18, 36, -18, 24, 6, -24, 24, 0, -24, 18, -6]
  | 9 => #[-1, 31, -18, 17, 24, -7, 24, 48, 24, 0, -49, -1]
  | 10 => #[48, 24, 24, 24, 17, -7, 31, -1, -18, 49, 0, 1]
  | 11 => #[-1, 7, 6, -7, -7, -14, 7, -1, 6, 1, -1, 0]

def sum12 (f : Fin 12 → Int) : Int :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11

def sum12G (f : Fin 12 → GaussInt) : GaussInt :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11

/-- Sparse column dot product `(B_row) * (3 K(-1, 1))_col` using the <= 3 nonzeros per column! -/
def checkInvCol (row : Array Int) (c : Fin 12) : Int :=
  let a (i : Nat) := row[i]!
  match c.val with
  | 0  => a 2 * 3 + a 1 * (-3) + a 10 * (-3)
  | 1  => a 0 * 3 + a 2 * (-3) + a 3 * (-3)
  | 2  => a 1 * 3 + a 0 * (-3) + a 8 * (-4)
  | 3  => a 1 * 3 + a 5 * 3 + a 4 * (-3)
  | 4  => a 3 * 3 + a 5 * (-3) + a 6 * (-3)
  | 5  => a 4 * 3 + a 3 * (-3) + a 11 * 21
  | 6  => a 4 * 3 + a 8 * 3 + a 7 * (-3)
  | 7  => a 6 * 3 + a 8 * (-3) + a 9 * (-3)
  | 8  => a 7 * 3 + a 6 * (-3) + a 2 * 4
  | 9  => a 7 * 3 + a 11 * 3 + a 10 * (-3)
  | 10 => a 9 * 3 + a 11 * (-3) + a 0 * 3
  | 11 => a 10 * 3 + a 9 * (-3) + a 5 * (-21)
  | _  => 0

theorem pythagorean_12x12_spectral_cert :
    (∀ r c : Fin 12, kScaledInt 1 1 r c = -(kScaledInt 1 1 c r)) ∧
    (nullVec11 0 ≠ 0) ∧
    (∀ r : Fin 12, sum12G (fun c => ofInt (kScaledInt 1 1 r c) * nullVec11 c) = 0) ∧
    (∀ r c : Fin 12, checkInvCol (invKm1Row r) c = (if r = c then 288 else 0)) ∧
    (∀ r c : Fin 12, checkInvCol (invKm1Row r) c =
      sum12 (fun m => (invKm1Row r)[m.val]! * kScaledInt (-1) 1 m c)) := by
  decide

structure GRat where
  num : GaussInt
  den : GaussInt
  deriving DecidableEq, Inhabited

namespace GRat
def ofG (a : GaussInt) : GRat := ⟨a, 1⟩
def add (a b : GRat) : GRat :=
  if a.num == ⟨0, 0⟩ then b
  else if b.num == ⟨0, 0⟩ then a
  else ⟨a.num * b.den + b.num * a.den, a.den * b.den⟩
def sub (a b : GRat) : GRat :=
  if b.num == ⟨0, 0⟩ then a
  else if a.num == ⟨0, 0⟩ then ⟨-b.num, b.den⟩
  else ⟨a.num * b.den - b.num * a.den, a.den * b.den⟩
def neg (a : GRat) : GRat := ⟨-a.num, a.den⟩
def mul (a b : GRat) : GRat :=
  if a.num == ⟨0, 0⟩ || b.num == ⟨0, 0⟩ then ⟨⟨0, 0⟩, 1⟩
  else ⟨a.num * b.num, a.den * b.den⟩
def div (a b : GRat) : GRat :=
  if a.num == ⟨0, 0⟩ then ⟨⟨0, 0⟩, 1⟩
  else ⟨a.num * b.den, a.den * b.num⟩
def eqv (a b : GRat) : Bool := a.num * b.den == b.num * a.den

instance : Add GRat := ⟨add⟩
instance : Sub GRat := ⟨sub⟩
instance : Neg GRat := ⟨neg⟩
instance : Mul GRat := ⟨mul⟩
instance : Div GRat := ⟨div⟩
end GRat

def sum12GRat (f : Fin 12 → GRat) : GRat :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11

def pythagoreanWronskianCheck : Bool :=
  let five := GRat.ofG ⟨5, 0⟩
  let lam : GRat := ⟨⟨1, 2⟩, ⟨3, 0⟩⟩
  let uz (k : Fin 4) : GRat := GRat.ofG (c_uz k) / five
  let uw (k : Fin 4) : GRat := GRat.ofG (c_uw k) / five
  let stepF (u l : GRat) : GRat := (u * u + l) / (u * u - l)
  let dlogF (u l : GRat) : GRat := (GRat.ofG ⟨2, 0⟩ * (u * u)) / ((u * u) * (u * u) - l * l)
  let z := GRat.ofG 1 / (stepF (uz 0) lam * stepF (uw 0) lam)
  let w := GRat.ofG 1 / (stepF (uz 1) lam * stepF (uw 1) lam)
  let iz := GRat.ofG 1 / z
  let iw := GRat.ofG 1 / w
  let fFor (l : GRat) (i : Fin 12) : GRat :=
    let uzk := uz (Fin.ofNat 4 (i.val / 3))
    let uwk := uw (Fin.ofNat 4 (i.val / 3))
    match i.val % 3 with
    | 0 => -(uzk / (uzk * uzk - l))
    | 1 => uwk / (uwk * uwk - l)
    | _ => uwk / (uwk * uwk - l) - uzk / (uzk * uzk - l)
  let nu0 : GRat := ⟨⟨4, 0⟩, ⟨3, 0⟩⟩
  let nu1 : GRat := GRat.ofG ⟨7, 0⟩
  let kEntry (r c : Fin 12) : GRat :=
    let base := kScaledInt 0 0 r c
    let b := if base == 0 then GRat.ofG 0 else GRat.ofG (ofInt base) / GRat.ofG ⟨3, 0⟩
    if r.val == 2 && c.val == 8 then b - nu0 * iz
    else if r.val == 8 && c.val == 2 then b + nu0 * z
    else if r.val == 5 && c.val == 11 then b - nu1 * iw
    else if r.val == 11 && c.val == 5 then b + nu1 * w
    else b
  let kerR := (List.finRange 12).all fun r =>
    GRat.eqv (sum12GRat (fun c => kEntry r c * fFor lam c)) (GRat.ofG 0)
  let kerL := (List.finRange 12).all fun c =>
    GRat.eqv (sum12GRat (fun r => fFor (-lam) r * kEntry r c)) (GRat.ofG 0)
  let wy := (fFor (-lam) 5 * (nu1 * iw) * fFor lam 11) + (fFor (-lam) 11 * (nu1 * w) * fFor lam 5)
  let wx := (fFor (-lam) 2 * (nu0 * iz) * fFor lam 8) + (fFor (-lam) 8 * (nu0 * z) * fFor lam 2)
  let dlogz := -(dlogF (uz 0) lam + dlogF (uw 0) lam)
  let dlogw := -(dlogF (uz 1) lam + dlogF (uw 1) lam)
  kerR && kerL && GRat.eqv wy (-dlogz) && GRat.eqv wx dlogw

theorem pythagorean_12x12_wronskian_cert : pythagoreanWronskianCheck = true := by
  decide

end Pythagorean12x12

end KasteleynFisher
