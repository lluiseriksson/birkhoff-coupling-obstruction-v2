/-
  BirkhoffCore.lean
  Standalone zero-Mathlib Lean 4.36.0 core for:
    (1) Linearly ordered field interface OrdField (extending Lean.Grind.Field)
        with constructive exact-rational consistency witness QRat
    (2) Projective cross-ratio R_A, two-sided blindness, and Exact Gauge Equivalence Classification
    (3) Complete Square-Root-Free Algebraic Birkhoff-Bushell Contraction Theorem
        via the master sum-of-squares polynomial identity, exact hyperbolic-tangent contraction,
        and constructive image-cone diameter sharpness
    (4) Tensor-Product Multiplicativity of Projective Cross-Ratios and Diameters
    (5) Finite-Index Real and Complex Collatz-Wielandt Spectral-Radius Domination
-/

namespace BirkhoffObstruction

/-- Linearly ordered commutative field extending Lean 4 core's `Lean.Grind.Field`. -/
class OrdField (F : Type) extends Lean.Grind.Field F, LT F, LE F where
  le_iff_lt_or_eq : ∀ a b : F, a ≤ b ↔ a < b ∨ a = b
  zero_lt_one : (0 : F) < 1
  lt_irrefl : ∀ a : F, ¬ (a < a)
  lt_trans : ∀ {a b c : F}, a < b → b < c → a < c
  lt_total : ∀ a b : F, a < b ∨ a = b ∨ b < a
  add_lt_add_left : ∀ {a b : F}, a < b → ∀ c : F, c + a < c + b
  mul_pos : ∀ {a b : F}, (0 : F) < a → (0 : F) < b → (0 : F) < a * b

section FieldLemmas

variable {F : Type} [OrdField F]

theorem lt_asymm_f {a b : F} (h1 : a < b) (h2 : b < a) : False :=
  OrdField.lt_irrefl a (OrdField.lt_trans h1 h2)

theorem ne_of_lt_f {a b : F} (h : a < b) : a ≠ b :=
  fun heq => OrdField.lt_irrefl a (heq ▸ h)

theorem ne_of_gt_f {a b : F} (h : b < a) : a ≠ b :=
  fun heq => OrdField.lt_irrefl b (heq ▸ h)

theorem le_refl_f (a : F) : a ≤ a := (OrdField.le_iff_lt_or_eq a a).mpr (Or.inr rfl)
theorem le_of_lt_f {a b : F} (h : a < b) : a ≤ b := (OrdField.le_iff_lt_or_eq a b).mpr (Or.inl h)

theorem le_trans_f {a b c : F} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  rcases (OrdField.le_iff_lt_or_eq a b).mp h1 with h1 | rfl
  · rcases (OrdField.le_iff_lt_or_eq b c).mp h2 with h2 | rfl
    · exact le_of_lt_f (OrdField.lt_trans h1 h2)
    · exact le_of_lt_f h1
  · exact h2

theorem lt_of_le_of_lt_f {a b c : F} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rcases (OrdField.le_iff_lt_or_eq a b).mp h1 with h1 | rfl
  · exact OrdField.lt_trans h1 h2
  · exact h2

theorem lt_of_lt_of_le_f {a b c : F} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rcases (OrdField.le_iff_lt_or_eq b c).mp h2 with h2 | rfl
  · exact OrdField.lt_trans h1 h2
  · exact h1

theorem le_antisymm_f {a b : F} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  rcases (OrdField.le_iff_lt_or_eq a b).mp h1 with h1 | rfl
  · rcases (OrdField.le_iff_lt_or_eq b a).mp h2 with h2 | rfl
    · exact False.elim (lt_asymm_f h1 h2)
    · rfl
  · rfl

theorem le_total_f (a b : F) : a ≤ b ∨ b ≤ a := by
  rcases OrdField.lt_total a b with h | rfl | h
  · exact Or.inl (le_of_lt_f h)
  · exact Or.inl (le_refl_f a)
  · exact Or.inr (le_of_lt_f h)

theorem add_lt_add_right_f {a b : F} (h : a < b) (c : F) : a + c < b + c := by
  have h1 := OrdField.add_lt_add_left h c
  have e1 : c + a = a + c := by grind
  have e2 : c + b = b + c := by grind
  rw [e1, e2] at h1; exact h1

theorem add_le_add_left_f {a b : F} (h : a ≤ b) (c : F) : c + a ≤ c + b := by
  rcases (OrdField.le_iff_lt_or_eq a b).mp h with h | rfl
  · exact le_of_lt_f (OrdField.add_lt_add_left h c)
  · exact le_refl_f _

theorem add_le_add_right_f {a b : F} (h : a ≤ b) (c : F) : a + c ≤ b + c := by
  rcases (OrdField.le_iff_lt_or_eq a b).mp h with h | rfl
  · exact le_of_lt_f (add_lt_add_right_f h c)
  · exact le_refl_f _

theorem add_le_add_f {a b c d : F} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans_f (add_le_add_right_f h1 c) (add_le_add_left_f h2 b)

theorem add_lt_add_f {a b c d : F} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  OrdField.lt_trans (add_lt_add_right_f h1 c) (OrdField.add_lt_add_left h2 b)

theorem add_pos_f {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b) : (0 : F) < a + b := by
  have h := add_lt_add_f ha hb
  have e : (0 : F) + 0 = 0 := by grind
  rw [e] at h; exact h

theorem add_nonneg_f {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) ≤ b) : (0 : F) ≤ a + b := by
  have h := add_le_add_f ha hb
  have e : (0 : F) + 0 = 0 := by grind
  rw [e] at h; exact h

theorem sub_pos_of_lt_f {a b : F} (h : a < b) : (0 : F) < b - a := by
  have h1 := add_lt_add_right_f h (-a)
  have e1 : a + -a = (0 : F) := by grind
  have e2 : b + -a = b - a := by grind
  rw [e1, e2] at h1; exact h1

theorem lt_of_sub_pos_f {a b : F} (h : (0 : F) < b - a) : a < b := by
  have h1 := add_lt_add_right_f h a
  have e1 : (0 : F) + a = a := by grind
  have e2 : (b - a) + a = b := by grind
  rw [e1, e2] at h1; exact h1

theorem sub_nonneg_of_le_f {a b : F} (h : a ≤ b) : (0 : F) ≤ b - a := by
  rcases (OrdField.le_iff_lt_or_eq a b).mp h with h | rfl
  · exact le_of_lt_f (sub_pos_of_lt_f h)
  · have e : a - a = (0 : F) := by grind
    rw [e]; exact le_refl_f 0

theorem le_of_sub_nonneg_f {a b : F} (h : (0 : F) ≤ b - a) : a ≤ b := by
  rcases (OrdField.le_iff_lt_or_eq 0 (b - a)).mp h with h | h
  · exact le_of_lt_f (lt_of_sub_pos_f h)
  · have e : a = b := by grind
    rw [e]; exact le_refl_f b

theorem neg_lt_neg_f {a b : F} (h : a < b) : -b < -a := by
  apply lt_of_sub_pos_f
  have e : -a - -b = b - a := by grind
  rw [e]; exact sub_pos_of_lt_f h

theorem neg_pos_of_neg_f {a : F} (h : a < 0) : (0 : F) < -a := by
  have h1 := neg_lt_neg_f h
  have e : -(0 : F) = 0 := by grind
  rw [e] at h1; exact h1

theorem mul_nonneg_f {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) ≤ b) : (0 : F) ≤ a * b := by
  rcases (OrdField.le_iff_lt_or_eq 0 a).mp ha with ha | ha
  · rcases (OrdField.le_iff_lt_or_eq 0 b).mp hb with hb | hb
    · exact le_of_lt_f (OrdField.mul_pos ha hb)
    · have e : a * b = 0 := by grind
      rw [e]; exact le_refl_f 0
  · have e : a * b = 0 := by grind
    rw [e]; exact le_refl_f 0

theorem mul_lt_mul_of_pos_right_f {a b c : F} (h : a < b) (hc : (0 : F) < c) : a * c < b * c := by
  apply lt_of_sub_pos_f
  have e : b * c - a * c = (b - a) * c := by grind
  rw [e]; exact OrdField.mul_pos (sub_pos_of_lt_f h) hc

theorem mul_lt_mul_of_pos_left_f {a b c : F} (h : a < b) (hc : (0 : F) < c) : c * a < c * b := by
  have e1 : c * a = a * c := by grind
  have e2 : c * b = b * c := by grind
  rw [e1, e2]; exact mul_lt_mul_of_pos_right_f h hc

theorem mul_le_mul_of_nonneg_right_f {a b c : F} (h : a ≤ b) (hc : (0 : F) ≤ c) : a * c ≤ b * c := by
  apply le_of_sub_nonneg_f
  have e : b * c - a * c = (b - a) * c := by grind
  rw [e]; exact mul_nonneg_f (sub_nonneg_of_le_f h) hc

theorem mul_le_mul_of_nonneg_left_f {a b c : F} (h : a ≤ b) (hc : (0 : F) ≤ c) : c * a ≤ c * b := by
  have e1 : c * a = a * c := by grind
  have e2 : c * b = b * c := by grind
  rw [e1, e2]; exact mul_le_mul_of_nonneg_right_f h hc

theorem mul_le_mul_f {a b c d : F} (h1 : a ≤ b) (h2 : c ≤ d) (hc : (0 : F) ≤ c) (hb : (0 : F) ≤ b) :
    a * c ≤ b * d :=
  le_trans_f (mul_le_mul_of_nonneg_right_f h1 hc) (mul_le_mul_of_nonneg_left_f h2 hb)

theorem sq_nonneg_f (a : F) : (0 : F) ≤ a * a := by
  rcases OrdField.lt_total (0 : F) a with h | h | h
  · exact le_of_lt_f (OrdField.mul_pos h h)
  · have e : a * a = 0 := by grind
    rw [e]; exact le_refl_f 0
  · have hn := neg_pos_of_neg_f h
    have e : a * a = (-a) * (-a) := by grind
    rw [e]; exact le_of_lt_f (OrdField.mul_pos hn hn)

theorem le_of_sq_le_sq_f {x y : F} (hy : (0 : F) ≤ y) (hsq : x * x ≤ y * y) : x ≤ y := by
  rcases OrdField.lt_total x y with hlt | rfl | hgt
  · exact le_of_lt_f hlt
  · exact le_refl_f x
  · exfalso
    have hx : (0 : F) < x := lt_of_le_of_lt_f hy hgt
    have h1 := mul_lt_mul_of_pos_right_f hgt hx
    have h2 := mul_le_mul_of_nonneg_left_f (le_of_lt_f hgt) hy
    exact OrdField.lt_irrefl (y * y) (lt_of_lt_of_le_f (lt_of_le_of_lt_f h2 h1) hsq)

theorem lt_of_sq_lt_sq_f {x y : F} (hy : (0 : F) ≤ y) (hsq : x * x < y * y) : x < y := by
  rcases OrdField.lt_total x y with hlt | rfl | hgt
  · exact hlt
  · exact False.elim (OrdField.lt_irrefl _ hsq)
  · exfalso
    have hx : (0 : F) < x := lt_of_le_of_lt_f hy hgt
    have h1 := mul_lt_mul_of_pos_right_f hgt hx
    have h2 := mul_le_mul_of_nonneg_left_f (le_of_lt_f hgt) hy
    exact OrdField.lt_irrefl (y * y) (OrdField.lt_trans (lt_of_le_of_lt_f h2 h1) hsq)

theorem inv_pos_f {a : F} (ha : (0 : F) < a) : (0 : F) < a⁻¹ := by
  rcases OrdField.lt_total (0 : F) a⁻¹ with h | h | h
  · exact h
  · exfalso
    have hne : a ≠ 0 := ne_of_gt_f ha
    have : (1 : F) = 0 := by grind
    exact OrdField.lt_irrefl (0 : F) (Eq.subst (motive := fun x => (0 : F) < x) this OrdField.zero_lt_one)
  · exfalso
    have hne : a ≠ 0 := ne_of_gt_f ha
    have hp := OrdField.mul_pos ha (neg_pos_of_neg_f h)
    have he : a * -a⁻¹ = -1 := by grind
    rw [he] at hp
    have h0 := add_pos_f OrdField.zero_lt_one hp
    have he2 : (1 : F) + -1 = 0 := by grind
    rw [he2] at h0
    exact OrdField.lt_irrefl 0 h0

theorem div_pos_f {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b) : (0 : F) < a / b := by
  have e : a / b = a * b⁻¹ := by grind
  rw [e]; exact OrdField.mul_pos ha (inv_pos_f hb)

theorem div_le_iff_f {a b c : F} (hb : (0 : F) < b) : a / b ≤ c ↔ a ≤ c * b := by
  have hne : b ≠ 0 := ne_of_gt_f hb
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right_f h (le_of_lt_f hb)
    have e : a / b * b = a := by grind
    rw [e] at h1; exact h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right_f h (le_of_lt_f (inv_pos_f hb))
    have e1 : a * b⁻¹ = a / b := by grind
    have e2 : c * b * b⁻¹ = c := by grind
    rw [e1, e2] at h1; exact h1

theorem le_div_iff_f {a b c : F} (hc : (0 : F) < c) : a ≤ b / c ↔ a * c ≤ b := by
  have hne : c ≠ 0 := ne_of_gt_f hc
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right_f h (le_of_lt_f hc)
    have e : b / c * c = b := by grind
    rw [e] at h1; exact h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right_f h (le_of_lt_f (inv_pos_f hc))
    have e1 : a * c * c⁻¹ = a := by grind
    have e2 : b * c⁻¹ = b / c := by grind
    rw [e1, e2] at h1; exact h1

theorem div_lt_iff_f {a b c : F} (hb : (0 : F) < b) : a / b < c ↔ a < c * b := by
  have hne : b ≠ 0 := ne_of_gt_f hb
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right_f h hb
    have e : a / b * b = a := by grind
    rw [e] at h1; exact h1
  · intro h
    have h1 := mul_lt_mul_of_pos_right_f h (inv_pos_f hb)
    have e1 : a * b⁻¹ = a / b := by grind
    have e2 : c * b * b⁻¹ = c := by grind
    rw [e1, e2] at h1; exact h1

theorem lt_div_iff_f {a b c : F} (hc : (0 : F) < c) : a < b / c ↔ a * c < b := by
  have hne : c ≠ 0 := ne_of_gt_f hc
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right_f h hc
    have e : b / c * c = b := by grind
    rw [e] at h1; exact h1
  · intro h
    have h1 := mul_lt_mul_of_pos_right_f h (inv_pos_f hc)
    have e1 : a * c * c⁻¹ = a := by grind
    have e2 : b * c⁻¹ = b / c := by grind
    rw [e1, e2] at h1; exact h1

theorem div_le_div_iff_f {a b c d : F} (hb : (0 : F) < b) (hd : (0 : F) < d) :
    a / b ≤ c / d ↔ a * d ≤ c * b := by
  have hne_b : b ≠ 0 := ne_of_gt_f hb
  have hne_d : d ≠ 0 := ne_of_gt_f hd
  rw [div_le_iff_f hb]
  have e : c / d * b = (c * b) / d := by grind
  rw [e, le_div_iff_f hd]

theorem div_lt_div_iff_f {a b c d : F} (hb : (0 : F) < b) (hd : (0 : F) < d) :
    a / b < c / d ↔ a * d < c * b := by
  have hne_b : b ≠ 0 := ne_of_gt_f hb
  have hne_d : d ≠ 0 := ne_of_gt_f hd
  rw [div_lt_iff_f hb]
  have e : c / d * b = (c * b) / d := by grind
  rw [e, lt_div_iff_f hd]

theorem two_pos_f : (0 : F) < 2 := by
  have e : (2 : F) = 1 + 1 := by grind
  rw [e]; exact add_pos_f OrdField.zero_lt_one OrdField.zero_lt_one

theorem four_pos_f : (0 : F) < 4 := by
  have e : (4 : F) = 2 * 2 := by grind
  rw [e]; exact OrdField.mul_pos two_pos_f two_pos_f

theorem div_eq_div_iff_f {a b c d : F} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b = c / d ↔ a * d = c * b := by
  constructor
  · intro h
    have h1 := congrArg (fun z => z * b * d) h
    have e1 : a / b * b * d = a * d := by grind
    have e2 : c / d * b * d = c * b := by grind
    rw [e1, e2] at h1; exact h1
  · intro h
    have h1 := congrArg (fun z => z * b⁻¹ * d⁻¹) h
    have e1 : a * d * b⁻¹ * d⁻¹ = a / b := by grind
    have e2 : c * b * b⁻¹ * d⁻¹ = c / d := by grind
    rw [e1, e2] at h1; exact h1

theorem div_mul_div_f {a b c d : F} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  have hbd : b * d ≠ 0 := by intro h; exact hb (by grind)
  have h1 : (a / b) * (c / d) * (b * d) = a * c := by grind
  have h2 : (a * c) / (b * d) * (b * d) = a * c := by grind
  have h3 := congrArg (fun z => z * (b * d)⁻¹) (h1.trans h2.symm)
  have e1 : (a / b) * (c / d) * (b * d) * (b * d)⁻¹ = (a / b) * (c / d) := by grind
  have e2 : (a * c) / (b * d) * (b * d) * (b * d)⁻¹ = (a * c) / (b * d) := by grind
  rw [e1, e2] at h3; exact h3

def natF : Nat → F
  | 0 => 0
  | n + 1 => natF n + 1

theorem natF_nonneg : ∀ n : Nat, (0 : F) ≤ natF n
  | 0 => le_refl_f 0
  | n + 1 => add_nonneg_f (natF_nonneg n) (le_of_lt_f OrdField.zero_lt_one)

theorem pow_pos_f {a : F} (ha : (0 : F) < a) : ∀ n : Nat, (0 : F) < a ^ n
  | 0 => by have e : a ^ 0 = (1 : F) := Lean.Grind.Semiring.pow_zero a; rw [e]; exact OrdField.zero_lt_one
  | n + 1 => by
      have e : a ^ (n + 1) = a ^ n * a := Lean.Grind.Semiring.pow_succ a n
      rw [e]; exact OrdField.mul_pos (pow_pos_f ha n) ha

theorem pow_nonneg_f {a : F} (ha : (0 : F) ≤ a) : ∀ n : Nat, (0 : F) ≤ a ^ n
  | 0 => by have e : a ^ 0 = (1 : F) := Lean.Grind.Semiring.pow_zero a; rw [e]; exact le_of_lt_f OrdField.zero_lt_one
  | n + 1 => by
      have e : a ^ (n + 1) = a ^ n * a := Lean.Grind.Semiring.pow_succ a n
      rw [e]; exact mul_nonneg_f (pow_nonneg_f ha n) ha

theorem pow_mul_f (a b : F) : ∀ n : Nat, (a * b) ^ n = a ^ n * b ^ n
  | 0 => by rw [Lean.Grind.Semiring.pow_zero, Lean.Grind.Semiring.pow_zero, Lean.Grind.Semiring.pow_zero]; grind
  | n + 1 => by
      have ih := pow_mul_f a b n
      have e1 : (a * b) ^ (n + 1) = (a * b) ^ n * (a * b) := Lean.Grind.Semiring.pow_succ (a * b) n
      have e2 : a ^ (n + 1) = a ^ n * a := Lean.Grind.Semiring.pow_succ a n
      have e3 : b ^ (n + 1) = b ^ n * b := Lean.Grind.Semiring.pow_succ b n
      rw [e1, e2, e3, ih]; grind

theorem pow_ne_zero_f {b : F} (hb : b ≠ 0) : ∀ n : Nat, b ^ n ≠ 0
  | 0 => by rw [Lean.Grind.Semiring.pow_zero]; exact fun h => ne_of_lt_f OrdField.zero_lt_one h.symm
  | k + 1 => by
      rw [Lean.Grind.Semiring.pow_succ]
      have ih := pow_ne_zero_f hb k
      intro h; exact ih (by grind)

theorem pow_div_f {a b : F} (hb : b ≠ 0) : ∀ n : Nat, (a / b) ^ n = a ^ n / b ^ n
  | 0 => by rw [Lean.Grind.Semiring.pow_zero, Lean.Grind.Semiring.pow_zero, Lean.Grind.Semiring.pow_zero]; grind
  | n + 1 => by
      rw [Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_succ,
          pow_div_f (a := a) hb n]
      exact div_mul_div_f (pow_ne_zero_f hb n) hb

theorem pow_add_f (a : F) (m : Nat) : ∀ n : Nat, a ^ (m + n) = a ^ m * a ^ n
  | 0 => by rw [Nat.add_zero, Lean.Grind.Semiring.pow_zero]; grind
  | n + 1 => by
      have ih := pow_add_f a m n
      have e1 : a ^ (m + (n + 1)) = a ^ (m + n) * a := by
        rw [Nat.add_succ]; exact Lean.Grind.Semiring.pow_succ a (m + n)
      have e2 : a ^ (n + 1) = a ^ n * a := Lean.Grind.Semiring.pow_succ a n
      rw [e1, e2, ih]; grind

theorem pow_mono_le_f {a b : F} (ha : (0 : F) ≤ a) (hab : a ≤ b) : ∀ n : Nat, a ^ n ≤ b ^ n
  | 0 => by rw [Lean.Grind.Semiring.pow_zero, Lean.Grind.Semiring.pow_zero]; exact le_refl_f 1
  | n + 1 => by
      have e1 : a ^ (n + 1) = a ^ n * a := Lean.Grind.Semiring.pow_succ a n
      have e2 : b ^ (n + 1) = b ^ n * b := Lean.Grind.Semiring.pow_succ b n
      rw [e1, e2]
      exact mul_le_mul_f (pow_mono_le_f ha hab n) hab ha (pow_nonneg_f (le_trans_f ha hab) n)

theorem pow_mono_lt_f {a b : F} (ha : (0 : F) < a) (hab : a < b) : ∀ n : Nat, 1 ≤ n → a ^ n < b ^ n
  | 0, h => absurd h (by omega)
  | 1, _ => by
      have e1 : a ^ 1 = a := by grind
      have e2 : b ^ 1 = b := by grind
      rw [e1, e2]; exact hab
  | n + 2, _ => by
      have ih := pow_mono_lt_f ha hab (n + 1) (by omega)
      have hb : (0 : F) < b := OrdField.lt_trans ha hab
      have e1 : a ^ (n + 2) = a ^ (n + 1) * a := Lean.Grind.Semiring.pow_succ a (n + 1)
      have e2 : b ^ (n + 2) = b ^ (n + 1) * b := Lean.Grind.Semiring.pow_succ b (n + 1)
      rw [e1, e2]
      exact OrdField.lt_trans (mul_lt_mul_of_pos_right_f ih ha)
        (mul_lt_mul_of_pos_left_f hab (pow_pos_f hb (n + 1)))

/-- Bernoulli's inequality over any ordered field: 1 + natF n * x ≤ (1 + x)^n for x ≥ 0. -/
theorem bernoulli_ineq_f {x : F} (hx : (0 : F) ≤ x) :
    ∀ n : Nat, (1 : F) + natF n * x ≤ (1 + x) ^ n
  | 0 => by
      simp only [natF]
      rw [Lean.Grind.Semiring.pow_zero]
      have e1 : (1 : F) + 0 * x = 1 := by grind
      rw [e1]; exact le_refl_f 1
  | n + 1 => by
      simp only [natF]
      have ih := bernoulli_ineq_f hx n
      have h1x : (0 : F) ≤ 1 + x := add_nonneg_f (le_of_lt_f OrdField.zero_lt_one) hx
      have hstep := mul_le_mul_of_nonneg_right_f ih h1x
      have hexp : (1 + natF n * x) * (1 + x) =
          1 + (natF n + 1) * x + natF n * (x * x) := by grind
      have hpow : (1 + x) ^ (n + 1) = (1 + x) ^ n * (1 + x) := Lean.Grind.Semiring.pow_succ (1 + x) n
      have hquad : (0 : F) ≤ natF n * (x * x) := mul_nonneg_f (natF_nonneg n) (sq_nonneg_f x)
      have hle : 1 + (natF n + 1) * x ≤ 1 + (natF n + 1) * x + natF n * (x * x) := by
        have := add_le_add_left_f hquad (1 + (natF n + 1) * x)
        have e : 1 + (natF n + 1) * x + 0 = 1 + (natF n + 1) * x := by grind
        rw [e] at this; exact this
      rw [hpow]; rw [hexp] at hstep
      exact le_trans_f hle hstep

-- Finite sums and products over Fin n
def finSum : {n : Nat} → (Fin n → F) → F
  | 0, _ => 0
  | _ + 1, f => finSum (fun i => f i.castSucc) + f (Fin.last _)

def finProd : {n : Nat} → (Fin n → F) → F
  | 0, _ => 1
  | _ + 1, f => finProd (fun i => f i.castSucc) * f (Fin.last _)

theorem finSum_congr {n : Nat} {f g : Fin n → F} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [finSum]; rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem finSum_add {n : Nat} (f g : Fin n → F) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => simp only [finSum]; grind
  | succ k ih => simp only [finSum]; rw [ih]; grind

theorem finSum_mul_left {n : Nat} (c : F) (f : Fin n → F) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp only [finSum]; grind
  | succ k ih => simp only [finSum]; rw [ih]; grind

theorem finSum_mul_right {n : Nat} (f : Fin n → F) (c : F) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero => simp only [finSum]; grind
  | succ k ih => simp only [finSum]; rw [ih]; grind

theorem finSum_le {n : Nat} {f g : Fin n → F} (h : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g := by
  induction n with
  | zero => exact le_refl_f 0
  | succ k ih => simp only [finSum]; exact add_le_add_f (ih (fun i => h i.castSucc)) (h (Fin.last k))

theorem finSum_nonneg {n : Nat} {f : Fin n → F} (h : ∀ i, (0 : F) ≤ f i) :
    (0 : F) ≤ finSum f := by
  induction n with
  | zero => exact le_refl_f 0
  | succ k ih => simp only [finSum]; exact add_nonneg_f (ih (fun i => h i.castSucc)) (h (Fin.last k))

theorem finSum_pos {n : Nat} (hn : 0 < n) {f : Fin n → F} (h : ∀ i, (0 : F) < f i) :
    (0 : F) < finSum f := by
  cases n with
  | zero => omega
  | succ k =>
      simp only [finSum]
      have h0 : (0 : F) ≤ finSum (fun i : Fin k => f i.castSucc) :=
        finSum_nonneg (fun i => le_of_lt_f (h i.castSucc))
      have h2 := add_le_add_right_f h0 (f (Fin.last k))
      have e : (0 : F) + f (Fin.last k) = f (Fin.last k) := by grind
      rw [e] at h2
      exact lt_of_lt_of_le_f (h (Fin.last k)) h2

theorem finProd_congr {n : Nat} {f g : Fin n → F} (h : ∀ i, f i = g i) :
    finProd f = finProd g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [finProd]; rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem finProd_mul {n : Nat} (f g : Fin n → F) :
    finProd (fun i => f i * g i) = finProd f * finProd g := by
  induction n with
  | zero => simp only [finProd]; grind
  | succ k ih => simp only [finProd]; rw [ih]; grind

theorem finProd_pos {n : Nat} {f : Fin n → F} (h : ∀ i, (0 : F) < f i) :
    (0 : F) < finProd f := by
  induction n with
  | zero => exact OrdField.zero_lt_one
  | succ k ih => simp only [finProd]; exact OrdField.mul_pos (ih (fun i => h i.castSucc)) (h (Fin.last k))

theorem finProd_nonneg {n : Nat} {f : Fin n → F} (h : ∀ i, (0 : F) ≤ f i) :
    (0 : F) ≤ finProd f := by
  induction n with
  | zero => exact le_of_lt_f OrdField.zero_lt_one
  | succ k ih => simp only [finProd]; exact mul_nonneg_f (ih (fun i => h i.castSucc)) (h (Fin.last k))

theorem finProd_div {n : Nat} {f g : Fin n → F} (hg : ∀ i, (0 : F) < g i) :
    finProd (fun i => f i / g i) = finProd f / finProd g := by
  induction n with
  | zero => simp only [finProd]; grind
  | succ k ih =>
      simp only [finProd]
      rw [ih (fun i => hg i.castSucc)]
      exact div_mul_div_f (ne_of_gt_f (finProd_pos (fun i => hg i.castSucc))) (ne_of_gt_f (hg (Fin.last k)))

theorem finProd_le {n : Nat} {f g : Fin n → F}
    (hf : ∀ i, (0 : F) ≤ f i) (hfg : ∀ i, f i ≤ g i) :
    finProd f ≤ finProd g := by
  induction n with
  | zero => exact le_refl_f 1
  | succ k ih =>
      simp only [finProd]
      have hpg : (0 : F) ≤ finProd (fun i : Fin k => g i.castSucc) :=
        finProd_nonneg (fun i => le_trans_f (hf i.castSucc) (hfg i.castSucc))
      exact mul_le_mul_f (ih (fun i => hf i.castSucc) (fun i => hfg i.castSucc))
        (hfg (Fin.last k)) (hf (Fin.last k)) hpg

theorem finProd_const {n : Nat} (c : F) : finProd (fun _ : Fin n => c) = c ^ n := by
  induction n with
  | zero => simp only [finProd]; grind
  | succ k ih => simp only [finProd]; rw [ih]; grind

/-! ## Section 1: Projective Cross-Ratio & Exact Two-Sided Gauge Classification -/

/-- Projective cross-ratio of a kernel A : X → X → F. -/
def crossRatio {X : Type} (A : X → X → F) (σ σ' τ τ' : X) : F :=
  (A σ τ * A σ' τ') / (A σ τ' * A σ' τ)

/-- Theorem 1 (Two-Sided Cross-Ratio Blindness):
    For any strictly positive kernel A and nowhere-zero diagonal factors u, v,
    R_{u A v} = R_A identically at every quadruple. -/
theorem crossRatio_twoSided {X : Type} (A : X → X → F) (u v : X → F)
    (hA : ∀ x y, (0 : F) < A x y) (hu : ∀ x, u x ≠ 0) (hv : ∀ x, v x ≠ 0)
    (σ σ' τ τ' : X) :
    crossRatio (fun x y => u x * A x y * v y) σ σ' τ τ' = crossRatio A σ σ' τ τ' := by
  unfold crossRatio
  have hA1 : A σ τ' ≠ 0 := ne_of_gt_f (hA σ τ')
  have hA2 : A σ' τ ≠ 0 := ne_of_gt_f (hA σ' τ)
  have h3 := hu σ; have h4 := hu σ'; have h5 := hv τ; have h6 := hv τ'
  have hd1 : u σ * A σ τ' * v τ' * (u σ' * A σ' τ * v τ) ≠ 0 := by intro h; exact hA1 (by grind)
  have hd2 : A σ τ' * A σ' τ ≠ 0 := by intro h; exact hA1 (by grind)
  rw [div_eq_div_iff_f hd1 hd2]; grind

/-- Corollary 1a (Source-Only Blindness): R_{w A} = R_A for nowhere-zero w. -/
theorem crossRatio_sourceWeighted {X : Type} (A : X → X → F) (w : X → F)
    (hA : ∀ x y, (0 : F) < A x y) (hw : ∀ x, w x ≠ 0) (σ σ' τ τ' : X) :
    crossRatio (fun x y => w x * A x y) σ σ' τ τ' = crossRatio A σ σ' τ τ' := by
  have h := crossRatio_twoSided A w (fun _ => (1 : F)) hA hw
    (fun _ => ne_of_gt_f OrdField.zero_lt_one) σ σ' τ τ'
  have heq : (fun x y => w x * A x y * (1 : F)) = (fun x y => w x * A x y) := by
    funext x y; grind
  rw [heq] at h; exact h

/-- Corollary 1b (Symmetrized Kernel Blindness): R_{s A s} = R_A for strictly positive s. -/
theorem crossRatio_symWeighted {X : Type} (A : X → X → F) (s : X → F)
    (hA : ∀ x y, (0 : F) < A x y) (hs : ∀ x, (0 : F) < s x) (σ σ' τ τ' : X) :
    crossRatio (fun x y => s x * A x y * s y) σ σ' τ τ' = crossRatio A σ σ' τ τ' :=
  crossRatio_twoSided A s s hA (fun x => ne_of_gt_f (hs x)) (fun x => ne_of_gt_f (hs x)) σ σ' τ τ'

/-- Theorem 2 (Exact Gauge Equivalence Classification of Cross-Ratio Blindness):
    For strictly positive kernels A, B on a nonempty set X (witnessed by x0),
    R_B ≡ R_A iff there exist strictly positive functions u, v : X → F_{>0}
    such that B(σ, τ) = u(σ) * A(σ, τ) * v(τ) everywhere. -/
theorem crossRatio_gauge_classify_iff {X : Type} (x0 : X) (A B : X → X → F)
    (hA : ∀ x y, (0 : F) < A x y) (hB : ∀ x y, (0 : F) < B x y) :
    (∀ σ σ' τ τ', crossRatio B σ σ' τ τ' = crossRatio A σ σ' τ τ') ↔
    (∃ u v : X → F, (∀ x, (0 : F) < u x) ∧ (∀ x, (0 : F) < v x) ∧
      ∀ σ τ, B σ τ = u σ * A σ τ * v τ) := by
  constructor
  · intro hR
    let u : X → F := fun σ => B σ x0 / A σ x0
    let v : X → F := fun τ => (B x0 τ * A x0 x0) / (A x0 τ * B x0 x0)
    refine ⟨u, v, ?_, ?_, ?_⟩
    · intro x; exact div_pos_f (hB x x0) (hA x x0)
    · intro x; exact div_pos_f (OrdField.mul_pos (hB x0 x) (hA x0 x0))
        (OrdField.mul_pos (hA x0 x) (hB x0 x0))
    · intro σ τ
      have h := hR σ x0 τ x0
      unfold crossRatio at h
      have h1 : A σ x0 ≠ 0 := ne_of_gt_f (hA σ x0)
      have h2 : A x0 τ ≠ 0 := ne_of_gt_f (hA x0 τ)
      have h3 : B σ x0 ≠ 0 := ne_of_gt_f (hB σ x0)
      have h4 : B x0 τ ≠ 0 := ne_of_gt_f (hB x0 τ)
      have h5 : B x0 x0 ≠ 0 := ne_of_gt_f (hB x0 x0)
      have h6 : A x0 x0 ≠ 0 := ne_of_gt_f (hA x0 x0)
      have hmul : (B σ τ * B x0 x0) * (A σ x0 * A x0 τ) = (A σ τ * A x0 x0) * (B σ x0 * B x0 τ) :=
        (div_eq_div_iff_f (ne_of_gt_f (OrdField.mul_pos (hB σ x0) (hB x0 τ)))
          (ne_of_gt_f (OrdField.mul_pos (hA σ x0) (hA x0 τ)))).mp h
      dsimp only [u, v]
      have hden : A σ x0 * (A x0 τ * B x0 x0) ≠ 0 :=
        ne_of_gt_f (OrdField.mul_pos (hA σ x0) (OrdField.mul_pos (hA x0 τ) (hB x0 x0)))
      have hrhs : B σ x0 / A σ x0 * A σ τ * (B x0 τ * A x0 x0 / (A x0 τ * B x0 x0)) =
          (B σ x0 * A σ τ * (B x0 τ * A x0 x0)) / (A σ x0 * (A x0 τ * B x0 x0)) := by
        have hm1 : B σ x0 / A σ x0 * A σ τ = (B σ x0 * A σ τ) / A σ x0 := by grind
        rw [hm1, div_mul_div_f h1 (ne_of_gt_f (OrdField.mul_pos (hA x0 τ) (hB x0 x0)))]
      rw [hrhs]
      have h1ne : (1 : F) ≠ 0 := ne_of_gt_f OrdField.zero_lt_one
      have hdiv1 : B σ τ = B σ τ / 1 := by grind
      rw [hdiv1, div_eq_div_iff_f h1ne hden]; grind
  · rintro ⟨u, v, hu, hv, hB_eq⟩ σ σ' τ τ'
    have hfun : B = fun x y => u x * A x y * v y := by funext x y; exact hB_eq x y
    rw [hfun]
    exact crossRatio_twoSided A u v hA (fun x => ne_of_gt_f (hu x)) (fun x => ne_of_gt_f (hv x)) σ σ' τ τ'

/-! ## Section 2: Complete Square-Root-Free Algebraic Birkhoff-Bushell Contraction Theorem -/

/-- Matrix-vector product on Fin n. -/
def matVec {n : Nat} (A : Fin n → Fin n → F) (x : Fin n → F) (i : Fin n) : F :=
  finSum (fun j => A i j * x j)

/-- Lemma 3 (Bilinear Cross-Ratio Inequality):
    If R_A ≤ Φ and a, b ≥ 0, then (Aa)_i (Ab)_j ≤ Φ (Aa)_j (Ab)_i for all i, j. -/
theorem bilinear_crossRatio_bound {n : Nat} (A : Fin n → Fin n → F) (Φ : F)
    (hA : ∀ i j, (0 : F) < A i j)
    (hΦ : ∀ i j k l, crossRatio A i j k l ≤ Φ)
    (a b : Fin n → F) (ha : ∀ k, (0 : F) ≤ a k) (hb : ∀ l, (0 : F) ≤ b l)
    (i j : Fin n) :
    matVec A a i * matVec A b j ≤ Φ * (matVec A a j * matVec A b i) := by
  unfold matVec
  rw [← finSum_mul_right, ← finSum_mul_right, ← finSum_mul_left]
  have hL : finSum (fun k => A i k * a k * finSum (fun l => A j l * b l)) =
      finSum (fun k => finSum (fun l => (A i k * A j l) * (a k * b l))) := by
    apply finSum_congr; intro k
    rw [← finSum_mul_left]
    apply finSum_congr; intro l; grind
  have hR : finSum (fun k => Φ * (A j k * a k * finSum (fun l => A i l * b l))) =
      finSum (fun k => finSum (fun l => Φ * (A i l * A j k) * (a k * b l))) := by
    apply finSum_congr; intro k
    rw [← finSum_mul_left, ← finSum_mul_left]
    apply finSum_congr; intro l; grind
  rw [hL, hR]
  apply finSum_le; intro k
  apply finSum_le; intro l
  have hcr := hΦ i j k l
  unfold crossRatio at hcr
  have hden : (0 : F) < A i l * A j k := OrdField.mul_pos (hA i l) (hA j k)
  have hcross : A i k * A j l ≤ Φ * (A i l * A j k) := (div_le_iff_f hden).mp hcr
  exact mul_le_mul_of_nonneg_right_f hcross (mul_nonneg_f (ha k) (hb l))

/-- Lemma 4 (Master Sum-of-Squares Polynomial Identity for Birkhoff Contraction):
    (qs+1)^2 (1+s^2 t)(1+q^2 t) - (q+s)^2 (1+q^2 s^2 t)(1+t)
      = (q^2 - 1)(s^2 - 1)(q s t - 1)^2. -/
theorem birkhoff_sos_identity (q s t : F) :
    (q * s + 1) ^ 2 * ((1 + s ^ 2 * t) * (1 + q ^ 2 * t)) -
    (q + s) ^ 2 * ((1 + q ^ 2 * s ^ 2 * t) * (1 + t)) =
    (q ^ 2 - 1) * (s ^ 2 - 1) * (q * s * t - 1) ^ 2 := by
  grind

/-- Lemma 5 (Homogeneous Birkhoff Ratio Bound — handles all boundary cases without 0/0). -/
theorem birkhoff_homogeneous_ratio {q s p_i q_i p_j q_j : F}
    (hq : (1 : F) ≤ q) (hs : (1 : F) ≤ s)
    (hpi : (0 : F) ≤ p_i) (hqi : (0 : F) ≤ q_i)
    (hpj : (0 : F) ≤ p_j) (hqj : (0 : F) ≤ q_j)
    (hsi : (0 : F) < p_i + q_i) (hsj : (0 : F) < p_j + q_j)
    (hcross : p_i * q_j ≤ s ^ 2 * (p_j * q_i)) :
    ((q_i + q ^ 2 * p_i) * (q_j + p_j)) / ((q_i + p_i) * (q_j + q ^ 2 * p_j)) ≤
      ((q * s + 1) / (q + s)) ^ 2 := by
  have hqpos : (0 : F) < q := lt_of_lt_of_le_f OrdField.zero_lt_one hq
  have hspos : (0 : F) < s := lt_of_lt_of_le_f OrdField.zero_lt_one hs
  have hqs_pos : (0 : F) < q + s := add_pos_f hqpos hspos
  have hq2_ge1 : (1 : F) ≤ q ^ 2 := by
    have e : q ^ 2 = q * q := by grind
    have e1 : (1 : F) * 1 = 1 := by grind
    rw [e, ← e1]
    exact mul_le_mul_f hq hq (le_of_lt_f OrdField.zero_lt_one) (le_of_lt_f hqpos)
  have hs2_ge1 : (1 : F) ≤ s ^ 2 := by
    have e : s ^ 2 = s * s := by grind
    have e1 : (1 : F) * 1 = 1 := by grind
    rw [e, ← e1]
    exact mul_le_mul_f hs hs (le_of_lt_f OrdField.zero_lt_one) (le_of_lt_f hspos)
  have hden_i : (0 : F) < q_i + p_i := by
    have e : q_i + p_i = p_i + q_i := by grind
    rw [e]; exact hsi
  have hden_j : (0 : F) < q_j + q ^ 2 * p_j := by
    have h1 : q_j + p_j ≤ q_j + q ^ 2 * p_j := by
      apply add_le_add_left_f
      have := mul_le_mul_of_nonneg_right_f hq2_ge1 hpj
      have e : (1 : F) * p_j = p_j := by grind
      rw [e] at this; exact this
    have e : q_j + p_j = p_j + q_j := by grind
    rw [← e] at hsj
    exact lt_of_lt_of_le_f hsj h1
  have hdenL : (0 : F) < (q_i + p_i) * (q_j + q ^ 2 * p_j) := OrdField.mul_pos hden_i hden_j
  have hdenR : (0 : F) < (q + s) ^ 2 := pow_pos_f hqs_pos 2
  rw [pow_div_f (ne_of_gt_f hqs_pos) 2, div_le_div_iff_f hdenL hdenR]
  have hqs_sq : (q + s) ^ 2 ≤ (q * s + 1) ^ 2 := by
    apply le_of_sub_nonneg_f
    have h0 : (q * s + 1) ^ 2 - (q + s) ^ 2 = (q ^ 2 - 1) * (s ^ 2 - 1) := by grind
    rw [h0]
    exact mul_nonneg_f (sub_nonneg_of_le_f hq2_ge1) (sub_nonneg_of_le_f hs2_ge1)
  rcases (OrdField.le_iff_lt_or_eq 0 q_j).mp hqj with hqj_pos | hqj_zero
  · rcases (OrdField.le_iff_lt_or_eq 0 q_i).mp hqi with hqi_pos | hqi_zero
    · let t := p_j / q_j
      let u := p_i / q_i
      have ht_nonneg : (0 : F) ≤ t := by
        dsimp [t]; rw [le_div_iff_f hqj_pos]
        have e : (0 : F) * q_j = 0 := by grind
        rw [e]; exact hpj
      have hu_nonneg : (0 : F) ≤ u := by
        dsimp [u]; rw [le_div_iff_f hqi_pos]
        have e : (0 : F) * q_i = 0 := by grind
        rw [e]; exact hpi
      have hu_le : u ≤ s ^ 2 * t := by
        dsimp [u, t]
        have e : s ^ 2 * (p_j / q_j) = (s ^ 2 * p_j) / q_j := by grind
        rw [e, div_le_div_iff_f hqi_pos hqj_pos]
        have e2 : s ^ 2 * p_j * q_i = s ^ 2 * (p_j * q_i) := by grind
        rw [e2]; exact hcross
      have hmono : (1 + q ^ 2 * u) * (1 + s ^ 2 * t) ≤ (1 + u) * (1 + q ^ 2 * s ^ 2 * t) := by
        apply le_of_sub_nonneg_f
        have hdiff : (1 + u) * (1 + q ^ 2 * s ^ 2 * t) - (1 + q ^ 2 * u) * (1 + s ^ 2 * t) =
            (q ^ 2 - 1) * (s ^ 2 * t - u) := by grind
        rw [hdiff]
        exact mul_nonneg_f (sub_nonneg_of_le_f hq2_ge1) (sub_nonneg_of_le_f hu_le)
      have hsos : (q + s) ^ 2 * ((1 + q ^ 2 * s ^ 2 * t) * (1 + t)) ≤
          (q * s + 1) ^ 2 * ((1 + s ^ 2 * t) * (1 + q ^ 2 * t)) := by
        apply le_of_sub_nonneg_f
        rw [birkhoff_sos_identity]
        have hsq' : (0 : F) ≤ (q * s * t - 1) ^ 2 := by
          have e : (q * s * t - 1) ^ 2 = (q * s * t - 1) * (q * s * t - 1) := by grind
          rw [e]; exact sq_nonneg_f _
        exact mul_nonneg_f (mul_nonneg_f (sub_nonneg_of_le_f hq2_ge1) (sub_nonneg_of_le_f hs2_ge1)) hsq'
      have h1s2t : (0 : F) < 1 + s ^ 2 * t := by
        have hnon : (0 : F) ≤ s ^ 2 * t := mul_nonneg_f (le_of_lt_f (pow_pos_f hspos 2)) ht_nonneg
        have h := add_le_add_left_f hnon 1
        have e : (1 : F) + 0 = 1 := by grind
        rw [e] at h; exact lt_of_lt_of_le_f OrdField.zero_lt_one h
      have h1t : (0 : F) < 1 + t := by
        have h := add_le_add_left_f ht_nonneg 1
        have e : (1 : F) + 0 = 1 := by grind
        rw [e] at h; exact lt_of_lt_of_le_f OrdField.zero_lt_one h
      have h1u : (0 : F) < 1 + u := by
        have h := add_le_add_left_f hu_nonneg 1
        have e : (1 : F) + 0 = 1 := by grind
        rw [e] at h; exact lt_of_lt_of_le_f OrdField.zero_lt_one h
      have hstep1 := mul_le_mul_of_nonneg_right_f hmono (le_of_lt_f (OrdField.mul_pos h1t hdenR))
      have hstep2 := mul_le_mul_of_nonneg_left_f hsos (le_of_lt_f h1u)
      have hcomb : (1 + q ^ 2 * u) * (1 + t) * (q + s) ^ 2 * (1 + s ^ 2 * t) ≤
          (q * s + 1) ^ 2 * ((1 + u) * (1 + q ^ 2 * t)) * (1 + s ^ 2 * t) := by
        have e1 : (1 + q ^ 2 * u) * (1 + t) * (q + s) ^ 2 * (1 + s ^ 2 * t) =
            (1 + q ^ 2 * u) * (1 + s ^ 2 * t) * ((1 + t) * (q + s) ^ 2) := by grind
        have e2 : (1 + u) * (1 + q ^ 2 * s ^ 2 * t) * ((1 + t) * (q + s) ^ 2) =
            (1 + u) * ((q + s) ^ 2 * ((1 + q ^ 2 * s ^ 2 * t) * (1 + t))) := by grind
        have e3 : (1 + u) * ((q * s + 1) ^ 2 * ((1 + s ^ 2 * t) * (1 + q ^ 2 * t))) =
            (q * s + 1) ^ 2 * ((1 + u) * (1 + q ^ 2 * t)) * (1 + s ^ 2 * t) := by grind
        rw [e1, ← e3]; exact le_trans_f hstep1 (e2 ▸ hstep2)
      have hnorm : (1 + q ^ 2 * u) * (1 + t) * (q + s) ^ 2 ≤
          (q * s + 1) ^ 2 * ((1 + u) * (1 + q ^ 2 * t)) := by
        have h := mul_le_mul_of_nonneg_right_f hcomb (le_of_lt_f (inv_pos_f h1s2t))
        have hne : 1 + s ^ 2 * t ≠ 0 := ne_of_gt_f h1s2t
        have e1 : (1 + q ^ 2 * u) * (1 + t) * (q + s) ^ 2 * (1 + s ^ 2 * t) * (1 + s ^ 2 * t)⁻¹ =
            (1 + q ^ 2 * u) * (1 + t) * (q + s) ^ 2 := by grind
        have e2 : (q * s + 1) ^ 2 * ((1 + u) * (1 + q ^ 2 * t)) * (1 + s ^ 2 * t) * (1 + s ^ 2 * t)⁻¹ =
            (q * s + 1) ^ 2 * ((1 + u) * (1 + q ^ 2 * t)) := by grind
        rw [e1, e2] at h; exact h
      have hfin := mul_le_mul_of_nonneg_right_f hnorm (le_of_lt_f (OrdField.mul_pos hqi_pos hqj_pos))
      have hne_i : q_i ≠ 0 := ne_of_gt_f hqi_pos
      have hne_j : q_j ≠ 0 := ne_of_gt_f hqj_pos
      have eL : (1 + q ^ 2 * u) * (1 + t) * (q + s) ^ 2 * (q_i * q_j) =
          (q_i + q ^ 2 * p_i) * (q_j + p_j) * (q + s) ^ 2 := by dsimp [u, t]; grind
      have eR : (q * s + 1) ^ 2 * ((1 + u) * (1 + q ^ 2 * t)) * (q_i * q_j) =
          (q * s + 1) ^ 2 * ((q_i + p_i) * (q_j + q ^ 2 * p_j)) := by dsimp [u, t]; grind
      rw [eL, eR] at hfin; exact hfin
    · subst hqi_zero
      have hpi_pos : (0 : F) < p_i := by
        have e : p_i + 0 = p_i := by grind
        rw [e] at hsi; exact hsi
      have hcr0 : p_i * q_j ≤ 0 := by
        have e : s ^ 2 * (p_j * 0) = 0 := by grind
        rw [e] at hcross; exact hcross
      exact False.elim (OrdField.lt_irrefl 0 (lt_of_lt_of_le_f (OrdField.mul_pos hpi_pos hqj_pos) hcr0))
  · subst hqj_zero
    have hpj_pos : (0 : F) < p_j := by
      have e : p_j + 0 = p_j := by grind
      rw [e] at hsj; exact hsj
    have hnum_le_den : (q_i + q ^ 2 * p_i) * (0 + p_j) ≤ (q_i + p_i) * (0 + q ^ 2 * p_j) := by
      apply le_of_sub_nonneg_f
      have e : (q_i + p_i) * (0 + q ^ 2 * p_j) - (q_i + q ^ 2 * p_i) * (0 + p_j) =
          q_i * (q ^ 2 - 1) * p_j := by grind
      rw [e]
      exact mul_nonneg_f (mul_nonneg_f hqi (sub_nonneg_of_le_f hq2_ge1)) (le_of_lt_f hpj_pos)
    have hstep1 := mul_le_mul_of_nonneg_right_f hnum_le_den (le_of_lt_f hdenR)
    have hstep2 := mul_le_mul_of_nonneg_left_f hqs_sq (le_of_lt_f hdenL)
    have e : (q_i + p_i) * (0 + q ^ 2 * p_j) * (q * s + 1) ^ 2 =
        (q * s + 1) ^ 2 * ((q_i + p_i) * (0 + q ^ 2 * p_j)) := by grind
    rw [e] at hstep2
    exact le_trans_f hstep1 hstep2

/-- Theorem 3 (Exact Algebraic Birkhoff-Bushell Contraction Theorem):
    For finite n ≥ 1, strictly positive A with cross-ratio bound Φ ≤ s^2 (s ≥ 1),
    and strictly positive x, y with m y ≤ x ≤ q^2 m y (m > 0, q ≥ 1),
    we have ((Ax)_i (Ay)_j) / ((Ax)_j (Ay)_i) ≤ ((qs + 1)/(q + s))^2 for all i, j. -/
theorem birkhoff_multiplicative_contraction {n : Nat} (hn : 0 < n)
    (A : Fin n → Fin n → F) (s q m : F)
    (hs : (1 : F) ≤ s) (hq : (1 : F) ≤ q) (hm : (0 : F) < m)
    (hA : ∀ i j, (0 : F) < A i j)
    (hΦ : ∀ i j k l, crossRatio A i j k l ≤ s ^ 2)
    (x y : Fin n → F) (hy : ∀ k, (0 : F) < y k)
    (hlo : ∀ k, m * y k ≤ x k) (hhi : ∀ k, x k ≤ q ^ 2 * m * y k)
    (i j : Fin n) :
    (matVec A x i * matVec A y j) / (matVec A x j * matVec A y i) ≤
      ((q * s + 1) / (q + s)) ^ 2 := by
  have hqpos : (0 : F) < q := lt_of_lt_of_le_f OrdField.zero_lt_one hq
  rcases (OrdField.le_iff_lt_or_eq 1 q).mp hq with hq_gt | hq_eq
  · have hq2_gt1 : (1 : F) < q ^ 2 := by
      have e : q ^ 2 = q * q := by grind
      have e1 : q * 1 = q := by grind
      rw [e]
      have hq2 := mul_lt_mul_of_pos_left_f hq_gt hqpos
      rw [e1] at hq2
      exact OrdField.lt_trans hq_gt hq2
    let d : F := (q ^ 2 - 1) * m
    have hd_pos : (0 : F) < d := OrdField.mul_pos (sub_pos_of_lt_f hq2_gt1) hm
    let a : Fin n → F := fun k => x k - m * y k
    let b : Fin n → F := fun k => q ^ 2 * m * y k - x k
    have ha : ∀ k, (0 : F) ≤ a k := fun k => sub_nonneg_of_le_f (hlo k)
    have hb : ∀ k, (0 : F) ≤ b k := fun k => sub_nonneg_of_le_f (hhi k)
    let p_i := matVec A a i
    let q_i := matVec A b i
    let p_j := matVec A a j
    let q_j := matVec A b j
    have hpi : (0 : F) ≤ p_i := finSum_nonneg (fun k => mul_nonneg_f (le_of_lt_f (hA i k)) (ha k))
    have hqi : (0 : F) ≤ q_i := finSum_nonneg (fun k => mul_nonneg_f (le_of_lt_f (hA i k)) (hb k))
    have hpj : (0 : F) ≤ p_j := finSum_nonneg (fun k => mul_nonneg_f (le_of_lt_f (hA j k)) (ha k))
    have hqj : (0 : F) ≤ q_j := finSum_nonneg (fun k => mul_nonneg_f (le_of_lt_f (hA j k)) (hb k))
    have hcross : p_i * q_j ≤ s ^ 2 * (p_j * q_i) :=
      bilinear_crossRatio_bound A (s ^ 2) hA hΦ a b ha hb i j
    have hsum_eq : ∀ r : Fin n, matVec A a r + matVec A b r = d * matVec A y r := fun r => by
      unfold matVec; rw [← finSum_add, ← finSum_mul_left]
      apply finSum_congr; intro k; dsimp [a, b, d]; grind
    have hx_eq : ∀ r : Fin n, matVec A b r + q ^ 2 * matVec A a r = (q ^ 2 - 1) * matVec A x r := fun r => by
      unfold matVec; rw [← finSum_mul_left, ← finSum_add, ← finSum_mul_left]
      apply finSum_congr; intro k; dsimp [a, b]; grind
    have hAy_pos : ∀ r : Fin n, (0 : F) < matVec A y r := fun r =>
      finSum_pos hn (fun k => OrdField.mul_pos (hA r k) (hy k))
    have hAx_pos : ∀ r : Fin n, (0 : F) < matVec A x r := fun r =>
      finSum_pos hn (fun k => OrdField.mul_pos (hA r k) (lt_of_lt_of_le_f (OrdField.mul_pos hm (hy k)) (hlo k)))
    have hsi : (0 : F) < p_i + q_i := by
      dsimp [p_i, q_i]; rw [hsum_eq i]; exact OrdField.mul_pos hd_pos (hAy_pos i)
    have hsj : (0 : F) < p_j + q_j := by
      dsimp [p_j, q_j]; rw [hsum_eq j]; exact OrdField.mul_pos hd_pos (hAy_pos j)
    have hhom := birkhoff_homogeneous_ratio (le_of_lt_f hq_gt) hs hpi hqi hpj hqj hsi hsj hcross
    have heq : ((q_i + q ^ 2 * p_i) * (q_j + p_j)) / ((q_i + p_i) * (q_j + q ^ 2 * p_j)) =
        (matVec A x i * matVec A y j) / (matVec A x j * matVec A y i) := by
      dsimp [p_i, q_i, p_j, q_j]
      have hcomm_j : matVec A b j + matVec A a j = matVec A a j + matVec A b j := by grind
      have hcomm_i : matVec A b i + matVec A a i = matVec A a i + matVec A b i := by grind
      rw [hx_eq i, hx_eq j, hcomm_j, hcomm_i, hsum_eq j, hsum_eq i]
      have hdL : (d * matVec A y i) * ((q ^ 2 - 1) * matVec A x j) ≠ 0 :=
        ne_of_gt_f (OrdField.mul_pos (OrdField.mul_pos hd_pos (hAy_pos i))
          (OrdField.mul_pos (sub_pos_of_lt_f hq2_gt1) (hAx_pos j)))
      have hdR : matVec A x j * matVec A y i ≠ 0 := ne_of_gt_f (OrdField.mul_pos (hAx_pos j) (hAy_pos i))
      rw [div_eq_div_iff_f hdL hdR]; grind
    rw [← heq]; exact hhom
  · subst hq_eq
    have hx_eq : ∀ k, x k = m * y k := fun k => by
      have hhi' := hhi k
      have e : (1 : F) ^ 2 * m * y k = m * y k := by grind
      rw [e] at hhi'; exact le_antisymm_f hhi' (hlo k)
    have hAx : ∀ r, matVec A x r = m * matVec A y r := fun r => by
      unfold matVec; rw [← finSum_mul_left]
      apply finSum_congr; intro k; rw [hx_eq k]; grind
    have hAy_pos : ∀ r, (0 : F) < matVec A y r := fun r =>
      finSum_pos hn (fun k => OrdField.mul_pos (hA r k) (hy k))
    rw [hAx i, hAx j]
    have h1 : m ≠ 0 := ne_of_gt_f hm
    have h2 : matVec A y j ≠ 0 := ne_of_gt_f (hAy_pos j)
    have h3 : matVec A y i ≠ 0 := ne_of_gt_f (hAy_pos i)
    have h4 : (1 : F) + s ≠ 0 := ne_of_gt_f (add_pos_f OrdField.zero_lt_one (lt_of_lt_of_le_f OrdField.zero_lt_one hs))
    have eL : m * matVec A y i * matVec A y j / (m * matVec A y j * matVec A y i) = 1 := by grind
    have eR : ((1 * s + 1) / (1 + s)) ^ 2 = (1 : F) := by grind
    rw [eL, eR]; exact le_refl_f 1

/-- Theorem 4 (Exact Hyperbolic-Tangent Contraction Identity):
    Setting tau(r) = (r - 1) / (r + 1), the multiplicative bound r' = (qs + 1)/(q + s)
    satisfies tau(r') = tau(s) * tau(q) identically. -/
theorem birkhoff_tanh_identity {q s : F} (hq : (0 : F) < q) (hs : (0 : F) < s) :
    let r' := (q * s + 1) / (q + s)
    (r' - 1) / (r' + 1) = ((s - 1) / (s + 1)) * ((q - 1) / (q + 1)) := by
  intro r'
  have h1 : q + s ≠ 0 := ne_of_gt_f (add_pos_f hq hs)
  have h2 : q + 1 ≠ 0 := ne_of_gt_f (add_pos_f hq OrdField.zero_lt_one)
  have h3 : s + 1 ≠ 0 := ne_of_gt_f (add_pos_f hs OrdField.zero_lt_one)
  have hrp_pos : (0 : F) < r' + 1 :=
    add_pos_f (div_pos_f (add_pos_f (OrdField.mul_pos hq hs) OrdField.zero_lt_one) (add_pos_f hq hs))
      OrdField.zero_lt_one
  have h4 : r' + 1 ≠ 0 := ne_of_gt_f hrp_pos
  rw [div_mul_div_f h3 h2]
  have hd2 : (s + 1) * (q + 1) ≠ 0 := ne_of_gt_f (OrdField.mul_pos (add_pos_f hs OrdField.zero_lt_one) (add_pos_f hq OrdField.zero_lt_one))
  rw [div_eq_div_iff_f h4 hd2]
  dsimp only [r']
  have hrp : ((q * s + 1) / (q + s) - 1) * ((s + 1) * (q + 1)) = ((q * s + 1) / (q + s) + 1) * ((s - 1) * (q - 1)) := by
    have hmul := congrArg (fun z => z * (q + s)⁻¹) (show ((q * s + 1) - (q + s)) * ((s + 1) * (q + 1)) =
      ((q * s + 1) + (q + s)) * ((s - 1) * (q - 1)) by grind)
    have e1 : ((q * s + 1) - (q + s)) * ((s + 1) * (q + 1)) * (q + s)⁻¹ =
        ((q * s + 1) / (q + s) - 1) * ((s + 1) * (q + 1)) := by grind
    have e2 : ((q * s + 1) + (q + s)) * ((s - 1) * (q - 1)) * (q + s)⁻¹ =
        ((q * s + 1) / (q + s) + 1) * ((s - 1) * (q - 1)) := by grind
    rw [e1, e2] at hmul; exact hmul
  rw [hrp]; grind

/-- Theorem 5 (Constructive Image-Cone Diameter Sharpness): exact identity on ε-perturbed basis rays. -/
theorem birkhoff_image_sharpness {n : Nat} (A : Fin n → Fin n → F)
    (i j k l : Fin n) (ε : F) :
    let x : Fin n → F := fun r => (if r = k then 1 else 0) + ε
    let y : Fin n → F := fun r => (if r = l then 1 else 0) + ε
    let Si := finSum (fun r => A i r)
    let Sj := finSum (fun r => A j r)
    (matVec A x i * matVec A y j) / (matVec A x j * matVec A y i) =
      ((A i k + ε * Si) * (A j l + ε * Sj)) / ((A j k + ε * Sj) * (A i l + ε * Si)) := by
  intro x y Si Sj
  have hdelta : ∀ (r t : Fin n), matVec A (fun c => (if c = t then (1 : F) else 0) + ε) r =
      A r t + ε * finSum (fun c => A r c) := by
    intro r t
    unfold matVec
    have hsplit : finSum (fun c => A r c * ((if c = t then (1 : F) else 0) + ε)) =
        finSum (fun c => A r c * (if c = t then (1 : F) else 0)) +
        finSum (fun c => A r c * ε) := by
      rw [← finSum_add]; apply finSum_congr; intro c; grind
    rw [hsplit]
    have h2 : finSum (fun c => A r c * ε) = ε * finSum (fun c => A r c) := by
      rw [finSum_mul_right]; grind
    have h1 : finSum (fun c => A r c * (if c = t then (1 : F) else 0)) = A r t := by
      have hkron : ∀ {m : Nat} (f : Fin m → F) (t0 : Fin m),
          finSum (fun c => f c * (if c = t0 then (1 : F) else 0)) = f t0 := by
        intro m; induction m with
        | zero => intro _ t0; exact Fin.elim0 t0
        | succ p ihp =>
            intro f t0; simp only [finSum]
            refine Fin.lastCases ?_ ?_ t0
            · have hrest : finSum (fun c : Fin p => f c.castSucc * (if c.castSucc = Fin.last p then (1 : F) else 0)) = 0 := by
                have hzero : ∀ {q : Nat} (g : Fin q → F), (∀ c, g c = 0) → finSum g = 0 := by
                  intro q; induction q with
                  | zero => intro _ _; rfl
                  | succ r ihr => intro g hg; simp only [finSum]; rw [ihr _ (fun c => hg c.castSucc), hg (Fin.last r)]; grind
                apply hzero; intro c
                have hne : c.castSucc ≠ Fin.last p := Fin.ne_of_lt (Fin.castSucc_lt_last c)
                simp only [hne, ↓reduceIte]; grind
              rw [hrest]; simp only [↓reduceIte]; grind
            · intro q
              have hne : Fin.last p ≠ q.castSucc := (Fin.ne_of_lt (Fin.castSucc_lt_last q)).symm
              have hlast : f (Fin.last p) * (if Fin.last p = q.castSucc then (1 : F) else 0) = 0 := by
                simp only [hne, ↓reduceIte]; grind
              rw [hlast]
              have hcongr : finSum (fun c : Fin p => f c.castSucc * (if c.castSucc = q.castSucc then (1 : F) else 0)) =
                  finSum (fun c : Fin p => f c.castSucc * (if c = q then (1 : F) else 0)) := by
                apply finSum_congr; intro c
                by_cases hcq : c = q
                · subst hcq; simp
                · have hne2 : c.castSucc ≠ q.castSucc := fun h => hcq (Fin.castSucc_inj.mp h)
                  simp [hcq, hne2]
              rw [hcongr, ihp (fun c => f c.castSucc) q]; grind
      exact hkron (fun c => A r c) t
    rw [h1, h2]
  rw [hdelta i k, hdelta j l, hdelta j k, hdelta i l]

/-- Corollary 5a (Strict Lower Bound Approaching R_A(i,j;k,l) as ε → 0+). -/
theorem birkhoff_image_sharpness_lower {n : Nat} (hn : 0 < n) (A : Fin n → Fin n → F)
    (hA : ∀ r c, (0 : F) < A r c) (i j k l : Fin n) (ε : F) (hε : (0 : F) < ε) :
    let x : Fin n → F := fun r => (if r = k then 1 else 0) + ε
    let y : Fin n → F := fun r => (if r = l then 1 else 0) + ε
    let Si := finSum (fun r => A i r)
    let Sj := finSum (fun r => A j r)
    (A i k * A j l) / ((A j k + ε * Sj) * (A i l + ε * Si)) <
      (matVec A x i * matVec A y j) / (matVec A x j * matVec A y i) := by
  intro x y Si Sj
  rw [birkhoff_image_sharpness A i j k l ε]
  have hSi : (0 : F) < Si := finSum_pos hn (fun r => hA i r)
  have hSj : (0 : F) < Sj := finSum_pos hn (fun r => hA j r)
  have h1 : A i k < A i k + ε * Si := by
    have := OrdField.add_lt_add_left (OrdField.mul_pos hε hSi) (A i k)
    have e : A i k + 0 = A i k := by grind
    rw [e] at this; exact this
  have h2 : A j l < A j l + ε * Sj := by
    have := OrdField.add_lt_add_left (OrdField.mul_pos hε hSj) (A j l)
    have e : A j l + 0 = A j l := by grind
    rw [e] at this; exact this
  have hden : (0 : F) < (A j k + ε * Sj) * (A i l + ε * Si) :=
    OrdField.mul_pos (add_pos_f (hA j k) (OrdField.mul_pos hε hSj))
      (add_pos_f (hA i l) (OrdField.mul_pos hε hSi))
  have hnum : A i k * A j l < (A i k + ε * Si) * (A j l + ε * Sj) :=
    OrdField.lt_trans (mul_lt_mul_of_pos_right_f h1 (hA j l))
      (mul_lt_mul_of_pos_left_f h2 (OrdField.lt_trans (hA i k) h1))
  rw [div_lt_div_iff_f hden hden]
  exact mul_lt_mul_of_pos_right_f hnum hden

/-! ## Section 3: Tensor-Product Multiplicativity of Projective Cross-Ratios -/

/-- Tensor product of L kernels A_0, ..., A_{L-1} on a common site alphabet α. -/
def tensorKernel {α : Type} {L : Nat} (A : Fin L → α → α → F)
    (σ τ : Fin L → α) : F :=
  finProd (fun j => A j (σ j) (τ j))

/-- Theorem 6 (Tensor-Product Cross-Ratio Multiplicativity). -/
theorem tensor_crossRatio_mul {α : Type} {L : Nat} (A : Fin L → α → α → F)
    (hA : ∀ j x y, (0 : F) < A j x y) (σ σ' τ τ' : Fin L → α) :
    crossRatio (tensorKernel A) σ σ' τ τ' =
      finProd (fun j => crossRatio (A j) (σ j) (σ' j) (τ j) (τ' j)) := by
  unfold crossRatio tensorKernel
  rw [← finProd_mul, ← finProd_mul]
  rw [finProd_div (fun j => OrdField.mul_pos (hA j (σ j) (τ' j)) (hA j (σ' j) (τ j)))]

/-- Theorem 7 (Exact Tensor-Product Projective Diameter). -/
theorem tensor_diameter_exact {α : Type} {L : Nat} (A : Fin L → α → α → F)
    (Φ : Fin L → F)
    (hA : ∀ j x y, (0 : F) < A j x y)
    (hupper : ∀ j x x' y y', crossRatio (A j) x x' y y' ≤ Φ j)
    (a b c d : Fin L → α)
    (hattain : ∀ j, crossRatio (A j) (a j) (b j) (c j) (d j) = Φ j) :
    (∀ σ σ' τ τ', crossRatio (tensorKernel A) σ σ' τ τ' ≤ finProd Φ) ∧
    crossRatio (tensorKernel A) a b c d = finProd Φ := by
  constructor
  · intro σ σ' τ τ'
    rw [tensor_crossRatio_mul A hA]
    apply finProd_le
    · intro j
      exact le_of_lt_f (div_pos_f (OrdField.mul_pos (hA j (σ j) (τ j)) (hA j (σ' j) (τ' j)))
        (OrdField.mul_pos (hA j (σ j) (τ' j)) (hA j (σ' j) (τ j))))
    · intro j; exact hupper j (σ j) (σ' j) (τ j) (τ' j)
  · rw [tensor_crossRatio_mul A hA]
    exact finProd_congr hattain

/-! ## Section 4: Finite-Index Real and Complex Collatz-Wielandt Spectral-Radius Domination -/

open Classical in
noncomputable def absF (a : F) : F :=
  if (0 : F) ≤ a then a else -a

theorem absF_nonneg (a : F) : (0 : F) ≤ absF a := by
  unfold absF
  split
  · assumption
  · rename_i h
    rcases OrdField.lt_total (0 : F) a with hlt | rfl | hgt
    · exact False.elim (h (le_of_lt_f hlt))
    · exact False.elim (h (le_refl_f 0))
    · exact le_of_lt_f (neg_pos_of_neg_f hgt)

theorem le_absF (a : F) : a ≤ absF a := by
  unfold absF
  split
  · exact le_refl_f a
  · rename_i h
    rcases OrdField.lt_total (0 : F) a with hlt | rfl | hgt
    · exact False.elim (h (le_of_lt_f hlt))
    · exact False.elim (h (le_refl_f 0))
    · exact le_of_lt_f (OrdField.lt_trans hgt (neg_pos_of_neg_f hgt))

theorem neg_le_absF (a : F) : -a ≤ absF a := by
  unfold absF
  split
  · rename_i h
    have hna : -a ≤ 0 := by
      rcases (OrdField.le_iff_lt_or_eq 0 a).mp h with h | h
      · have h1 := neg_lt_neg_f h
        have e : -(0 : F) = 0 := by grind
        rw [e] at h1; exact le_of_lt_f h1
      · have e : -a = 0 := by grind
        rw [e]; exact le_refl_f 0
    exact le_trans_f hna h
  · exact le_refl_f (-a)

theorem absF_of_nonneg {a : F} (h : (0 : F) ≤ a) : absF a = a := by
  unfold absF; simp [h]

theorem absF_eq_zero_iff {a : F} : absF a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have h1 := le_absF a; rw [h] at h1
    have h2 := neg_le_absF a; rw [h] at h2
    have h3 : (0 : F) ≤ a := by
      rcases (OrdField.le_iff_lt_or_eq (-a) 0).mp h2 with h2 | h2
      · have h' := neg_lt_neg_f h2
        have e1 : -(0 : F) = 0 := by grind
        have e2 : -(-a) = a := by grind
        rw [e1, e2] at h'; exact le_of_lt_f h'
      · have e : a = 0 := by grind
        rw [e]; exact le_refl_f 0
    exact le_antisymm_f h1 h3
  · rintro rfl; exact absF_of_nonneg (le_refl_f 0)

theorem absF_pos_of_ne_zero {a : F} (h : a ≠ 0) : (0 : F) < absF a := by
  rcases (OrdField.le_iff_lt_or_eq 0 (absF a)).mp (absF_nonneg a) with hp | heq
  · exact hp
  · exact False.elim (h (absF_eq_zero_iff.mp heq.symm))

theorem absF_mul (a b : F) : absF (a * b) = absF a * absF b := by
  unfold absF
  split <;> split <;> split
  · rfl
  · rename_i h0 ha hb
    have hlt : b < 0 := by
      rcases OrdField.lt_total 0 b with h | rfl | h
      · exact False.elim (hb (le_of_lt_f h))
      · exact False.elim (hb (le_refl_f 0))
      · exact h
    rcases (OrdField.le_iff_lt_or_eq 0 a).mp ha with ha_pos | ha0
    · have hp := OrdField.mul_pos ha_pos (neg_pos_of_neg_f hlt)
      have hneg : a * b < 0 := by
        have h' := neg_lt_neg_f hp
        have e1 : -(a * -b) = a * b := by grind
        have e2 : -(0 : F) = 0 := by grind
        rw [e1, e2] at h'; exact h'
      exact False.elim (OrdField.lt_irrefl 0 (lt_of_le_of_lt_f h0 hneg))
    · grind
  · rename_i h0 ha hb
    have hlt : a < 0 := by
      rcases OrdField.lt_total 0 a with h | rfl | h
      · exact False.elim (ha (le_of_lt_f h))
      · exact False.elim (ha (le_refl_f 0))
      · exact h
    rcases (OrdField.le_iff_lt_or_eq 0 b).mp hb with hb_pos | hb0
    · have hp := OrdField.mul_pos (neg_pos_of_neg_f hlt) hb_pos
      have hneg : a * b < 0 := by
        have h' := neg_lt_neg_f hp
        have e1 : -(-a * b) = a * b := by grind
        have e2 : -(0 : F) = 0 := by grind
        rw [e1, e2] at h'; exact h'
      exact False.elim (OrdField.lt_irrefl 0 (lt_of_le_of_lt_f h0 hneg))
    · grind
  · grind
  · rename_i h0 ha hb; exact False.elim (h0 (mul_nonneg_f ha hb))
  · grind
  · grind
  · rename_i h0 ha hb
    have h1 : a < 0 := by
      rcases OrdField.lt_total 0 a with h | rfl | h
      · exact False.elim (ha (le_of_lt_f h))
      · exact False.elim (ha (le_refl_f 0))
      · exact h
    have h2 : b < 0 := by
      rcases OrdField.lt_total 0 b with h | rfl | h
      · exact False.elim (hb (le_of_lt_f h))
      · exact False.elim (hb (le_refl_f 0))
      · exact h
    have hp := OrdField.mul_pos (neg_pos_of_neg_f h1) (neg_pos_of_neg_f h2)
    have e : (-a) * (-b) = a * b := by grind
    rw [e] at hp; exact False.elim (h0 (le_of_lt_f hp))

theorem absF_add_le (a b : F) : absF (a + b) ≤ absF a + absF b := by
  unfold absF
  split
  · exact add_le_add_f (le_absF a) (le_absF b)
  · have e : -(a + b) = -a + -b := by grind
    rw [e]; exact add_le_add_f (neg_le_absF a) (neg_le_absF b)

theorem absF_finSum_le {n : Nat} (f : Fin n → F) :
    absF (finSum f) ≤ finSum (fun i => absF (f i)) := by
  induction n with
  | zero =>
      simp only [finSum]
      rw [absF_of_nonneg (le_refl_f 0)]
      exact le_refl_f 0
  | succ k ih =>
      simp only [finSum]
      exact le_trans_f (absF_add_le _ _) (add_le_add_right_f (ih (fun i => f i.castSucc)) _)

/-- Existence of a maximizing index on any nonempty finite index set Fin n (explicit finiteness!). -/
theorem fin_exists_max {n : Nat} (hn : 0 < n) (f : Fin n → F) :
    ∃ i0 : Fin n, ∀ j : Fin n, f j ≤ f i0 := by
  cases n with
  | zero => omega
  | succ k =>
      clear hn
      induction k with
      | zero =>
          refine ⟨⟨0, by omega⟩, fun j => ?_⟩
          have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega)
          rw [hj]; exact le_refl_f _
      | succ p ih =>
          obtain ⟨i0, hi0⟩ := ih (fun j => f j.castSucc)
          rcases le_total_f (f i0.castSucc) (f (Fin.last (p + 1))) with hle | hge
          · refine ⟨Fin.last (p + 1), fun j => ?_⟩
            refine Fin.lastCases (le_refl_f _) (fun q => le_trans_f (hi0 q) hle) j
          · refine ⟨i0.castSucc, fun j => ?_⟩
            refine Fin.lastCases hge (fun q => hi0 q) j

/-- Theorem 8a (Finite-Index Sub-Invariant Collatz-Wielandt Upper Bound):
    For any finite n ≥ 1, nonnegative A, strictly positive v with (Av)_i ≤ lam * v_i for all i,
    and nonzero real eigenvector Aw = mu * w, we have |mu| ≤ lam. -/
theorem collatz_wielandt_subinvariant_real {n : Nat} (hn : 0 < n)
    (A : Fin n → Fin n → F) (v w : Fin n → F) (lam mu : F)
    (hA : ∀ i j, (0 : F) ≤ A i j)
    (hv : ∀ i, (0 : F) < v i)
    (hAv : ∀ i, matVec A v i ≤ lam * v i)
    (hAw : ∀ i, matVec A w i = mu * w i)
    (hw : ∃ k, w k ≠ 0) :
    absF mu ≤ lam := by
  obtain ⟨i0, hi0⟩ := fin_exists_max hn (fun i => absF (w i) / v i)
  let t := absF (w i0) / v i0
  have ht_pos : (0 : F) < t := by
    obtain ⟨k, hk⟩ := hw
    exact lt_of_lt_of_le_f (div_pos_f (absF_pos_of_ne_zero hk) (hv k)) (hi0 k)
  have hvi0_ne : v i0 ≠ 0 := ne_of_gt_f (hv i0)
  have hwi0_pos : (0 : F) < absF (w i0) := by
    have h1 := OrdField.mul_pos ht_pos (hv i0)
    have e : t * v i0 = absF (w i0) := by dsimp [t]; grind
    rw [e] at h1; exact h1
  have hbound : ∀ j, absF (w j) ≤ t * v j := fun j => (div_le_iff_f (hv j)).mp (hi0 j)
  have hstep1 : absF mu * absF (w i0) ≤ finSum (fun j => A i0 j * absF (w j)) := by
    rw [← absF_mul, ← hAw i0]
    unfold matVec
    have h1 := absF_finSum_le (fun j => A i0 j * w j)
    have h2 : finSum (fun j => absF (A i0 j * w j)) = finSum (fun j => A i0 j * absF (w j)) := by
      apply finSum_congr; intro j
      rw [absF_mul, absF_of_nonneg (hA i0 j)]
    rw [← h2]; exact h1
  have hstep2 : finSum (fun j => A i0 j * absF (w j)) ≤ lam * absF (w i0) := by
    have h1 : finSum (fun j => A i0 j * absF (w j)) ≤ finSum (fun j => A i0 j * (t * v j)) :=
      finSum_le (fun j => mul_le_mul_of_nonneg_left_f (hbound j) (hA i0 j))
    have h2 : finSum (fun j => A i0 j * (t * v j)) = t * matVec A v i0 := by
      unfold matVec; rw [← finSum_mul_left]; apply finSum_congr; intro j; grind
    rw [h2] at h1
    have h2b : t * matVec A v i0 ≤ t * (lam * v i0) :=
      mul_le_mul_of_nonneg_left_f (hAv i0) (le_of_lt_f ht_pos)
    have h3 : t * (lam * v i0) = lam * absF (w i0) := by dsimp [t]; grind
    rw [h3] at h2b
    exact le_trans_f h1 h2b
  have hfin := le_trans_f hstep1 hstep2
  have hcancel := mul_le_mul_of_nonneg_right_f hfin (le_of_lt_f (inv_pos_f hwi0_pos))
  have hne : absF (w i0) ≠ 0 := ne_of_gt_f hwi0_pos
  have e1 : absF mu * absF (w i0) * (absF (w i0))⁻¹ = absF mu := by grind
  have e2 : lam * absF (w i0) * (absF (w i0))⁻¹ = lam := by grind
  rw [e1, e2] at hcancel; exact hcancel

/-- Theorem 8 (Finite-Index Real Collatz-Wielandt Spectral-Radius Domination):
    For any finite n ≥ 1 (explicitly finite!), nonnegative A, strictly positive v with Av = λ v,
    and nonzero real eigenvector Aw = μ w, we have |μ| ≤ λ. -/
theorem collatz_wielandt_real {n : Nat} (hn : 0 < n)
    (A : Fin n → Fin n → F) (v w : Fin n → F) (lam mu : F)
    (hA : ∀ i j, (0 : F) ≤ A i j)
    (hv : ∀ i, (0 : F) < v i)
    (hAv : ∀ i, matVec A v i = lam * v i)
    (hAw : ∀ i, matVec A w i = mu * w i)
    (hw : ∃ k, w k ≠ 0) :
    absF mu ≤ lam := by
  obtain ⟨i0, hi0⟩ := fin_exists_max hn (fun i => absF (w i) / v i)
  let t := absF (w i0) / v i0
  have ht_pos : (0 : F) < t := by
    obtain ⟨k, hk⟩ := hw
    exact lt_of_lt_of_le_f (div_pos_f (absF_pos_of_ne_zero hk) (hv k)) (hi0 k)
  have hvi0_ne : v i0 ≠ 0 := ne_of_gt_f (hv i0)
  have hwi0_pos : (0 : F) < absF (w i0) := by
    have h1 := OrdField.mul_pos ht_pos (hv i0)
    have e : t * v i0 = absF (w i0) := by dsimp [t]; grind
    rw [e] at h1; exact h1
  have hbound : ∀ j, absF (w j) ≤ t * v j := fun j => (div_le_iff_f (hv j)).mp (hi0 j)
  have hstep1 : absF mu * absF (w i0) ≤ finSum (fun j => A i0 j * absF (w j)) := by
    rw [← absF_mul, ← hAw i0]
    unfold matVec
    have h1 := absF_finSum_le (fun j => A i0 j * w j)
    have h2 : finSum (fun j => absF (A i0 j * w j)) = finSum (fun j => A i0 j * absF (w j)) := by
      apply finSum_congr; intro j
      rw [absF_mul, absF_of_nonneg (hA i0 j)]
    rw [← h2]; exact h1
  have hstep2 : finSum (fun j => A i0 j * absF (w j)) ≤ lam * absF (w i0) := by
    have h1 : finSum (fun j => A i0 j * absF (w j)) ≤ finSum (fun j => A i0 j * (t * v j)) :=
      finSum_le (fun j => mul_le_mul_of_nonneg_left_f (hbound j) (hA i0 j))
    have h2 : finSum (fun j => A i0 j * (t * v j)) = t * matVec A v i0 := by
      unfold matVec; rw [← finSum_mul_left]; apply finSum_congr; intro j; grind
    rw [h2, hAv i0] at h1
    have h3 : t * (lam * v i0) = lam * absF (w i0) := by dsimp [t]; grind
    rw [h3] at h1; exact h1
  have hfin := le_trans_f hstep1 hstep2
  have hcancel := mul_le_mul_of_nonneg_right_f hfin (le_of_lt_f (inv_pos_f hwi0_pos))
  have hne : absF (w i0) ≠ 0 := ne_of_gt_f hwi0_pos
  have e1 : absF mu * absF (w i0) * (absF (w i0))⁻¹ = absF mu := by grind
  have e2 : lam * absF (w i0) * (absF (w i0))⁻¹ = lam := by grind
  rw [e1, e2] at hcancel; exact hcancel

/-- Algebraic complex numbers over an ordered field F. -/
structure ComplexPair (F : Type) where
  re : F
  im : F

def cNormSq (z : ComplexPair F) : F := z.re * z.re + z.im * z.im

def cMul (z w : ComplexPair F) : ComplexPair F :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩

theorem cNormSq_mul (z w : ComplexPair F) :
    cNormSq (cMul z w) = cNormSq z * cNormSq w := by
  unfold cNormSq cMul; dsimp; grind

theorem cauchy_schwarz_2d {a b c d m1 m2 : F}
    (hm1 : (0 : F) ≤ m1) (hm2 : (0 : F) ≤ m2)
    (h1 : m1 * m1 = a * a + b * b) (h2 : m2 * m2 = c * c + d * d) :
    a * c + b * d ≤ m1 * m2 := by
  apply le_of_sq_le_sq_f (mul_nonneg_f hm1 hm2)
  apply le_of_sub_nonneg_f
  have hid : (m1 * m2) * (m1 * m2) - (a * c + b * d) * (a * c + b * d) =
      (a * d - b * c) * (a * d - b * c) := by grind
  rw [hid]; exact sq_nonneg_f _

theorem complex_sum_normSq_le {n : Nat} (a : Fin n → F) (w : Fin n → ComplexPair F) (m : Fin n → F)
    (ha : ∀ j, (0 : F) ≤ a j) (hm : ∀ j, (0 : F) ≤ m j)
    (hmod : ∀ j, m j * m j = cNormSq (w j)) :
    let sr := finSum (fun j => a j * (w j).re)
    let si := finSum (fun j => a j * (w j).im)
    let sm := finSum (fun j => a j * m j)
    sr * sr + si * si ≤ sm * sm := by
  intro sr si sm
  have hsq : ∀ (f : Fin n → F), finSum f * finSum f = finSum (fun j => finSum (fun k => f j * f k)) := by
    intro f; rw [← finSum_mul_right]; apply finSum_congr; intro j; rw [← finSum_mul_left]
  have hL : sr * sr + si * si =
      finSum (fun j => finSum (fun k => (a j * a k) * ((w j).re * (w k).re + (w j).im * (w k).im))) := by
    dsimp [sr, si]; rw [hsq, hsq, ← finSum_add]
    apply finSum_congr; intro j; rw [← finSum_add]
    apply finSum_congr; intro k; grind
  have hR : sm * sm = finSum (fun j => finSum (fun k => (a j * a k) * (m j * m k))) := by
    dsimp [sm]; rw [hsq]
    apply finSum_congr; intro j; apply finSum_congr; intro k; grind
  rw [hL, hR]
  apply finSum_le; intro j; apply finSum_le; intro k
  exact mul_le_mul_of_nonneg_left_f (cauchy_schwarz_2d (hm j) (hm k) (hmod j) (hmod k))
    (mul_nonneg_f (ha j) (ha k))

/-- Theorem 9 (Finite-Index Complex Collatz-Wielandt Spectral-Radius Domination):
    For finite n ≥ 1, nonnegative A, strictly positive Av = λ v, and nonzero complex Aw = η w
    with modulus witnesses m_i ≥ 0 (m_i^2 = |w_i|^2), we have |η|^2 ≤ λ^2. -/
theorem collatz_wielandt_complex {n : Nat} (hn : 0 < n)
    (A : Fin n → Fin n → F) (v : Fin n → F) (w : Fin n → ComplexPair F) (m : Fin n → F)
    (lam : F) (eta : ComplexPair F)
    (hA : ∀ i j, (0 : F) ≤ A i j)
    (hv : ∀ i, (0 : F) < v i)
    (hAv : ∀ i, matVec A v i = lam * v i)
    (hAw_re : ∀ i, finSum (fun j => A i j * (w j).re) = (cMul eta (w i)).re)
    (hAw_im : ∀ i, finSum (fun j => A i j * (w j).im) = (cMul eta (w i)).im)
    (hm : ∀ i, (0 : F) ≤ m i)
    (hmod : ∀ i, m i * m i = cNormSq (w i))
    (hw_nz : ∃ k, (0 : F) < m k) :
    cNormSq eta ≤ lam * lam := by
  obtain ⟨i0, hi0⟩ := fin_exists_max hn (fun i => m i / v i)
  let t := m i0 / v i0
  have ht_pos : (0 : F) < t := by
    obtain ⟨k, hk⟩ := hw_nz
    exact lt_of_lt_of_le_f (div_pos_f hk (hv k)) (hi0 k)
  have hvi0_ne : v i0 ≠ 0 := ne_of_gt_f (hv i0)
  have hmi0_pos : (0 : F) < m i0 := by
    have h1 := OrdField.mul_pos ht_pos (hv i0)
    have e : t * v i0 = m i0 := by dsimp [t]; grind
    rw [e] at h1; exact h1
  have hbound : ∀ j, m j ≤ t * v j := fun j => (div_le_iff_f (hv j)).mp (hi0 j)
  have htri := complex_sum_normSq_le (fun j => A i0 j) w m (fun j => hA i0 j) hm hmod
  dsimp at htri
  rw [hAw_re i0, hAw_im i0] at htri
  have hlhs_eq : (cMul eta (w i0)).re * (cMul eta (w i0)).re +
      (cMul eta (w i0)).im * (cMul eta (w i0)).im = cNormSq eta * (m i0 * m i0) := by
    change cNormSq (cMul eta (w i0)) = cNormSq eta * (m i0 * m i0)
    rw [cNormSq_mul, ← hmod i0]
  rw [hlhs_eq] at htri
  have hsum_nonneg : (0 : F) ≤ finSum (fun j => A i0 j * m j) :=
    finSum_nonneg (fun j => mul_nonneg_f (hA i0 j) (hm j))
  have hsum_le : finSum (fun j => A i0 j * m j) ≤ lam * m i0 := by
    have h1 : finSum (fun j => A i0 j * m j) ≤ finSum (fun j => A i0 j * (t * v j)) :=
      finSum_le (fun j => mul_le_mul_of_nonneg_left_f (hbound j) (hA i0 j))
    have h2 : finSum (fun j => A i0 j * (t * v j)) = t * matVec A v i0 := by
      unfold matVec; rw [← finSum_mul_left]; apply finSum_congr; intro j; grind
    rw [h2, hAv i0] at h1
    have h3 : t * (lam * v i0) = lam * m i0 := by dsimp [t]; grind
    rw [h3] at h1; exact h1
  have hlam_m_nonneg : (0 : F) ≤ lam * m i0 := le_trans_f hsum_nonneg hsum_le
  have hsq_le : finSum (fun j => A i0 j * m j) * finSum (fun j => A i0 j * m j) ≤
      (lam * m i0) * (lam * m i0) :=
    mul_le_mul_f hsum_le hsum_le hsum_nonneg hlam_m_nonneg
  have hfin := le_trans_f htri hsq_le
  have hm2_pos : (0 : F) < m i0 * m i0 := OrdField.mul_pos hmi0_pos hmi0_pos
  have hcancel := mul_le_mul_of_nonneg_right_f hfin (le_of_lt_f (inv_pos_f hm2_pos))
  have hne : m i0 ≠ 0 := ne_of_gt_f hmi0_pos
  have e1 : cNormSq eta * (m i0 * m i0) * (m i0 * m i0)⁻¹ = cNormSq eta := by grind
  have e2 : (lam * m i0) * (lam * m i0) * (m i0 * m i0)⁻¹ = lam * lam := by grind
  rw [e1, e2] at hcancel; exact hcancel

end FieldLemmas

/-! ## Section 5: Constructive Consistency Witness (Exact Rationals QRat satisfy OrdField) -/

structure QRaw where
  num : Int
  den : Int
  den_pos : 0 < den

def qEq (a b : QRaw) : Prop := a.num * b.den = b.num * a.den
def QRat : Type := Quot qEq
def qMk (a : QRaw) : QRat := Quot.mk qEq a

def qOfInt (k : Int) : QRat := qMk ⟨k, 1, by omega⟩

theorem qAdd_sound {a1 a2 b1 b2 : QRaw} (ha : qEq a1 a2) (hb : qEq b1 b2) :
    qEq ⟨a1.num * b1.den + b1.num * a1.den, a1.den * b1.den, Int.mul_pos a1.den_pos b1.den_pos⟩
        ⟨a2.num * b2.den + b2.num * a2.den, a2.den * b2.den, Int.mul_pos a2.den_pos b2.den_pos⟩ := by
  unfold qEq at *; dsimp; grind

def qAdd : QRat → QRat → QRat :=
  Quot.lift (fun a => Quot.lift
    (fun b => qMk ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩)
    (fun _ _ hb => Quot.sound (qAdd_sound rfl hb)))
    (fun _ _ ha => funext fun q => Quot.inductionOn q fun _ => Quot.sound (qAdd_sound ha rfl))

def qNeg : QRat → QRat :=
  Quot.lift (fun a => qMk ⟨-a.num, a.den, a.den_pos⟩)
    (fun _ _ h => Quot.sound (by unfold qEq at *; dsimp; grind))

theorem qMul_sound {a1 a2 b1 b2 : QRaw} (ha : qEq a1 a2) (hb : qEq b1 b2) :
    qEq ⟨a1.num * b1.num, a1.den * b1.den, Int.mul_pos a1.den_pos b1.den_pos⟩
        ⟨a2.num * b2.num, a2.den * b2.den, Int.mul_pos a2.den_pos b2.den_pos⟩ := by
  unfold qEq at *; dsimp; grind

def qMul : QRat → QRat → QRat :=
  Quot.lift (fun a => Quot.lift
    (fun b => qMk ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩)
    (fun _ _ hb => Quot.sound (qMul_sound rfl hb)))
    (fun _ _ ha => funext fun q => Quot.inductionOn q fun _ => Quot.sound (qMul_sound ha rfl))

def qInvRaw (a : QRaw) : QRaw :=
  if h : 0 < a.num then ⟨a.den, a.num, h⟩
  else if h2 : a.num < 0 then ⟨-a.den, -a.num, by omega⟩
  else ⟨0, 1, by omega⟩

theorem qInv_sound {a b : QRaw} (hab : qEq a b) : qEq (qInvRaw a) (qInvRaw b) := by
  unfold qEq at hab
  have ha := a.den_pos; have hb := b.den_pos
  unfold qInvRaw
  split <;> rename_i h1
  · split <;> rename_i h2
    · unfold qEq; dsimp; grind
    · have : 0 < a.num * b.den := Int.mul_pos h1 hb
      have : b.num * a.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
      omega
  · split <;> rename_i h2
    · split <;> rename_i h3
      · have : 0 < b.num * a.den := Int.mul_pos h3 ha
        have : a.num * b.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
        omega
      · split <;> rename_i h4
        · unfold qEq; dsimp; grind
        · have : a.num * b.den < 0 := Int.mul_neg_of_neg_of_pos h2 hb
          have : 0 ≤ b.num * a.den := Int.mul_nonneg (by omega) (by omega)
          omega
    · have ha0 : a.num = 0 := by omega
      have hb0 : b.num = 0 := by
        have h' : b.num * a.den = 0 := by grind
        rcases Int.mul_eq_zero.mp h' with h | h; exact h; omega
      have hnb1 : ¬ (0 < b.num) := by omega
      have hnb2 : ¬ (b.num < 0) := by omega
      simp [hnb1, hnb2, qEq]

def qInv : QRat → QRat := Quot.lift (fun a => qMk (qInvRaw a)) (fun _ _ h => Quot.sound (qInv_sound h))

def qPowNat (x : QRat) : Nat → QRat
  | 0 => qOfInt 1
  | n + 1 => qMul (qPowNat x n) x

def qPowInt (x : QRat) : Int → QRat
  | Int.ofNat n => qPowNat x n
  | Int.negSucc n => qInv (qPowNat x (n + 1))

theorem qLt_sound {a1 a2 b1 b2 : QRaw} (ha : qEq a1 a2) (hb : qEq b1 b2) :
    (a1.num * b1.den < b1.num * a1.den) = (a2.num * b2.den < b2.num * a2.den) := by
  apply propext; unfold qEq at ha hb
  have hd1 := Int.mul_pos a2.den_pos b2.den_pos
  have hd2 := Int.mul_pos a1.den_pos b1.den_pos
  constructor
  · intro h
    have h1 := Int.mul_lt_mul_of_pos_right h hd1
    have hL : a1.num * b1.den * (a2.den * b2.den) = a2.num * b2.den * (a1.den * b1.den) := by grind
    have hR : b1.num * a1.den * (a2.den * b2.den) = b2.num * a2.den * (a1.den * b1.den) := by grind
    rw [hL, hR] at h1; exact Int.lt_of_mul_lt_mul_right h1 (by omega)
  · intro h
    have h1 := Int.mul_lt_mul_of_pos_right h hd2
    have hL : a2.num * b2.den * (a1.den * b1.den) = a1.num * b1.den * (a2.den * b2.den) := by grind
    have hR : b2.num * a2.den * (a1.den * b1.den) = b1.num * a1.den * (a2.den * b2.den) := by grind
    rw [hL, hR] at h1; exact Int.lt_of_mul_lt_mul_right h1 (by omega)

def qLt : QRat → QRat → Prop :=
  Quot.lift (fun a => Quot.lift
    (fun b => a.num * b.den < b.num * a.den)
    (fun _ _ hb => qLt_sound rfl hb))
    (fun _ _ ha => funext fun q => Quot.inductionOn q fun _ => qLt_sound ha rfl)

instance : Add QRat := ⟨qAdd⟩
instance : Neg QRat := ⟨qNeg⟩
instance : Sub QRat := ⟨fun a b => qAdd a (qNeg b)⟩
instance : Mul QRat := ⟨qMul⟩
instance : Inv QRat := ⟨qInv⟩
instance : Div QRat := ⟨fun a b => qMul a (qInv b)⟩
instance : NatCast QRat := ⟨fun n => qOfInt (n : Int)⟩
instance : IntCast QRat := ⟨qOfInt⟩
instance (n : Nat) : OfNat QRat n := ⟨qOfInt (n : Int)⟩
instance : SMul Nat QRat := ⟨fun n x => qMul (qOfInt (n : Int)) x⟩
instance : SMul Int QRat := ⟨fun k x => qMul (qOfInt k) x⟩
instance : HPow QRat Nat QRat := ⟨qPowNat⟩
instance : HPow QRat Int QRat := ⟨qPowInt⟩
instance : LT QRat := ⟨qLt⟩
instance : LE QRat := ⟨fun a b => qLt a b ∨ a = b⟩

/-- Theorem 10 (Constructive Consistency of OrdField):
    The exact rational quotient QRat instantiates OrdField (and Lean.Grind.Field),
    certifying consistency of the ordered-field interface with zero external axioms. -/
instance ordField_QRat : OrdField QRat where
  add_zero := fun x => Quot.inductionOn x fun a => Quot.sound (by unfold qEq; dsimp; grind)
  add_comm := fun x y => Quot.inductionOn x fun a => Quot.inductionOn y fun b =>
    Quot.sound (by unfold qEq; dsimp; grind)
  add_assoc := fun x y z => Quot.inductionOn x fun a => Quot.inductionOn y fun b =>
    Quot.inductionOn z fun c => Quot.sound (by unfold qEq; dsimp; grind)
  mul_assoc := fun x y z => Quot.inductionOn x fun a => Quot.inductionOn y fun b =>
    Quot.inductionOn z fun c => Quot.sound (by unfold qEq; dsimp; grind)
  mul_one := fun x => Quot.inductionOn x fun a => Quot.sound (by unfold qEq; dsimp; grind)
  one_mul := fun x => Quot.inductionOn x fun a => Quot.sound (by unfold qEq; dsimp; grind)
  left_distrib := fun x y z => Quot.inductionOn x fun a => Quot.inductionOn y fun b =>
    Quot.inductionOn z fun c => Quot.sound (by unfold qEq; dsimp; grind)
  right_distrib := fun x y z => Quot.inductionOn x fun a => Quot.inductionOn y fun b =>
    Quot.inductionOn z fun c => Quot.sound (by unfold qEq; dsimp; grind)
  zero_mul := fun x => Quot.inductionOn x fun a => Quot.sound (by unfold qEq; dsimp; grind)
  mul_zero := fun x => Quot.inductionOn x fun a => Quot.sound (by unfold qEq; dsimp; grind)
  pow_zero := fun _ => rfl
  pow_succ := fun _ _ => rfl
  ofNat_succ := fun n => Quot.sound (by unfold qEq; dsimp [qOfInt, qAdd]; omega)
  ofNat_eq_natCast := fun _ => rfl
  nsmul_eq_natCast_mul := fun _ _ => rfl
  neg_add_cancel := fun x => Quot.inductionOn x fun a => Quot.sound (by unfold qEq; dsimp; grind)
  sub_eq_add_neg := fun _ _ => rfl
  neg_zsmul := fun k x => Quot.inductionOn x fun a => Quot.sound (by unfold qEq; dsimp; grind)
  zsmul_natCast_eq_nsmul := fun _ _ => rfl
  intCast_ofNat := fun _ => rfl
  intCast_neg := fun _ => rfl
  mul_comm := fun x y => Quot.inductionOn x fun a => Quot.inductionOn y fun b =>
    Quot.sound (by unfold qEq; dsimp; grind)
  div_eq_mul_inv := fun _ _ => rfl
  zero_ne_one := fun h => by
    have hlt : (0 : QRat) < 1 := by change (0 : Int) * 1 < 1 * 1; omega
    have h0 : (0 : QRat) < 0 := Eq.subst (motive := fun x => (0 : QRat) < x) h.symm hlt
    exact Int.lt_irrefl _ h0
  inv_zero := rfl
  mul_inv_cancel := fun {x} hx => Quot.inductionOn x (fun a ha => by
    have hnz : a.num ≠ 0 := by
      intro h0; apply ha; exact Quot.sound (by unfold qEq; dsimp [qOfInt]; grind)
    apply Quot.sound; unfold qInvRaw
    split <;> rename_i h1
    · unfold qEq; dsimp; grind
    · split <;> rename_i h2
      · unfold qEq; dsimp; grind
      · omega) hx
  zpow_zero := fun _ => rfl
  zpow_succ := fun _ _ => rfl
  zpow_neg := fun x k => by
    cases k with
    | ofNat n =>
        cases n with
        | zero => exact Quot.sound (by unfold qEq qInvRaw; dsimp [qOfInt])
        | succ m => rfl
    | negSucc m =>
        change qPowNat x (m + 1) = qInv (qInv (qPowNat x (m + 1)))
        generalize qPowNat x (m + 1) = y
        refine Quot.inductionOn y fun a => Quot.sound ?_
        unfold qInvRaw
        split <;> rename_i h1
        · have hd := a.den_pos; simp [hd, qEq]
        · split <;> rename_i h2
          · have hd := a.den_pos
            have h1' : ¬ (0 < -a.den) := by omega
            have h2' : -a.den < 0 := by omega
            simp only [h1', h2', ↓reduceDIte, qEq]; grind
          · have ha0 : a.num = 0 := by omega
            simp [qEq, ha0]
  le_iff_lt_or_eq := fun _ _ => Iff.rfl
  zero_lt_one := by change (0 : Int) * 1 < 1 * 1; omega
  lt_irrefl := fun x => Quot.inductionOn x fun a => Int.lt_irrefl _
  lt_trans := fun {x y z} => Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.inductionOn z fun c => by
    intro h1 h2
    change a.num * b.den < b.num * a.den at h1
    change b.num * c.den < c.num * b.den at h2
    change a.num * c.den < c.num * a.den
    have ha := a.den_pos; have hb := b.den_pos; have hc := c.den_pos
    have m1 := Int.mul_lt_mul_of_pos_right h1 hc
    have m2 := Int.mul_lt_mul_of_pos_right h2 ha
    have heq : b.num * a.den * c.den = b.num * c.den * a.den := by grind
    rw [heq] at m1
    have m3 := Int.lt_trans m1 m2
    have hL : a.num * b.den * c.den = a.num * c.den * b.den := by grind
    have hR : c.num * b.den * a.den = c.num * a.den * b.den := by grind
    rw [hL, hR] at m3
    exact Int.lt_of_mul_lt_mul_right m3 (by omega)
  lt_total := fun x y => Quot.inductionOn x fun a => Quot.inductionOn y fun b => by
    change a.num * b.den < b.num * a.den ∨ qMk a = qMk b ∨ b.num * a.den < a.num * b.den
    rcases Int.lt_trichotomy (a.num * b.den) (b.num * a.den) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (Quot.sound h))
    · exact Or.inr (Or.inr h)
  add_lt_add_left := fun {x y} h z => Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => Quot.inductionOn z fun c h => by
    change a.num * b.den < b.num * a.den at h
    change (c.num * a.den + a.num * c.den) * (c.den * b.den) <
           (c.num * b.den + b.num * c.den) * (c.den * a.den)
    have hc := Int.mul_pos c.den_pos c.den_pos
    have h1 := Int.mul_lt_mul_of_pos_right h hc
    have hL : (c.num * a.den + a.num * c.den) * (c.den * b.den) =
        c.num * a.den * (c.den * b.den) + a.num * b.den * (c.den * c.den) := by grind
    have hR : (c.num * b.den + b.num * c.den) * (c.den * a.den) =
        c.num * a.den * (c.den * b.den) + b.num * a.den * (c.den * c.den) := by grind
    rw [hL, hR]
    exact Int.add_lt_add_left h1 _)) h
  mul_pos := fun {x y} hx hy => Quot.inductionOn x (fun a => Quot.inductionOn y fun b ha hb => by
    change (0 : Int) * a.den < a.num * 1 at ha
    change (0 : Int) * b.den < b.num * 1 at hb
    change (0 : Int) * (a.den * b.den) < (a.num * b.num) * 1
    rw [Int.zero_mul, Int.mul_one] at ha hb ⊢
    exact Int.mul_pos ha hb) hx hy

end BirkhoffObstruction
